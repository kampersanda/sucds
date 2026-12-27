//! Balanced parentheses over bit vectors with a range-min tree of excess values.

mod tables;

use alloc::vec;
use alloc::vec::Vec;
use core::ops::Range;

use crate::bit_vectors::prelude::*;
use crate::bit_vectors::{BitVector, Rank9Sel};
use crate::broadword;
use crate::io::{Read, Write};
use crate::serial::{Bytes, Shared, Source};
use crate::storage::Storage;
use crate::Result;
use crate::Serializable;
use crate::SucdsError;
use tables::ExcessTables;

static EXCESS_TABLES: ExcessTables = ExcessTables::new();

/// Number of words in a block.
const BP_BLOCK_SIZE: usize = 4;
/// Number of blocks in a superblock.
const SUPERBLOCK_SIZE: usize = 32;

/// Excess value of a position.
type Excess = i64;
/// Minimum excess of a block, relative to the excess at the beginning of its superblock.
type BlockMinExcess = i16;

/// Balanced parentheses over a bit vector, supporting navigational queries in a range-min tree of excess values.
///
/// The bit `1` is an opening parenthesis `(` and the bit `0` is a closing one `)`.
/// The *excess* at position $`i`$ is the number of opening parentheses minus the number of
/// closing ones in the first $`i`$ bits.
/// The bit vector must be balanced, i.e., every excess is non-negative and the excess at the end is zero.
///
/// This builds on [`Rank9Sel`], adding a 16-bit minimum excess for every block of 256 bits (6.25% of the bit vector)
/// and a min-tree of 64-bit minimum excesses over superblocks of 8192 bits (at most 2.4%),
/// on top of the overhead of [`Rank9Sel`].
///
/// # Examples
///
/// ```
/// # fn main() -> sucds::Result<()> {
/// use sucds::parentheses::BpVector;
///
/// // (()(()))
/// let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
///
/// assert_eq!(bp.find_close(0), Some(7));
/// assert_eq!(bp.find_open(5), Some(4));
/// assert_eq!(bp.enclose(4), Some(3));
/// assert_eq!(bp.excess(5), Some(3));
/// assert_eq!(bp.excess_rmq(2..7), Some((3, 1)));
/// # Ok(())
/// # }
/// ```
///
/// # Credits
///
/// This is a yet another Rust port of [succinct::bp_vector](https://github.com/ot/succinct/blob/master/bp_vector.hpp).
///
/// # References
///
///  - R. Grossi and G. Ottaviano, "Design of practical succinct data structures for large data collections,"
///    In SEA, 2013.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct BpVector {
    rs: Rank9Sel,
    internal_nodes: usize,
    block_excess_min: Storage<BlockMinExcess>,
    superblock_excess_min: Storage<Excess>,
}

/// Auxiliary arrays of [`BpVector`] built from the bit vector.
struct BpIndex {
    internal_nodes: usize,
    block_excess_min: Vec<BlockMinExcess>,
    superblock_excess_min: Vec<Excess>,
}

impl BpVector {
    /// Creates a new vector from input bit vector `bv`.
    ///
    /// # Arguments
    ///
    /// - `bv`: Bit vector of balanced parentheses.
    ///
    /// # Errors
    ///
    /// An error is returned if `bv` is not balanced.
    pub fn new(bv: BitVector) -> Result<Self> {
        if !Self::is_balanced(&bv) {
            return Err(SucdsError::invalid_argument(
                "The input bit vector must be balanced.",
            ));
        }
        let rs = Rank9Sel::new(bv);
        let index = Self::build_index(&rs);
        Ok(Self {
            rs,
            internal_nodes: index.internal_nodes,
            block_excess_min: index.block_excess_min.into(),
            superblock_excess_min: index.superblock_excess_min.into(),
        })
    }

    /// Creates a new vector from input bit stream `bits`.
    ///
    /// # Arguments
    ///
    /// - `bits`: Bit stream of balanced parentheses.
    ///
    /// # Errors
    ///
    /// An error is returned if `bits` is not balanced.
    pub fn from_bits<I>(bits: I) -> Result<Self>
    where
        I: IntoIterator<Item = bool>,
    {
        Self::new(BitVector::from_bits(bits))
    }

    /// Builds an index for faster select1.
    #[must_use]
    pub fn select1_hints(mut self) -> Self {
        self.rs = self.rs.select1_hints();
        self
    }

    /// Builds an index for faster select0.
    #[must_use]
    pub fn select0_hints(mut self) -> Self {
        self.rs = self.rs.select0_hints();
        self
    }

    /// Returns the reference of the internal bit vector.
    pub const fn bit_vector(&self) -> &BitVector {
        self.rs.bit_vector()
    }

    /// Returns the reference of the internal rank/select data structure.
    pub const fn rank9sel(&self) -> &Rank9Sel {
        &self.rs
    }

    /// Returns the number of parentheses (bits) stored.
    pub const fn len(&self) -> usize {
        self.rs.len()
    }

    /// Checks if the vector is empty.
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the number of opening parentheses (bits set).
    #[inline(always)]
    pub fn num_ones(&self) -> usize {
        self.rs.num_ones()
    }

    /// Returns the number of closing parentheses (bits unset).
    #[inline(always)]
    pub fn num_zeros(&self) -> usize {
        self.rs.num_zeros()
    }

    /// Returns the position of the closing parenthesis matching the opening one at `pos`,
    /// or [`None`] if out of bounds or `pos` is not an opening parenthesis.
    ///
    /// # Arguments
    ///
    /// - `pos`: Position of an opening parenthesis.
    ///
    /// # Complexity
    ///
    /// $`O(\lg u)`$, where $`u`$ is the number of bits, in the worst case.
    /// Matches within the same block are found in constant time.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::parentheses::BpVector;
    ///
    /// // (()(()))
    /// let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
    ///
    /// assert_eq!(bp.find_close(0), Some(7));
    /// assert_eq!(bp.find_close(1), Some(2));
    /// assert_eq!(bp.find_close(2), None);
    /// assert_eq!(bp.find_close(8), None);
    /// # Ok(())
    /// # }
    /// ```
    pub fn find_close(&self, pos: usize) -> Option<usize> {
        if self.access(pos)? {
            Some(self.find_close_impl(pos))
        } else {
            None
        }
    }

    /// Returns the position of the opening parenthesis matching the closing one at `pos`,
    /// or [`None`] if out of bounds or `pos` is not a closing parenthesis.
    ///
    /// # Arguments
    ///
    /// - `pos`: Position of a closing parenthesis.
    ///
    /// # Complexity
    ///
    /// $`O(\lg u)`$, where $`u`$ is the number of bits, in the worst case.
    /// Matches within the same block are found in constant time.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::parentheses::BpVector;
    ///
    /// // (()(()))
    /// let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
    ///
    /// assert_eq!(bp.find_open(7), Some(0));
    /// assert_eq!(bp.find_open(2), Some(1));
    /// assert_eq!(bp.find_open(1), None);
    /// assert_eq!(bp.find_open(8), None);
    /// # Ok(())
    /// # }
    /// ```
    pub fn find_open(&self, pos: usize) -> Option<usize> {
        if self.access(pos)? {
            None
        } else {
            Some(self.find_open_impl(pos))
        }
    }

    /// Returns the position of the opening parenthesis of the pair that encloses the opening one at `pos`,
    /// or [`None`] if out of bounds, `pos` is not an opening parenthesis, or the pair at `pos` is not enclosed.
    ///
    /// # Arguments
    ///
    /// - `pos`: Position of an opening parenthesis.
    ///
    /// # Complexity
    ///
    /// $`O(\lg u)`$, where $`u`$ is the number of bits, in the worst case.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::parentheses::BpVector;
    ///
    /// // (()(()))
    /// let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
    ///
    /// assert_eq!(bp.enclose(4), Some(3));
    /// assert_eq!(bp.enclose(3), Some(0));
    /// assert_eq!(bp.enclose(0), None);
    /// assert_eq!(bp.enclose(2), None);
    /// # Ok(())
    /// # }
    /// ```
    pub fn enclose(&self, pos: usize) -> Option<usize> {
        if self.access(pos)? && self.excess_impl(pos) > 0 {
            Some(self.find_open_impl(pos))
        } else {
            None
        }
    }

    /// Returns the excess at `pos`, i.e., the number of opening parentheses minus
    /// the number of closing ones in the first `pos` bits, or [`None`] if `self.len() < pos`.
    ///
    /// # Arguments
    ///
    /// - `pos`: Number of bits from the beginning.
    ///
    /// # Complexity
    ///
    /// Constant
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::parentheses::BpVector;
    ///
    /// // (()(()))
    /// let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
    ///
    /// assert_eq!(bp.excess(0), Some(0));
    /// assert_eq!(bp.excess(5), Some(3));
    /// assert_eq!(bp.excess(8), Some(0));
    /// assert_eq!(bp.excess(9), None);
    /// # Ok(())
    /// # }
    /// ```
    pub fn excess(&self, pos: usize) -> Option<usize> {
        let rank = self.rs.rank1(pos)?;
        Some(2 * rank - pos)
    }

    /// Returns the leftmost position of the minimum excess in `range` and the minimum excess,
    /// or [`None`] if `range` is empty or `self.len() < range.end - 1`.
    ///
    /// `range` is a range of excess positions, so `range.end` can be up to `self.len() + 1`.
    ///
    /// # Arguments
    ///
    /// - `range`: Range of positions to search.
    ///
    /// # Complexity
    ///
    /// $`O(\lg u)`$, where $`u`$ is the number of bits.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::parentheses::BpVector;
    ///
    /// // (()(()))
    /// let bp = BpVector::from_bits([true, true, false, true, true, false, false, false])?;
    ///
    /// assert_eq!(bp.excess_rmq(1..6), Some((1, 1)));
    /// assert_eq!(bp.excess_rmq(2..7), Some((3, 1)));
    /// assert_eq!(bp.excess_rmq(0..9), Some((0, 0)));
    /// assert_eq!(bp.excess_rmq(0..10), None);
    /// assert_eq!(bp.excess_rmq(3..3), None);
    /// # Ok(())
    /// # }
    /// ```
    pub fn excess_rmq(&self, range: Range<usize>) -> Option<(usize, usize)> {
        if range.is_empty() || self.len() < range.end - 1 {
            return None;
        }
        let (pos, min_exc) = self.excess_rmq_impl(range.start, range.end - 1);
        Some((pos, min_exc as usize))
    }

    /// Checks if `bv` is balanced.
    fn is_balanced(bv: &BitVector) -> bool {
        let mut excess = 0usize;
        for bit in bv.iter() {
            if bit {
                excess += 1;
            } else if excess == 0 {
                return false;
            } else {
                excess -= 1;
            }
        }
        excess == 0
    }

    /// Checks that the index is consistent with the bit vector, used after deserialization.
    ///
    /// It checks the balance and rebuilds the index from the bit vector and compares,
    /// which takes time linear in the number of bits.
    fn validate(&self) -> Result<()> {
        if !Self::is_balanced(self.bit_vector()) {
            return Err(SucdsError::invalid_data("The bit vector is not balanced."));
        }
        let expected = Self::build_index(&self.rs);
        if self.internal_nodes != expected.internal_nodes
            || self.block_excess_min[..] != expected.block_excess_min[..]
            || self.superblock_excess_min[..] != expected.superblock_excess_min[..]
        {
            return Err(SucdsError::invalid_data(
                "The excess index does not match the bit vector.",
            ));
        }
        Ok(())
    }

    #[inline(always)]
    fn get_word(rs: &Rank9Sel, i: usize) -> u64 {
        rs.bit_vector().words()[i]
    }

    fn build_index(rs_bv: &Rank9Sel) -> BpIndex {
        if rs_bv.is_empty() {
            return BpIndex {
                internal_nodes: 0,
                block_excess_min: Vec::new(),
                superblock_excess_min: Vec::new(),
            };
        }

        let mut block_excess_min: Vec<BlockMinExcess> = Vec::new();
        let mut cur_block_min: Excess = 0;
        let mut cur_superblock_excess: Excess = 0;

        let num_words = (rs_bv.len() + 63) / 64;
        for sub_block in 0..num_words {
            if sub_block % BP_BLOCK_SIZE == 0 {
                if sub_block % (BP_BLOCK_SIZE * SUPERBLOCK_SIZE) == 0 {
                    cur_superblock_excess = 0;
                }

                if sub_block != 0 {
                    debug_assert!(cur_block_min >= BlockMinExcess::MIN.into());
                    debug_assert!(cur_block_min <= BlockMinExcess::MAX.into());
                    block_excess_min.push(cur_block_min as BlockMinExcess);
                    cur_block_min = cur_superblock_excess;
                }
            }

            let word = Self::get_word(rs_bv, sub_block);
            let mut mask = 1u64;
            // For last block stop at bit boundary
            let n_bits = if sub_block == num_words - 1 && rs_bv.len() % 64 != 0 {
                rs_bv.len() % 64
            } else {
                64
            };

            for _ in 0..n_bits {
                cur_superblock_excess += if word & mask != 0 { 1 } else { -1 };
                cur_block_min = cur_block_min.min(cur_superblock_excess);
                mask <<= 1;
            }
        }

        // Flush last block mins
        debug_assert!(cur_block_min >= BlockMinExcess::MIN.into());
        debug_assert!(cur_block_min <= BlockMinExcess::MAX.into());
        block_excess_min.push(cur_block_min as BlockMinExcess);

        let n_blocks = (num_words + BP_BLOCK_SIZE - 1) / BP_BLOCK_SIZE;
        debug_assert!(n_blocks == block_excess_min.len());

        let n_superblocks = (n_blocks + SUPERBLOCK_SIZE - 1) / SUPERBLOCK_SIZE;

        let mut n_complete_leaves = 1;
        while n_complete_leaves < n_superblocks {
            n_complete_leaves <<= 1;
        }

        // n_complete_leaves is the smallest power of 2 >= n_superblocks
        let internal_nodes = n_complete_leaves;
        let tree_size = internal_nodes + n_superblocks;

        let mut superblock_excess_min: Vec<Excess> = vec![0; tree_size];

        // Fill in the leaves of the tree
        for superblock in 0..n_superblocks {
            let mut cur_super_min = rs_bv.len() as Excess;
            let superblock_excess = Self::get_block_excess(rs_bv, superblock * SUPERBLOCK_SIZE);

            let loop_start = superblock * SUPERBLOCK_SIZE;
            let loop_end = ((superblock + 1) * SUPERBLOCK_SIZE).min(n_blocks);
            for block in block_excess_min.iter().take(loop_end).skip(loop_start) {
                cur_super_min = cur_super_min.min(superblock_excess + Excess::from(*block));
            }
            debug_assert!(
                cur_super_min >= 0 && cur_super_min <= rs_bv.len() as Excess,
                "Superblock excess must be within bounds"
            );

            superblock_excess_min[internal_nodes + superblock] = cur_super_min;
        }

        // Fill in the internal nodes with past-the-boundary values
        // (they will also serve as sentinels in debug)
        for node in superblock_excess_min.iter_mut().take(internal_nodes) {
            *node = rs_bv.len() as Excess;
        }

        // Fill bottom-up the other layers: each node updates the parent
        for node in (2..tree_size).rev() {
            let parent = node / 2;
            superblock_excess_min[parent] =
                superblock_excess_min[parent].min(superblock_excess_min[node]);
        }

        BpIndex {
            internal_nodes,
            block_excess_min,
            superblock_excess_min,
        }
    }

    /// Returns the excess value at the beginning of a given block.
    #[inline]
    fn get_block_excess(rs: &Rank9Sel, block: usize) -> Excess {
        let sub_block_idx = block * BP_BLOCK_SIZE;
        let block_pos = sub_block_idx * 64;
        let excess = (2 * rs.rs_index().sub_block_rank(sub_block_idx) - block_pos) as Excess;

        debug_assert!(excess >= 0, "Excess must be non-negative");
        excess
    }

    #[inline(always)]
    fn excess_impl(&self, pos: usize) -> Excess {
        (2 * self.rs.rank1(pos).unwrap() - pos) as Excess
    }

    fn find_open_impl(&self, pos: usize) -> usize {
        debug_assert!(pos > 0, "Position must be greater than 0");

        let mut ret = usize::MAX;
        // Search in current word
        let word_pos = pos / 64;
        let len = pos % 64;
        // Rest is padded with "close"
        let shifted_word = if len == 0 {
            0
        } else {
            Self::get_word(&self.rs, word_pos) << (64 - len)
        };
        let byte_counts = broadword::byte_counts(shifted_word);

        let word_exc: Excess = 1;
        if Self::find_open_in_word(shifted_word, byte_counts, word_exc, &mut ret) {
            return ret.wrapping_add(pos.wrapping_sub(64));
        }

        // Otherwise search in the local block
        let block = word_pos / BP_BLOCK_SIZE;
        let block_offset = block * BP_BLOCK_SIZE;
        let sub_block = word_pos % BP_BLOCK_SIZE;
        let local_rank = broadword::bytes_sum(byte_counts); // no need to subtract the padding
        let local_excess = (len as Excess) - (2 * local_rank as Excess);
        let mut excess = local_excess + 1;
        if self.find_open_in_block(block_offset, &mut excess, sub_block, &mut ret) {
            return ret;
        }

        // Otherwise, find the first appropriate block
        let pos_excess = self.excess_impl(pos) - 1;
        let found_block = self.search_min_tree::<false>(block - 1, pos_excess);
        let found_block_offset = found_block * BP_BLOCK_SIZE;

        // Since search is backwards, have to add the current block
        let found_block_excess = Self::get_block_excess(&self.rs, found_block + 1);

        // Search in the found block
        let mut excess = found_block_excess - pos_excess;
        let found =
            self.find_open_in_block(found_block_offset, &mut excess, BP_BLOCK_SIZE, &mut ret);
        debug_assert!(found, "Should have found an open in the found block");

        ret
    }

    fn find_close_impl(&self, pos: usize) -> usize {
        let mut ret = usize::MAX;
        // Search in current word
        let word_pos = (pos + 1) / 64;
        let shift = (pos + 1) % 64;
        let shifted_word = Self::get_word(&self.rs, word_pos) >> shift;
        // Pad with "open"
        let padded_word = if shift == 0 {
            shifted_word
        } else {
            shifted_word | (!0u64 << (64 - shift))
        };
        let byte_counts = broadword::byte_counts(padded_word);

        let word_exc: Excess = 1;
        if Self::find_close_in_word(padded_word, byte_counts, word_exc, &mut ret) {
            ret += pos + 1;
            return ret;
        }

        // Otherwise search in the local block
        let block = word_pos / BP_BLOCK_SIZE;
        let block_offset = block * BP_BLOCK_SIZE;
        let sub_block = word_pos % BP_BLOCK_SIZE;
        // FIXME(B2): `count_ones()` counts the set bits of the packed byte counts, not their sum.
        let local_rank = byte_counts.count_ones() as usize - shift; // Subtract back the padding
        let local_excess = (2 * local_rank as Excess) - (64 - shift) as Excess;

        let mut excess = local_excess + 1;
        if self.find_close_in_block(block_offset, &mut excess, sub_block + 1, &mut ret) {
            return ret;
        }

        // Otherwise, find the first appropriate block
        let pos_excess = self.excess_impl(pos);
        let found_block = self.search_min_tree::<true>(block + 1, pos_excess);
        let found_block_offset = found_block * BP_BLOCK_SIZE;
        let found_block_excess = Self::get_block_excess(&self.rs, found_block);

        // Search in the found block
        let mut excess = found_block_excess - pos_excess;
        let found = self.find_close_in_block(found_block_offset, &mut excess, 0, &mut ret);

        debug_assert!(found, "Should have found a close in the found block");

        ret
    }

    /// Finds an opening parenthesis within a block, searching backwards.
    #[inline]
    fn find_open_in_block(
        &self,
        block_offset: usize,
        excess: &mut Excess,
        start: usize,
        ret: &mut usize,
    ) -> bool {
        if *excess > (start * 64) as Excess {
            return false;
        }
        debug_assert!(*excess >= 0, "Excess must be non-negative");

        for sub_block_offset in (0..start).rev() {
            debug_assert!(*excess > 0, "Excess must be positive");
            let sub_block = block_offset + sub_block_offset;
            let word = Self::get_word(&self.rs, sub_block);
            let byte_counts = broadword::byte_counts(word);

            if *excess <= 64 && Self::find_open_in_word(word, byte_counts, *excess, ret) {
                *ret += sub_block * 64;
                return true;
            }

            // FIXME(B3): `count_ones()` instead of the sum of byte counts,
            // and `2 * x - 64` underflows `u32` when `x < 32`.
            *excess -= (2 * byte_counts.count_ones() - 64) as Excess;
        }

        false
    }

    /// Finds a closing parenthesis within a block, searching forwards.
    #[inline]
    fn find_close_in_block(
        &self,
        block_offset: usize,
        excess: &mut Excess,
        start: usize,
        ret: &mut usize,
    ) -> bool {
        // FIXME(B4): upstream is `(BP_BLOCK_SIZE - start) * 64`; this underflows for `start >= 1`.
        if *excess > (BP_BLOCK_SIZE - start * 64) as Excess {
            return false;
        }

        debug_assert!(*excess > 0, "Excess must be positive");

        for sub_block_offset in start..BP_BLOCK_SIZE {
            let sub_block = block_offset + sub_block_offset;
            let word = Self::get_word(&self.rs, sub_block);
            let byte_counts = broadword::byte_counts(word);

            debug_assert!(*excess > 0, "Excess must be positive");
            if *excess <= 64 && Self::find_close_in_word(word, byte_counts, *excess, ret) {
                *ret += sub_block * 64;
                return true;
            }

            // FIXME(B3): `count_ones()` instead of the sum of byte counts,
            // and `2 * x - 64` underflows `u32` when `x < 32`.
            *excess += (2 * byte_counts.count_ones() - 64) as Excess;
        }

        false
    }

    /// Finds an opening parenthesis within a word, searching backwards.
    #[inline]
    fn find_open_in_word(word: u64, byte_counts: u64, cur_exc: Excess, ret: &mut usize) -> bool {
        debug_assert!(
            cur_exc > 0 && cur_exc <= 64,
            "Excess must be in range (0, 64]"
        );
        let rev_byte_counts = byte_counts.swap_bytes();
        let cum_exc_step_8 = (cur_exc as u64)
            .wrapping_sub((2 * rev_byte_counts).wrapping_sub(8 * broadword::ONES_STEP_8) << 8)
            .wrapping_mul(broadword::ONES_STEP_8);

        let mut max_exc_step_8 = 0u64;
        for i in 0..8 {
            let shift = i * 8;
            max_exc_step_8 |=
                u64::from(EXCESS_TABLES.bwd_min[((word >> (64 - shift - 8)) & 0xFF) as usize])
                    << shift;
        }

        let has_result = broadword::leq_step_8(cum_exc_step_8, max_exc_step_8);

        if has_result != 0 {
            let shift = has_result.trailing_zeros();
            let bit_pos = EXCESS_TABLES.bwd_pos[((word >> (64 - shift - 8)) & 0xFF) as usize]
                [((cum_exc_step_8 >> shift) & 0xFF) as usize];
            debug_assert!(bit_pos > 0, "Bit position must be greater than 0");
            *ret = 64 - (shift as usize + bit_pos as usize);

            return true;
        }

        false
    }

    /// Finds a closing parenthesis within a word, searching forwards.
    #[inline]
    fn find_close_in_word(word: u64, byte_counts: u64, cur_exc: Excess, ret: &mut usize) -> bool {
        debug_assert!(
            cur_exc > 0 && cur_exc <= 64,
            "Excess must be in range (0, 64]"
        );
        let cum_exc_step_8 = (cur_exc as u64)
            .wrapping_add((2 * byte_counts).wrapping_sub(8 * broadword::ONES_STEP_8) << 8)
            .wrapping_mul(broadword::ONES_STEP_8);

        let mut min_exc_step_8 = 0u64;
        for i in 0..8 {
            let shift = i * 8;
            let p = u64::from(EXCESS_TABLES.fwd_min[((word >> shift) & 0xFF) as usize]);
            min_exc_step_8 |= p << shift;
        }

        let has_result = broadword::leq_step_8(cum_exc_step_8, min_exc_step_8);

        if has_result != 0 {
            let shift = has_result.trailing_zeros();
            let bit_pos = EXCESS_TABLES.fwd_pos[((word >> shift) & 0xFF) as usize]
                [((cum_exc_step_8 >> shift) & 0xFF) as usize];
            debug_assert!(bit_pos > 0, "Bit position must be greater than 0");
            *ret = shift as usize + bit_pos as usize - 1;

            return true;
        }

        false
    }

    /// Range minimum query on the excess values in the inclusive range `[a, b]`,
    /// returning the leftmost position of the minimum and the minimum.
    fn excess_rmq_impl(&self, a: usize, b: usize) -> (usize, Excess) {
        debug_assert!(a <= b, "a must be less than or equal to b");

        let mut cur_exc = self.excess_impl(a);
        let mut min_exc = cur_exc;
        let mut min_exc_idx = a;

        if a == b {
            return (min_exc_idx, min_exc);
        }

        let range_len = b - a;

        let word_a_idx = a / 64;
        let word_b_idx = (b - 1) / 64;

        // Search in word_a
        let shift_a = a % 64;
        let shifted_word_a = Self::get_word(&self.rs, word_a_idx) >> shift_a;
        let subword_len_a = (64 - shift_a).min(range_len);

        let padded_word_a = if subword_len_a == 64 {
            shifted_word_a
        } else {
            shifted_word_a | (!0u64 << subword_len_a)
        };

        Self::excess_rmq_in_word(
            padded_word_a,
            &mut cur_exc,
            a,
            &mut min_exc,
            &mut min_exc_idx,
        );

        if word_a_idx == word_b_idx {
            // Single word
            return (min_exc_idx, min_exc);
        }

        let block_a = word_a_idx / BP_BLOCK_SIZE;
        let block_b = word_b_idx / BP_BLOCK_SIZE;

        cur_exc -= 64 - subword_len_a as Excess; // Remove padding

        if block_a == block_b {
            // Same block
            self.excess_rmq_in_block(
                word_a_idx + 1,
                word_b_idx,
                &mut cur_exc,
                &mut min_exc,
                &mut min_exc_idx,
            );
        } else {
            // Search in partial block of word_a
            self.excess_rmq_in_block(
                word_a_idx + 1,
                (block_a + 1) * BP_BLOCK_SIZE,
                &mut cur_exc,
                &mut min_exc,
                &mut min_exc_idx,
            );

            // Search in blocks
            let mut block_min_exc = min_exc;
            let mut block_min_idx = usize::MAX;

            let superblock_a = (block_a + 1) / SUPERBLOCK_SIZE;
            let superblock_b = block_b / SUPERBLOCK_SIZE;

            if superblock_a == superblock_b {
                // Same superblock
                self.excess_rmq_in_superblock(
                    block_a + 1,
                    block_b,
                    &mut block_min_exc,
                    &mut block_min_idx,
                );
            } else {
                // Partial superblock of a
                self.excess_rmq_in_superblock(
                    block_a + 1,
                    (superblock_a + 1) * SUPERBLOCK_SIZE,
                    &mut block_min_exc,
                    &mut block_min_idx,
                );

                // Search min superblock in the min tree
                let mut superblock_min_exc = min_exc;
                let mut superblock_min_idx = usize::MAX;
                self.find_min_superblock(
                    superblock_a + 1,
                    superblock_b,
                    &mut superblock_min_exc,
                    &mut superblock_min_idx,
                );

                if superblock_min_exc < min_exc {
                    self.excess_rmq_in_superblock(
                        superblock_min_idx * SUPERBLOCK_SIZE,
                        (superblock_min_idx + 1) * SUPERBLOCK_SIZE,
                        &mut block_min_exc,
                        &mut block_min_idx,
                    );
                }

                // Partial superblock of b
                self.excess_rmq_in_superblock(
                    superblock_b * SUPERBLOCK_SIZE,
                    block_b,
                    &mut block_min_exc,
                    &mut block_min_idx,
                );
            }

            if block_min_exc < min_exc {
                cur_exc = Self::get_block_excess(&self.rs, block_min_idx);
                self.excess_rmq_in_block(
                    block_min_idx * BP_BLOCK_SIZE,
                    (block_min_idx + 1) * BP_BLOCK_SIZE,
                    &mut cur_exc,
                    &mut min_exc,
                    &mut min_exc_idx,
                );

                debug_assert!(
                    min_exc == block_min_exc,
                    "Min excess should match block min excess"
                );
            }

            // Search in partial block of word_b
            cur_exc = Self::get_block_excess(&self.rs, block_b);
            self.excess_rmq_in_block(
                block_b * BP_BLOCK_SIZE,
                word_b_idx,
                &mut cur_exc,
                &mut min_exc,
                &mut min_exc_idx,
            );
        }

        // Search in word_b
        let word_b = Self::get_word(&self.rs, word_b_idx);
        let offset_b = b % 64;
        let padded_word_b = if offset_b == 0 {
            word_b
        } else {
            word_b | (!0u64 << offset_b)
        };

        Self::excess_rmq_in_word(
            padded_word_b,
            &mut cur_exc,
            word_b_idx * 64,
            &mut min_exc,
            &mut min_exc_idx,
        );

        debug_assert!(
            min_exc_idx >= a,
            "Min excess index must be greater than or equal to a"
        );
        debug_assert!(
            min_exc == self.excess_impl(min_exc_idx),
            "Min excess should match excess at min index"
        );

        (min_exc_idx, min_exc)
    }

    /// Finds a block within a superblock that satisfies the excess condition.
    #[inline]
    fn search_block_in_superblock<const FORWARD: bool>(
        &self,
        block: usize,
        excess: Excess,
    ) -> Option<usize> {
        let superblock = block / SUPERBLOCK_SIZE;
        let superblock_excess = Self::get_block_excess(&self.rs, superblock * SUPERBLOCK_SIZE);

        if FORWARD {
            let end_block = ((superblock + 1) * SUPERBLOCK_SIZE).min(self.block_excess_min.len());
            for cur_block in block..end_block {
                if excess >= superblock_excess + Excess::from(self.block_excess_min[cur_block]) {
                    return Some(cur_block);
                }
            }
        } else {
            // Backward search
            let start_block = superblock * SUPERBLOCK_SIZE;
            for cur_block in (start_block..=block).rev() {
                if excess >= superblock_excess + Excess::from(self.block_excess_min[cur_block]) {
                    return Some(cur_block);
                }
            }
        }

        None
    }

    /// Searches the min-tree for a superblock satisfying the excess condition.
    #[inline]
    fn search_min_tree<const FORWARD: bool>(&self, block: usize, excess: Excess) -> usize {
        if let Some(found_block) = self.search_block_in_superblock::<FORWARD>(block, excess) {
            return found_block;
        }

        let cur_superblock = block / SUPERBLOCK_SIZE;
        let mut cur_node = self.internal_nodes + cur_superblock;

        loop {
            debug_assert!(cur_node > 0, "Current node must be greater than 0");
            let going_back = (cur_node & 1) == usize::from(FORWARD);
            if !going_back {
                let next_node = if FORWARD { cur_node + 1 } else { cur_node - 1 };
                if self.in_node_range(next_node, excess) {
                    cur_node = next_node;
                    break;
                }
            }
            cur_node /= 2;
        }

        debug_assert!(cur_node > 0, "Current node must not be zero");

        while cur_node < self.internal_nodes {
            let mut next_node = cur_node * 2 + usize::from(!FORWARD);
            if self.in_node_range(next_node, excess) {
                cur_node = next_node;
                continue;
            }

            next_node = if FORWARD {
                next_node + 1
            } else {
                next_node - 1
            };
            // If it is not one child, it must be the other
            debug_assert!(
                self.in_node_range(next_node, excess),
                "Next node must be in range"
            );
            cur_node = next_node;
        }

        let next_superblock = cur_node - self.internal_nodes;
        let start_block =
            next_superblock * SUPERBLOCK_SIZE + if FORWARD { 0 } else { SUPERBLOCK_SIZE - 1 };

        self.search_block_in_superblock::<FORWARD>(start_block, excess)
            .expect("Should find a block in the superblock")
    }

    /// Range minimum query within a word.
    #[inline]
    fn excess_rmq_in_word(
        word: u64,
        exc: &mut Excess,
        word_start: usize,
        min_exc: &mut Excess,
        min_exc_idx: &mut usize,
    ) {
        let mut min_byte_exc = *min_exc;
        let mut min_byte_idx = 0;

        for i in 0..8 {
            let shift = i * 8;
            let byte = (word >> shift) & 0xFF;

            // fwd_min is negated
            let cur_min = *exc - Excess::from(EXCESS_TABLES.fwd_min[byte as usize]);

            min_byte_idx = if cur_min < min_byte_exc {
                i
            } else {
                min_byte_idx
            };

            min_byte_exc = if cur_min < min_byte_exc {
                cur_min
            } else {
                min_byte_exc
            };

            *exc += Excess::from(EXCESS_TABLES.fwd_exc[byte as usize]);
        }

        if min_byte_exc < *min_exc {
            *min_exc = min_byte_exc;
            let shift = min_byte_idx * 8;
            *min_exc_idx = word_start
                + shift
                + EXCESS_TABLES.fwd_min_idx[(word >> shift) as usize & 0xFF] as usize;
        }
    }

    /// Checks if a node in the min-tree is within the required excess range.
    #[inline]
    fn in_node_range(&self, node: usize, excess: Excess) -> bool {
        // FIXME(B5): the sentinel is `self.len()`, not the number of words.
        debug_assert!(
            self.superblock_excess_min[node] != ((self.len() + 63) / 64) as Excess,
            "Node excess must not be the maximum value"
        );
        excess >= self.superblock_excess_min[node]
    }

    /// Range minimum query on a sequence of full words within a single block.
    fn excess_rmq_in_block(
        &self,
        start: usize,
        end: usize,
        exc: &mut Excess,
        min_exc: &mut Excess,
        min_exc_idx: &mut usize,
    ) {
        debug_assert!(start <= end, "Start must be less than or equal to end");
        if start == end {
            return;
        }

        debug_assert!(
            (start / BP_BLOCK_SIZE) == ((end - 1) / BP_BLOCK_SIZE),
            "Start and end must be in the same block"
        );
        for w in start..end {
            Self::excess_rmq_in_word(
                Self::get_word(&self.rs, w),
                exc,
                w * 64,
                min_exc,
                min_exc_idx,
            );
        }
    }

    /// Range minimum query on a sequence of full blocks within a single superblock.
    fn excess_rmq_in_superblock(
        &self,
        block_start: usize,
        block_end: usize,
        block_min_exc: &mut Excess,
        block_min_idx: &mut usize,
    ) {
        debug_assert!(
            block_start <= block_end,
            "Block start must be less than or equal to block end"
        );
        if block_start == block_end {
            return;
        }

        let superblock = block_start / SUPERBLOCK_SIZE;

        debug_assert!(
            superblock == ((block_end - 1) / SUPERBLOCK_SIZE),
            "Block start and end must be in the same superblock"
        );
        let superblock_excess = Self::get_block_excess(&self.rs, superblock * SUPERBLOCK_SIZE);

        for block in block_start..block_end {
            let block_exc = superblock_excess + Excess::from(self.block_excess_min[block]);
            if block_exc < *block_min_exc {
                *block_min_exc = block_exc;
                *block_min_idx = block;
            }
        }
    }

    /// Finds the superblock with the minimum excess in a given range of superblocks.
    fn find_min_superblock(
        &self,
        superblock_start: usize,
        superblock_end: usize,
        superblock_min_exc: &mut Excess,
        superblock_min_idx: &mut usize,
    ) {
        if superblock_start == superblock_end {
            return;
        }

        let mut cur_node = self.internal_nodes + superblock_start;
        let mut rightmost_span = superblock_start;

        let mut node_min_exc = self.superblock_excess_min[cur_node];
        let mut node_min_idx = cur_node;

        // Code below assumes that there is at least one right-turn in
        // the node-root-node path, so we must handle this case
        // separately
        if superblock_end - superblock_start == 1 {
            *superblock_min_exc = node_min_exc;
            *superblock_min_idx = superblock_start;
            return;
        }

        // Go up the tree until we find the lowest node that spans the
        // whole superblock range
        let mut h = 0;
        loop {
            debug_assert!(cur_node > 0, "Current node must be greater than 0");

            if (cur_node & 1) == 0 {
                // is a left child
                // add right subtree to candidate superblocks
                let right_sibling = cur_node + 1;
                rightmost_span += 1usize << h;

                if rightmost_span < superblock_end
                    && self.superblock_excess_min[right_sibling] < node_min_exc
                {
                    node_min_exc = self.superblock_excess_min[right_sibling];
                    node_min_idx = right_sibling;
                }

                if rightmost_span >= superblock_end - 1 {
                    cur_node += 1;
                    break;
                }
            }

            cur_node /= 2; // parent node
            h += 1;
        }

        debug_assert!(cur_node > 0, "Current node must not be zero");

        // go down until we reach superblock_end
        while rightmost_span > superblock_end - 1 {
            debug_assert!(
                cur_node < self.superblock_excess_min.len(),
                "Current node must be within bounds"
            );
            debug_assert!(h > 0, "Height must be greater than 0");

            h -= 1;
            let left_child = cur_node * 2;
            let right_child_span = 1usize << h;
            if (rightmost_span - right_child_span) >= (superblock_end - 1) {
                // go to left child
                rightmost_span -= right_child_span;
                cur_node = left_child;
            } else {
                // go to right child and add left subtree to candidate
                // subblocks
                if self.superblock_excess_min[left_child] < node_min_exc {
                    node_min_exc = self.superblock_excess_min[left_child];
                    node_min_idx = left_child;
                }

                cur_node = left_child + 1;
            }
        }

        // Check last left-turn
        if rightmost_span < superblock_end && self.superblock_excess_min[cur_node] < node_min_exc {
            node_min_exc = self.superblock_excess_min[cur_node];
            node_min_idx = cur_node;
        }

        debug_assert!(
            rightmost_span == superblock_end - 1,
            "Rightmost span must be equal to superblock end - 1"
        );

        // Now reach the minimum leaf in the found subtree (cur_node),
        // which is entirely contained in the range
        if node_min_exc < *superblock_min_exc {
            cur_node = node_min_idx;
            while cur_node < self.internal_nodes {
                cur_node *= 2;

                // Remember that past-the-end nodes are filled with size()
                if self.superblock_excess_min[cur_node + 1] < self.superblock_excess_min[cur_node] {
                    cur_node += 1;
                }
            }

            debug_assert!(
                self.superblock_excess_min[cur_node] == node_min_exc,
                "Node excess must be equal to the minimum excess found"
            );
            *superblock_min_exc = node_min_exc;
            *superblock_min_idx = cur_node - self.internal_nodes;

            debug_assert!(
                *superblock_min_idx >= superblock_start,
                "Superblock minimum index must be greater than or equal to superblock start"
            );
            debug_assert!(
                *superblock_min_idx < superblock_end,
                "Superblock minimum index must be less than superblock end"
            );
        }
    }
}

impl Access for BpVector {
    /// Returns the `pos`-th bit, or [`None`] if out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Access;
    /// use sucds::parentheses::BpVector;
    ///
    /// let bp = BpVector::from_bits([true, false])?;
    ///
    /// assert_eq!(bp.access(0), Some(true));
    /// assert_eq!(bp.access(1), Some(false));
    /// assert_eq!(bp.access(2), None);
    /// # Ok(())
    /// # }
    /// ```
    fn access(&self, pos: usize) -> Option<bool> {
        self.rs.access(pos)
    }
}

impl Rank for BpVector {
    /// Returns the number of ones from the 0-th bit to the `pos-1`-th bit, or
    /// [`None`] if `self.len() < pos`.
    ///
    /// # Complexity
    ///
    /// Constant
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank;
    /// use sucds::parentheses::BpVector;
    ///
    /// let bp = BpVector::from_bits([true, false, true, false])?;
    ///
    /// assert_eq!(bp.rank1(1), Some(1));
    /// assert_eq!(bp.rank1(3), Some(2));
    /// assert_eq!(bp.rank1(5), None);
    /// # Ok(())
    /// # }
    /// ```
    fn rank1(&self, pos: usize) -> Option<usize> {
        self.rs.rank1(pos)
    }

    /// Returns the number of zeros from the 0-th bit to the `pos-1`-th bit, or
    /// [`None`] if `self.len() < pos`.
    ///
    /// # Complexity
    ///
    /// Constant
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank;
    /// use sucds::parentheses::BpVector;
    ///
    /// let bp = BpVector::from_bits([true, false, true, false])?;
    ///
    /// assert_eq!(bp.rank0(1), Some(0));
    /// assert_eq!(bp.rank0(4), Some(2));
    /// assert_eq!(bp.rank0(5), None);
    /// # Ok(())
    /// # }
    /// ```
    fn rank0(&self, pos: usize) -> Option<usize> {
        self.rs.rank0(pos)
    }
}

impl Select for BpVector {
    /// Searches the position of the `k`-th bit set, or
    /// [`None`] if `self.num_ones() <= k`.
    ///
    /// # Complexity
    ///
    /// Logarithmic
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Select;
    /// use sucds::parentheses::BpVector;
    ///
    /// let bp = BpVector::from_bits([true, true, false, false])?.select1_hints();
    ///
    /// assert_eq!(bp.select1(1), Some(1));
    /// assert_eq!(bp.select1(2), None);
    /// # Ok(())
    /// # }
    /// ```
    fn select1(&self, k: usize) -> Option<usize> {
        self.rs.select1(k)
    }

    /// Searches the position of the `k`-th bit unset, or
    /// [`None`] if `self.num_zeros() <= k`.
    ///
    /// # Complexity
    ///
    /// Logarithmic
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Select;
    /// use sucds::parentheses::BpVector;
    ///
    /// let bp = BpVector::from_bits([true, true, false, false])?.select0_hints();
    ///
    /// assert_eq!(bp.select0(0), Some(2));
    /// assert_eq!(bp.select0(2), None);
    /// # Ok(())
    /// # }
    /// ```
    fn select0(&self, k: usize) -> Option<usize> {
        self.rs.select0(k)
    }
}

impl Serializable for BpVector {
    fn serialize_into<W: Write>(&self, mut writer: W) -> Result<usize> {
        let mut mem = 0;
        mem += self.rs.serialize_into(&mut writer)?;
        mem += self.internal_nodes.serialize_into(&mut writer)?;
        mem += self.block_excess_min.serialize_into(&mut writer)?;
        mem += self.superblock_excess_min.serialize_into(&mut writer)?;
        Ok(mem)
    }

    /// Deserializes the data structure, and checks the indexes by rebuilding them from the bit vector,
    /// which also checks that the bit vector is balanced.
    ///
    /// # Complexity
    ///
    /// $`O(u)`$, where $`u`$ is the number of bits. Rebuilding the indexes scans the bits.
    fn deserialize_from<R: Read>(mut reader: R) -> Result<Self> {
        Self::deserialize_with(&mut reader, true)
    }

    /// Deserializes the data structure without checking the indexes.
    ///
    /// # Complexity
    ///
    /// $`O(u)`$, where $`u`$ is the number of bits. It skips rebuilding the indexes.
    fn deserialize_from_unchecked<R: Read>(mut reader: R) -> Result<Self> {
        Self::deserialize_with(&mut reader, false)
    }

    /// Deserializes the data structure from the shared bytes in the same manner as
    /// [`Self::deserialize_from()`], sharing its arrays with `bytes`.
    ///
    /// # Complexity
    ///
    /// That of [`Self::deserialize_from()`], except that the arrays are shared in constant time.
    fn deserialize_from_bytes(bytes: &mut Bytes) -> Result<Self> {
        Self::deserialize_with(&mut Shared(bytes), true)
    }

    /// Deserializes the data structure from the shared bytes in the same manner as
    /// [`Self::deserialize_from_unchecked()`], sharing its arrays with `bytes`.
    ///
    /// # Complexity
    ///
    /// That of [`Self::deserialize_from_unchecked()`], except that the arrays are shared in constant time.
    fn deserialize_from_bytes_unchecked(bytes: &mut Bytes) -> Result<Self> {
        Self::deserialize_with(&mut Shared(bytes), false)
    }

    fn size_in_bytes(&self) -> usize {
        self.rs.size_in_bytes()
            + self.internal_nodes.size_in_bytes()
            + self.block_excess_min.size_in_bytes()
            + self.superblock_excess_min.size_in_bytes()
    }
}

impl BpVector {
    fn deserialize_with<Src: Source>(src: &mut Src, checked: bool) -> Result<Self> {
        let rs: Rank9Sel = src.read(checked)?;
        let internal_nodes: usize = src.read(checked)?;
        let block_excess_min: Storage<BlockMinExcess> = src.read(checked)?;
        let superblock_excess_min: Storage<Excess> = src.read(checked)?;
        let bp = Self {
            rs,
            internal_nodes,
            block_excess_min,
            superblock_excess_min,
        };
        if checked {
            bp.validate()?;
        }
        Ok(bp)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::storage::tests::aligned;

    /// Builds bits from a string of parentheses.
    fn parse(s: &str) -> Vec<bool> {
        s.chars()
            .map(|c| match c {
                '(' => true,
                ')' => false,
                _ => panic!("Invalid character in parenthesis string"),
            })
            .collect()
    }

    fn bp(s: &str) -> BpVector {
        BpVector::from_bits(parse(s)).unwrap()
    }

    /// Xorshift64 for deterministic random inputs without dependencies.
    struct XorShift(u64);

    impl XorShift {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }

        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }

    /// Generates a random balanced sequence of `2 * pairs` bits.
    ///
    /// `open_percent` is the probability (in percent) to open a parenthesis when both are allowed,
    /// so a higher value builds deeper trees.
    fn gen_balanced(pairs: usize, open_percent: usize, seed: u64) -> Vec<bool> {
        let mut rng = XorShift(seed);
        let mut bits = Vec::with_capacity(2 * pairs);
        let (mut opened, mut excess) = (0, 0);
        while bits.len() < 2 * pairs {
            let open = if excess == 0 {
                true
            } else if opened == pairs {
                false
            } else {
                rng.below(100) < open_percent
            };
            if open {
                opened += 1;
                excess += 1;
            } else {
                excess -= 1;
            }
            bits.push(open);
        }
        bits
    }

    /// Naive reference answering the queries with a stack and a linear scan.
    struct Naive {
        bits: Vec<bool>,
        matches: Vec<usize>,
        parents: Vec<Option<usize>>,
        excess: Vec<usize>,
    }

    impl Naive {
        fn new(bits: &[bool]) -> Self {
            let mut matches = vec![0; bits.len()];
            let mut parents = vec![None; bits.len()];
            let mut excess = vec![0];
            let mut stack = vec![];
            for (i, &b) in bits.iter().enumerate() {
                if b {
                    parents[i] = stack.last().copied();
                    stack.push(i);
                } else {
                    let j = stack.pop().unwrap();
                    matches[i] = j;
                    matches[j] = i;
                }
                let e = *excess.last().unwrap();
                excess.push(if b { e + 1 } else { e - 1 });
            }
            assert!(stack.is_empty());
            Self {
                bits: bits.to_vec(),
                matches,
                parents,
                excess,
            }
        }

        fn excess_rmq(&self, range: Range<usize>) -> (usize, usize) {
            let mut best = range.start;
            for i in range {
                if self.excess[i] < self.excess[best] {
                    best = i;
                }
            }
            (best, self.excess[best])
        }
    }

    /// Checks every query against the naive reference, with `num_rmq` random ranges.
    fn check(bits: &[bool], num_rmq: usize, seed: u64) {
        let bp = BpVector::from_bits(bits.iter().copied()).unwrap();
        let naive = Naive::new(bits);
        let n = bits.len();

        for i in 0..=n {
            assert_eq!(bp.excess(i), Some(naive.excess[i]), "excess({})", i);
        }
        assert_eq!(bp.excess(n + 1), None);

        for (i, &b) in naive.bits.iter().enumerate() {
            if b {
                assert_eq!(
                    bp.find_close(i),
                    Some(naive.matches[i]),
                    "find_close({})",
                    i
                );
                assert_eq!(bp.find_open(i), None, "find_open({})", i);
                assert_eq!(bp.enclose(i), naive.parents[i], "enclose({})", i);
            } else {
                assert_eq!(bp.find_open(i), Some(naive.matches[i]), "find_open({})", i);
                assert_eq!(bp.find_close(i), None, "find_close({})", i);
                assert_eq!(bp.enclose(i), None, "enclose({})", i);
            }
        }
        assert_eq!(bp.find_close(n), None);
        assert_eq!(bp.find_open(n), None);
        assert_eq!(bp.enclose(n), None);

        let mut rng = XorShift(seed);
        for _ in 0..num_rmq {
            let a = rng.below(n + 1);
            let b = a + rng.below(n + 1 - a);
            let range = a..b + 1;
            assert_eq!(
                bp.excess_rmq(range.clone()),
                Some(naive.excess_rmq(range.clone())),
                "excess_rmq({:?})",
                range
            );
        }
        assert_eq!(bp.excess_rmq(0..n + 2), None);
    }

    // Ported from the thesis tests.

    #[test]
    fn test_excess() {
        let bp = bp("(()(()))");
        let expected = [0, 1, 2, 1, 2, 3, 2, 1, 0];
        for (i, &e) in expected.iter().enumerate() {
            assert_eq!(bp.excess(i), Some(e));
        }
        assert_eq!(bp.excess(9), None);
    }

    #[test]
    fn test_find_close() {
        let bp = bp("(()(()))");
        assert_eq!(bp.find_close(0), Some(7));
        assert_eq!(bp.find_close(1), Some(2));
        assert_eq!(bp.find_close(3), Some(6));
        assert_eq!(bp.find_close(4), Some(5));
    }

    #[test]
    fn test_find_close_on_closing_paren() {
        let bp = bp("()");
        assert_eq!(bp.find_close(1), None);
        assert_eq!(bp.find_close(2), None);
    }

    #[test]
    fn test_find_open() {
        let bp = bp("(()(()))");
        assert_eq!(bp.find_open(2), Some(1));
        assert_eq!(bp.find_open(5), Some(4));
        assert_eq!(bp.find_open(6), Some(3));
        assert_eq!(bp.find_open(7), Some(0));
    }

    #[test]
    fn test_find_open_on_opening_paren() {
        let bp = bp("()");
        assert_eq!(bp.find_open(0), None);
        assert_eq!(bp.find_open(2), None);
    }

    #[test]
    fn test_excess_rmq() {
        let bp = bp("((()())((())()))");
        assert_eq!(bp.excess_rmq(0..17), Some((0, 0)));
        assert_eq!(bp.excess_rmq(1..16), Some((1, 1)));
        assert_eq!(bp.excess_rmq(2..7), Some((2, 2)));
    }

    #[test]
    fn test_long_string_for_rmq() {
        let s = "((()())((())()))".repeat(100);
        let bp = bp(&s);
        let naive = Naive::new(&parse(&s));
        let (pos, min) = naive.excess_rmq(50..1501);
        assert_eq!(bp.excess_rmq(50..1501), Some((pos, min)));
    }

    // Construction.

    #[test]
    fn test_empty() {
        let bp = BpVector::from_bits([]).unwrap();
        assert!(bp.is_empty());
        assert_eq!(bp, BpVector::default());
        assert_eq!(bp.excess(0), Some(0));
        assert_eq!(bp.excess(1), None);
        assert_eq!(bp.find_close(0), None);
        assert_eq!(bp.find_open(0), None);
        assert_eq!(bp.enclose(0), None);
        assert_eq!(bp.excess_rmq(0..1), Some((0, 0)));
        assert_eq!(bp.excess_rmq(0..0), None);
        assert_eq!(bp.excess_rmq(0..2), None);
    }

    #[test]
    fn test_unbalanced() {
        for s in ["(", ")", ")(", "(()", "())", "())(()"] {
            let e = BpVector::from_bits(parse(s));
            assert!(
                matches!(e, Err(SucdsError::InvalidArgument(_))),
                "{} must be rejected",
                s
            );
        }
    }

    #[test]
    fn test_accessors() {
        let bp = bp("(()(()))").select1_hints().select0_hints();
        assert_eq!(bp.len(), 8);
        assert_eq!(bp.num_ones(), 4);
        assert_eq!(bp.num_zeros(), 4);
        assert_eq!(bp.bit_vector().len(), 8);
        assert_eq!(bp.rank9sel().len(), 8);
        assert_eq!(bp.access(3), Some(true));
        assert_eq!(bp.rank1(4), Some(3));
        assert_eq!(bp.rank0(4), Some(1));
        assert_eq!(bp.select1(3), Some(4));
        assert_eq!(bp.select0(3), Some(7));
    }

    #[test]
    fn test_min_tree() {
        const SUPERBLOCK_LEN: usize = 64 * BP_BLOCK_SIZE * SUPERBLOCK_SIZE;

        // Both full and partial last levels of the tree, with a partial last superblock.
        for n_superblocks in [1, 2, 3, 5, 8, 13] {
            let len = n_superblocks * SUPERBLOCK_LEN - 100;
            let bits = gen_balanced(len / 2, 55, n_superblocks as u64);
            let bp = BpVector::from_bits(bits.iter().copied()).unwrap();
            let naive = Naive::new(&bits);

            let tree = &bp.superblock_excess_min;
            let leaves = bp.internal_nodes;
            assert_eq!(leaves, n_superblocks.next_power_of_two());
            assert_eq!(tree.len(), leaves + n_superblocks);

            // A leaf is the minimum excess in its superblock, including both ends.
            for i in 0..n_superblocks {
                let beg = i * SUPERBLOCK_LEN;
                let end = (beg + SUPERBLOCK_LEN).min(len);
                let expected = *naive.excess[beg..=end].iter().min().unwrap();
                assert_eq!(tree[leaves + i], expected as Excess, "leaf {}", i);
            }

            // An internal node is the minimum of its children, or `len` if it has none.
            for node in 1..leaves {
                let expected = (2 * node..2 * node + 2)
                    .filter_map(|child| tree.get(child).copied())
                    .min()
                    .unwrap_or(len as Excess);
                assert_eq!(tree[node], expected, "node {} of {}", node, tree.len());
            }
        }
    }

    // Differential tests against the naive reference.

    #[test]
    fn test_single_pair() {
        check(&parse("()"), 10, 1);
    }

    #[test]
    fn test_word_boundaries() {
        // Lengths around multiples of the word, block (256), and superblock (8192) sizes.
        for &pairs in &[31, 32, 33, 64, 127, 128, 129, 4095, 4096, 4097] {
            check(&gen_balanced(pairs, 50, pairs as u64), 200, pairs as u64);
        }
    }

    #[test]
    fn test_random_shallow() {
        check(&gen_balanced(50_000, 40, 13), 1000, 13);
    }

    #[test]
    fn test_random_balanced() {
        check(&gen_balanced(50_000, 50, 42), 1000, 42);
    }

    #[test]
    fn test_random_deep() {
        check(&gen_balanced(50_000, 65, 7), 1000, 7);
    }

    #[test]
    fn test_fully_nested() {
        // (((...))) crossing several superblocks
        let pairs = 20_000;
        let bits: Vec<bool> = (0..2 * pairs).map(|i| i < pairs).collect();
        check(&bits, 1000, 3);
    }

    #[test]
    fn test_wide_forest() {
        // ()()()... crossing several superblocks
        let bits: Vec<bool> = (0..40_000).map(|i| i % 2 == 0).collect();
        check(&bits, 1000, 5);
    }

    #[test]
    fn test_nested_forest() {
        // Pairs matching across blocks and superblocks next to each other.
        let mut bits = vec![];
        for depth in [100, 300, 3000, 5000, 1, 9000] {
            bits.extend((0..2 * depth).map(|i| i < depth));
        }
        check(&bits, 1000, 11);
    }

    // Property tests against the naive reference.

    /// Builds a balanced sequence from `choices`, opening a parenthesis where the choice is `true`
    /// (or the excess is zero) and closing the remaining ones at the end.
    fn balanced_from_choices(choices: &[bool]) -> Vec<bool> {
        let mut bits = Vec::with_capacity(2 * choices.len());
        let mut excess = 0usize;
        for &choice in choices {
            let open = choice || excess == 0;
            if open {
                excess += 1;
            } else {
                excess -= 1;
            }
            bits.push(open);
        }
        bits.extend(core::iter::repeat(false).take(excess));
        bits
    }

    /// Strategy of balanced sequences of up to about `2 * max_choices` bits,
    /// whose depth varies with the probability of opening a parenthesis.
    fn balanced(max_choices: usize) -> impl proptest::strategy::Strategy<Value = Vec<bool>> {
        use proptest::prelude::*;
        (0.3f64..0.7).prop_flat_map(move |p| {
            proptest::collection::vec(proptest::bool::weighted(p), 0..max_choices)
                .prop_map(|choices| balanced_from_choices(&choices))
        })
    }

    #[test]
    fn test_balanced_from_choices() {
        for choices in [
            vec![],
            vec![false],
            vec![true],
            vec![false, false, true, false],
            vec![true, true, false, true],
        ] {
            let bits = balanced_from_choices(&choices);
            assert!(BpVector::is_balanced(&BitVector::from_bits(
                bits.iter().copied()
            )));
        }
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(256))]

        #[test]
        fn proptest_small(bits in balanced(300), seed in proptest::prelude::any::<u64>()) {
            check(&bits, 100, seed | 1);
        }
    }

    proptest::proptest! {
        // Sequences crossing blocks, superblocks, and levels of the min-tree.
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(32))]

        #[test]
        fn proptest_large(bits in balanced(40_000), seed in proptest::prelude::any::<u64>()) {
            check(&bits, 100, seed | 1);
        }
    }

    // Serialization.

    fn example_bp() -> BpVector {
        BpVector::from_bits(gen_balanced(10_000, 55, 99))
            .unwrap()
            .select1_hints()
            .select0_hints()
    }

    #[test]
    fn test_serialize() {
        let bp = example_bp();
        let mut bytes = vec![];
        let size = bp.serialize_into(&mut bytes).unwrap();
        let other = BpVector::deserialize_from(&bytes[..]).unwrap();
        assert_eq!(bp, other);
        assert_eq!(size, bytes.len());
        assert_eq!(size, bp.size_in_bytes());
    }

    #[test]
    fn test_serialize_empty() {
        let bp = BpVector::default();
        let mut bytes = vec![];
        let size = bp.serialize_into(&mut bytes).unwrap();
        let other = BpVector::deserialize_from(&bytes[..]).unwrap();
        assert_eq!(bp, other);
        assert_eq!(size, bp.size_in_bytes());
    }

    #[test]
    fn test_deserialize_unchecked() {
        let bp = example_bp();
        let mut bytes = vec![];
        bp.serialize_into(&mut bytes).unwrap();
        let other = BpVector::deserialize_from_unchecked(&bytes[..]).unwrap();
        assert_eq!(bp, other);
    }

    #[test]
    fn test_deserialize_from_bytes_shared() {
        let bp = example_bp();
        let mut src = vec![];
        bp.serialize_into(&mut src).unwrap();
        for checked in [true, false] {
            let mut bytes = aligned(&src);
            let other = if checked {
                BpVector::deserialize_from_bytes(&mut bytes).unwrap()
            } else {
                BpVector::deserialize_from_bytes_unchecked(&mut bytes).unwrap()
            };
            assert_eq!(bp, other);
            assert!(bytes.is_empty());
            if cfg!(target_endian = "little") {
                assert!(other.block_excess_min.is_shared());
                assert!(other.superblock_excess_min.is_shared());
            }
        }
    }

    #[test]
    fn test_deserialize_truncated() {
        let bp = example_bp();
        let mut bytes = vec![];
        bp.serialize_into(&mut bytes).unwrap();
        for len in [0, 8, bp.rs.size_in_bytes(), bytes.len() - 1] {
            assert!(BpVector::deserialize_from(&bytes[..len]).is_err());
            assert!(BpVector::deserialize_from_unchecked(&bytes[..len]).is_err());
        }
    }

    /// Serializes `bp` with its block minimums modified by `f`.
    fn corrupted<F>(f: F) -> Vec<u8>
    where
        F: FnOnce(&mut BpVector),
    {
        let mut bp = example_bp();
        f(&mut bp);
        let mut bytes = vec![];
        bp.serialize_into(&mut bytes).unwrap();
        bytes
    }

    #[test]
    fn test_deserialize_inconsistent_block_min() {
        let bytes = corrupted(|bp| bp.block_excess_min.update(|v| v[3] -= 1));
        let e = BpVector::deserialize_from(&bytes[..]);
        assert!(matches!(e, Err(SucdsError::InvalidData(_))));
        let e = BpVector::deserialize_from_bytes(&mut aligned(&bytes));
        assert!(matches!(e, Err(SucdsError::InvalidData(_))));
    }

    #[test]
    fn test_deserialize_inconsistent_superblock_min() {
        let bytes = corrupted(|bp| bp.superblock_excess_min.update(|v| v.push(0)));
        let e = BpVector::deserialize_from(&bytes[..]);
        assert!(matches!(e, Err(SucdsError::InvalidData(_))));
    }

    #[test]
    fn test_deserialize_inconsistent_internal_nodes() {
        let bytes = corrupted(|bp| bp.internal_nodes += 1);
        let e = BpVector::deserialize_from(&bytes[..]);
        assert!(matches!(e, Err(SucdsError::InvalidData(_))));
    }

    #[test]
    fn test_deserialize_unbalanced() {
        // A consistent Rank9Sel of an unbalanced bit vector, followed by the index of a balanced one.
        let bp = bp("(())");
        let rs = Rank9Sel::from_bits(parse("))(("));
        let mut bytes = vec![];
        rs.serialize_into(&mut bytes).unwrap();
        let mut bp_bytes = vec![];
        bp.serialize_into(&mut bp_bytes).unwrap();
        bytes.extend_from_slice(&bp_bytes[bp.rs.size_in_bytes()..]);
        let e = BpVector::deserialize_from(&bytes[..]);
        assert!(matches!(e, Err(SucdsError::InvalidData(_))));
    }

    #[test]
    fn test_deserialize_unchecked_skips_index_check() {
        let bytes = corrupted(|bp| bp.block_excess_min.update(|v| v[3] -= 1));
        assert!(BpVector::deserialize_from_unchecked(&bytes[..]).is_ok());
    }
}
