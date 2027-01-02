//! Time- and space-efficient data structure for a sequence of integers,
//! supporting some queries such as ranking, selection, and intersection.

use alloc::vec::Vec;

use core::ops::Range;

use crate::bit_vectors::{Access, BitVector, Rank, Select};
use crate::int_vectors::CompactVector;
use crate::io::{Read, Write};
use crate::serial::{Bytes, Shared, Source};
use crate::utils;
use crate::Result;
use crate::Serializable;
use crate::SucdsError;

/// Time- and space-efficient data structure for a sequence of integers,
/// supporting some queries such as ranking, selection, and intersection.
///
/// [`WaveletMatrix`] stores a sequence of integers and provides myriad operations on the sequence.
/// When a sequence stores $`n`$ integers from $`[0, \sigma)`$,
/// most of the operations run in $`O(\lg \sigma)`$ time, using  $`O(n \lg \sigma )`$ bits of memory
/// (assuming bit vectors in constant-time and linear-space).
///
/// # Examples
///
/// ```
/// # fn main() -> sucds::Result<()> {
/// use sucds::bit_vectors::Rank9Sel;
/// use sucds::char_sequences::WaveletMatrix;
/// use sucds::int_vectors::CompactVector;
///
/// let text = "banana";
/// let len = text.chars().count();
///
/// // It accepts an integer representable in 8 bits.
/// let mut seq = CompactVector::new(8)?;
/// seq.extend(text.chars().map(|c| c as u64))?;
/// let wm = WaveletMatrix::new(seq, |bv| {
///     Rank9Sel::new(bv).select1_hints().select0_hints()
/// })?;
///
/// assert_eq!(wm.len(), len);
/// assert_eq!(wm.max_value(), 'n' as u64);
/// assert_eq!(wm.alph_width(), 7);
///
/// assert_eq!(wm.access(2), Some('n' as u64));
/// assert_eq!(wm.rank(3, 'a' as u64), Some(1));
/// assert_eq!(wm.select(1, 'n' as u64), Some(4));
/// # Ok(())
/// # }
/// ```
///
/// # Credits
///
/// This is a yet another Rust port of [hillbig's waveletMatrix](https://github.com/hillbig/waveletTree/blob/master/waveletMatrix.go).
///
/// # References
///
/// - F. Claude, and G. Navarro, "The Wavelet Matrix," In SPIRE 2012.
#[derive(Default, Debug, Clone, PartialEq, Eq)]
pub struct WaveletMatrix<B> {
    layers: Vec<B>,
    // Number of zeros in each layer.
    zeros: Vec<usize>,
    len: usize,
    max_value: u64,
}

impl<B> WaveletMatrix<B>
where
    B: Access + Rank + Select,
{
    /// Creates a new instance from an input sequence `seq`.
    ///
    /// # Arguments
    ///
    /// - `seq`: Sequence of integers to be stored.
    /// - `build_layer`: Function to build each layer from a [`BitVector`].
    ///   The resulting layer must support [`Access`], [`Rank`], and [`Select`] (both select1 and select0).
    ///
    /// # Errors
    ///
    /// An error is returned if `seq` is empty.
    pub fn new<F>(seq: CompactVector, mut build_layer: F) -> Result<Self>
    where
        F: FnMut(BitVector) -> B,
    {
        if seq.is_empty() {
            return Err(SucdsError::invalid_argument("seq must not be empty."));
        }

        let len = seq.len();
        let max_value = seq.iter().max().unwrap();
        let alph_width = utils::needed_bits(max_value);

        let mut zeros = seq;
        let mut ones = CompactVector::new(alph_width).unwrap();
        let mut layers = vec![];
        let mut layer_zeros = vec![];

        for depth in 0..alph_width {
            let mut next_zeros = CompactVector::new(alph_width).unwrap();
            let mut next_ones = CompactVector::new(alph_width).unwrap();
            let mut bv = BitVector::new();
            Self::filter(
                &zeros,
                alph_width - depth - 1,
                &mut next_zeros,
                &mut next_ones,
                &mut bv,
            );
            Self::filter(
                &ones,
                alph_width - depth - 1,
                &mut next_zeros,
                &mut next_ones,
                &mut bv,
            );
            layer_zeros.push(next_zeros.len());
            zeros = next_zeros;
            ones = next_ones;
            layers.push(build_layer(bv));
        }

        Ok(Self {
            layers,
            zeros: layer_zeros,
            len,
            max_value,
        })
    }

    fn filter(
        seq: &CompactVector,
        shift: usize,
        next_zeros: &mut CompactVector,
        next_ones: &mut CompactVector,
        bv: &mut BitVector,
    ) {
        for val in seq.iter() {
            let bit = ((val >> shift) & 1) == 1;
            bv.push_bit(bit);
            if bit {
                next_ones.push_int(val).unwrap();
            } else {
                next_zeros.push_int(val).unwrap();
            }
        }
    }

    /// Returns the `pos`-th integer, or [`None`] if `self.len() <= pos`.
    ///
    /// # Arguments
    ///
    /// - `pos`: Position to access.
    ///
    /// # Complexity
    ///
    /// $`O(\lg \sigma)`$
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("banana".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// assert_eq!(wm.access(2), Some('n' as u64));
    /// assert_eq!(wm.access(5), Some('a' as u64));
    /// assert_eq!(wm.access(6), None);
    /// # Ok(())
    /// # }
    /// ```
    // NOTE(kampersanda): We should not use `get()` because it has been already used in most std
    // containers with different type annotations.
    #[inline(always)]
    pub fn access(&self, mut pos: usize) -> Option<u64> {
        if self.len() <= pos {
            return None;
        }
        let mut val = 0;
        for (layer, &zeros) in self.layers.iter().zip(&self.zeros) {
            val <<= 1;
            if layer.access(pos).unwrap() {
                val |= 1;
                pos = layer.rank1(pos).unwrap() + zeros;
            } else {
                pos = layer.rank0(pos).unwrap();
            }
        }
        Some(val)
    }

    /// Returns the number of occurrence of `val` in the range `0..pos`,
    /// or [`None`] if `self.len() < pos`.
    ///
    /// # Arguments
    ///
    /// - `pos`: Position to be searched.
    /// - `val`: Integer to be searched.
    ///
    /// # Complexity
    ///
    /// $`O(\lg \sigma)`$
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("banana".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// assert_eq!(wm.rank(3, 'a' as u64), Some(1));
    /// assert_eq!(wm.rank(5, 'c' as u64), Some(0));
    /// assert_eq!(wm.rank(7, 'b' as u64), None);
    /// # Ok(())
    /// # }
    /// ```
    #[inline(always)]
    pub fn rank(&self, pos: usize, val: u64) -> Option<usize> {
        self.rank_range(0..pos, val)
    }

    /// Returns the number of occurrence of `val` in the given `range`,
    /// or [`None`] if `range` is out of bounds.
    ///
    /// # Arguments
    ///
    /// - `range`: Position range to be searched.
    /// - `val`: Integer to be searched.
    ///
    /// # Complexity
    ///
    /// $`O(\lg \sigma)`$
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("banana".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// assert_eq!(wm.rank_range(1..4, 'a' as u64), Some(2));
    /// assert_eq!(wm.rank_range(2..4, 'c' as u64), Some(0));
    /// assert_eq!(wm.rank_range(4..7, 'b' as u64), None);
    /// # Ok(())
    /// # }
    /// ```
    #[inline]
    pub fn rank_range(&self, range: Range<usize>, val: u64) -> Option<usize> {
        if range.is_empty() {
            return Some(0);
        }
        if self.len() < range.end {
            return None;
        }
        if val > self.max_value {
            return Some(0);
        }

        let mut start_pos = range.start;
        let mut end_pos = range.end;

        // NOTE(kampersanda): rank should be safe because of the precheck.
        for (depth, layer) in self.layers.iter().enumerate() {
            let bit = Self::get_msb(val, depth, self.alph_width());
            if bit {
                let zeros = self.zeros[depth];
                start_pos = layer.rank1(start_pos).unwrap() + zeros;
                end_pos = layer.rank1(end_pos).unwrap() + zeros;
            } else {
                start_pos = layer.rank0(start_pos).unwrap();
                end_pos = layer.rank0(end_pos).unwrap();
            }
        }
        Some((start_pos..end_pos).len())
    }

    /// Returns the occurrence position of `k`-th `val`,
    /// or [`None`] if there is no such an occurrence.
    ///
    /// # Arguments
    ///
    /// - `k`: Rank to be searched.
    /// - `val`: Integer to be searched.
    ///
    /// # Complexity
    ///
    /// $`O(\lg \sigma)`$
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("banana".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// assert_eq!(wm.select(1, 'a' as u64), Some(3));
    /// assert_eq!(wm.select(0, 'c' as u64), None);
    /// # Ok(())
    /// # }
    /// ```
    #[inline(always)]
    pub fn select(&self, k: usize, val: u64) -> Option<usize> {
        if val > self.max_value || self.len() <= k {
            return None;
        }
        self.select_helper(k, val, 0, 0)
    }

    #[inline]
    fn select_helper(&self, mut k: usize, val: u64, mut pos: usize, depth: usize) -> Option<usize> {
        if depth == self.alph_width() {
            return Some(pos + k);
        }
        let bit = Self::get_msb(val, depth, self.alph_width());
        let layer = &self.layers[depth];
        if bit {
            let zeros = self.zeros[depth];
            // NOTE(kampersanda): rank should be safe.
            pos = layer.rank1(pos).unwrap() + zeros;
            k = self.select_helper(k, val, pos, depth + 1)?;
            layer.select1(k - zeros)
        } else {
            // NOTE(kampersanda): rank should be safe.
            pos = layer.rank0(pos).unwrap();
            k = self.select_helper(k, val, pos, depth + 1)?;
            layer.select0(k)
        }
    }

    /// Returns `k`-th smallest value in the given `range`,
    /// or [`None`] if `range.len() <= k` or `range` is out of bounds.
    ///
    /// # Arguments
    ///
    /// - `range`: Position range to be searched.
    /// - `k`: Integer to be searched.
    ///
    /// # Complexity
    ///
    /// $`O(\lg \sigma)`$
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("banana".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// assert_eq!(wm.quantile(1..4, 0), Some('a' as u64)); // The 0th in "ana" should be "a"
    /// assert_eq!(wm.quantile(1..4, 1), Some('a' as u64)); // The 1st in "ana" should be "a"
    /// assert_eq!(wm.quantile(1..4, 2), Some('n' as u64)); // The 1st in "ana" should be "n"
    /// assert_eq!(wm.quantile(1..4, 3), None);
    /// # Ok(())
    /// # }
    /// ```
    #[inline]
    pub fn quantile(&self, range: Range<usize>, mut k: usize) -> Option<u64> {
        if range.len() <= k {
            return None;
        }
        if self.len() < range.end {
            return None;
        }

        let mut val = 0;
        let mut start_pos = range.start;
        let mut end_pos = range.end;

        for (layer, &layer_zeros) in self.layers.iter().zip(&self.zeros) {
            val <<= 1;
            // NOTE(kampersanda): rank should be safe because of the precheck.
            let zero_start_pos = layer.rank0(start_pos).unwrap();
            let zero_end_pos = layer.rank0(end_pos).unwrap();
            let zeros = zero_end_pos - zero_start_pos;
            if k < zeros {
                start_pos = zero_start_pos;
                end_pos = zero_end_pos;
            } else {
                k -= zeros;
                val |= 1;
                start_pos = layer_zeros + start_pos - zero_start_pos;
                end_pos = layer_zeros + end_pos - zero_end_pos;
            }
        }
        Some(val)
    }

    /// Returns the all integers co-occurred more than `k` times in given `ranges`,
    /// or [`None`] if any range in `ranges` is out of bounds.
    ///
    /// Note that `Some(vec![])`, not [`None`], will be returned if there is no occurrence.
    ///
    /// # Arguments
    ///
    /// - `ranges`: Ranges to be searched.
    /// - `k`: Occurrence threshold.
    ///
    /// # Complexity
    ///
    /// $`O( \min(\sigma, j_1 - i_1, \dots, j_r - i_r ) )`$ for `ranges` is $`[(i_1,j_1),\dots,(i_r,j_r)]`$.[^intersect]
    ///
    /// [^intersect]: A tighter bound is analyzed in the paper: Gagie, Travis, Gonzalo Navarro, and Simon J. Puglisi.
    /// "New algorithms on wavelet trees and applications to information retrieval." Theoretical Computer Science 426 (2012): 25-41.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("banana".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// // Intersections among "ana", "na", and "ba".
    /// assert_eq!(
    ///     wm.intersect(&[1..4, 4..6, 0..2], 0),
    ///     Some(vec!['a' as u64, 'b' as u64, 'n' as u64])
    /// );
    /// assert_eq!(
    ///     wm.intersect(&[1..4, 4..6, 0..2], 1),
    ///     Some(vec!['a' as u64, 'n' as u64])
    /// );
    /// assert_eq!(
    ///     wm.intersect(&[1..4, 4..6, 0..2], 2),
    ///     Some(vec!['a' as u64])
    /// );
    /// assert_eq!(
    ///     wm.intersect(&[1..4, 4..6, 0..2], 3),
    ///     Some(vec![])
    /// );
    /// # Ok(())
    /// # }
    /// ```
    #[inline(always)]
    pub fn intersect(&self, ranges: &[Range<usize>], k: usize) -> Option<Vec<u64>> {
        if ranges.iter().any(|r| self.len() < r.end) {
            return None;
        }
        if self.is_empty() {
            return Some(vec![]);
        }
        self.intersect_helper(ranges, k, 0, 0)
    }

    #[inline]
    fn intersect_helper(
        &self,
        ranges: &[Range<usize>],
        k: usize,
        depth: usize,
        prefix: u64,
    ) -> Option<Vec<u64>> {
        if depth == self.alph_width() {
            return Some(vec![prefix]);
        }

        let mut zero_ranges = vec![];
        let mut one_ranges = vec![];

        let layer = &self.layers[depth];
        let layer_zeros = self.zeros[depth];
        for range in ranges {
            if self.len() < range.end {
                return None;
            }
            // NOTE(kampersanda): An empty range should be skipped because it is never co-occurred.
            if range.is_empty() {
                continue;
            }

            let start_pos = range.start;
            let end_pos = range.end;

            // NOTE(kampersanda): rank should be safe because of the precheck.
            let zero_start_pos = layer.rank0(start_pos).unwrap();
            let zero_end_pos = layer.rank0(end_pos).unwrap();
            let one_start_pos = layer_zeros + start_pos - zero_start_pos;
            let one_end_pos = layer_zeros + end_pos - zero_end_pos;

            if zero_end_pos - zero_start_pos > 0 {
                zero_ranges.push(zero_start_pos..zero_end_pos)
            }
            if one_end_pos - one_start_pos > 0 {
                one_ranges.push(one_start_pos..one_end_pos)
            }
        }

        let mut ret = vec![];
        if zero_ranges.len() > k {
            ret.extend_from_slice(&self.intersect_helper(
                &zero_ranges,
                k,
                depth + 1,
                prefix << 1,
            )?);
        }
        if one_ranges.len() > k {
            ret.extend_from_slice(&self.intersect_helper(
                &one_ranges,
                k,
                depth + 1,
                (prefix << 1) | 1,
            )?);
        }
        Some(ret)
    }

    #[inline(always)]
    const fn get_msb(val: u64, pos: usize, width: usize) -> bool {
        ((val >> (width - pos - 1)) & 1) == 1
    }

    /// Creates an iterator for enumerating integers.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() -> sucds::Result<()> {
    /// use sucds::bit_vectors::Rank9Sel;
    /// use sucds::char_sequences::WaveletMatrix;
    /// use sucds::int_vectors::CompactVector;
    ///
    /// let mut seq = CompactVector::new(8)?;
    /// seq.extend("ban".chars().map(|c| c as u64))?;
    /// let wm = WaveletMatrix::new(seq, Rank9Sel::new)?;
    ///
    /// let mut it = wm.iter();
    /// assert_eq!(it.next(), Some('b' as u64));
    /// assert_eq!(it.next(), Some('a' as u64));
    /// assert_eq!(it.next(), Some('n' as u64));
    /// assert_eq!(it.next(), None);
    /// # Ok(())
    /// # }
    /// ```
    pub const fn iter(&self) -> Iter<'_, B> {
        Iter::new(self)
    }

    /// Returns the number of values stored.
    #[inline(always)]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Checks if the sequence is empty.
    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the maximum value in the sequence.
    #[inline(always)]
    pub const fn max_value(&self) -> u64 {
        self.max_value
    }

    /// Returns the maximum value + 1 in the sequence, i.e., $`\sigma`$.
    ///
    /// Note that the returned value saturates at [`u64::MAX`] when the sequence contains
    /// [`u64::MAX`], since $`\sigma = 2^{64}`$ is not representable in [`u64`].
    #[deprecated(
        since = "0.9.0",
        note = "`alph_size()` cannot represent sigma = 2^64 and saturates at u64::MAX. Use `max_value()` instead."
    )]
    #[inline(always)]
    pub const fn alph_size(&self) -> u64 {
        self.max_value.saturating_add(1)
    }

    /// Returns $`\lceil \log_2{\sigma} \rceil`$, which is the number of layers in the matrix.
    #[inline(always)]
    pub fn alph_width(&self) -> usize {
        self.layers.len()
    }
}

/// Iterator for enumerating integers, created by [`WaveletMatrix::iter()`].
pub struct Iter<'a, B> {
    wm: &'a WaveletMatrix<B>,
    pos: usize,
}

impl<'a, B> Iter<'a, B> {
    /// Creates a new iterator.
    pub const fn new(wm: &'a WaveletMatrix<B>) -> Self {
        Self { wm, pos: 0 }
    }
}

impl<B> Iterator for Iter<'_, B>
where
    B: Access + Rank + Select,
{
    type Item = u64;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        // TODO(kampersanda): Optimization with caching.
        if self.pos < self.wm.len() {
            let x = self.wm.access(self.pos).unwrap();
            self.pos += 1;
            Some(x)
        } else {
            None
        }
    }

    #[inline(always)]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.wm.len() - self.pos;
        (rem, Some(rem))
    }
}

impl<B> WaveletMatrix<B>
where
    B: Serializable,
{
    /// Deserializes the data structure and checks the consistency of its fields.
    fn deserialize_with<Src: Source>(src: &mut Src, checked: bool) -> Result<Self> {
        let layers: Vec<B> = src.read(checked)?;
        let max_value: u64 = src.read(checked)?;
        let zeros: Vec<usize> = src.read(checked)?;
        let len: usize = src.read(checked)?;
        if zeros.len() != layers.len() {
            return Err(SucdsError::invalid_state(format!(
                "zeros.len()={} must be equal to layers.len()={}.",
                zeros.len(),
                layers.len()
            )));
        }
        Ok(Self {
            layers,
            zeros,
            len,
            max_value,
        })
    }
}

impl<B> Serializable for WaveletMatrix<B>
where
    B: Serializable,
{
    fn serialize_into<W: Write>(&self, mut writer: W) -> Result<usize> {
        let mut mem = self.layers.serialize_into(&mut writer)?;
        mem += self.max_value.serialize_into(&mut writer)?;
        mem += self.zeros.serialize_into(&mut writer)?;
        mem += self.len.serialize_into(&mut writer)?;
        Ok(mem)
    }

    /// Deserializes the data structure and checks its consistency.
    ///
    /// # Complexity
    ///
    /// That of deserializing the layers `B`, plus time linear in the number of layers.
    fn deserialize_from<R: Read>(mut reader: R) -> Result<Self> {
        Self::deserialize_with(&mut reader, true)
    }

    /// Deserializes the data structure without costly consistency checks.
    ///
    /// # Complexity
    ///
    /// That of deserializing the layers `B` without the checks, plus time linear in the number of layers.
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
        self.layers.size_in_bytes()
            + u64::size_of().unwrap()
            + self.zeros.size_in_bytes()
            + self.len.size_in_bytes()
    }
}

#[cfg(test)]
mod test {
    use super::*;

    use crate::bit_vectors::Rank9Sel;

    #[test]
    fn test_empty_seq() {
        let e = WaveletMatrix::new(CompactVector::new(1).unwrap(), Rank9Sel::new);
        assert!(matches!(e, Err(SucdsError::InvalidArgument(_))));
    }

    #[test]
    fn test_max_value() {
        let mut seq = CompactVector::new(64).unwrap();
        seq.extend([0, u64::MAX, 42, u64::MAX]).unwrap();
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();

        assert_eq!(wm.len(), 4);
        assert_eq!(wm.alph_width(), 64);
        assert_eq!(wm.max_value(), u64::MAX);
        #[allow(deprecated)]
        {
            // Saturated because sigma = 2^64 is not representable in u64.
            assert_eq!(wm.alph_size(), u64::MAX);
        }

        assert_eq!(wm.access(0), Some(0));
        assert_eq!(wm.access(1), Some(u64::MAX));
        assert_eq!(wm.access(2), Some(42));
        assert_eq!(wm.access(3), Some(u64::MAX));

        assert_eq!(wm.rank(4, u64::MAX), Some(2));
        assert_eq!(wm.rank(2, u64::MAX), Some(1));
        assert_eq!(wm.select(1, u64::MAX), Some(3));
        assert_eq!(wm.select(0, 42), Some(2));

        assert_eq!(wm.quantile(0..4, 0), Some(0));
        assert_eq!(wm.quantile(0..4, 1), Some(42));
        assert_eq!(wm.quantile(0..4, 3), Some(u64::MAX));

        assert_eq!(wm.intersect(&[0..2, 2..4], 1), Some(vec![u64::MAX]));
    }

    #[test]
    fn test_pow2_alph_size() {
        // The maximum value 255 fits in 8 bits, i.e., sigma = 256 needs 8 layers.
        let mut seq = CompactVector::new(8).unwrap();
        seq.extend([255, 0, 128]).unwrap();
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();

        assert_eq!(wm.max_value(), 255);
        assert_eq!(wm.alph_width(), 8);

        assert_eq!(wm.access(0), Some(255));
        assert_eq!(wm.access(1), Some(0));
        assert_eq!(wm.access(2), Some(128));
        assert_eq!(wm.rank(3, 128), Some(1));
        assert_eq!(wm.select(0, 255), Some(0));
    }

    #[test]
    fn test_navarro_book() {
        // This test example is from G. Navarro's "Compact Data Structures" P130
        let text = "tobeornottobethatisthequestion";
        let len = text.chars().count();

        let mut seq = CompactVector::new(8).unwrap();
        seq.extend(text.chars().map(|c| c as u64)).unwrap();
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();

        assert_eq!(wm.len(), len);
        assert_eq!(wm.max_value(), 'u' as u64);
        assert_eq!(wm.alph_width(), 7);

        assert_eq!(wm.access(20), Some('h' as u64));
        assert_eq!(wm.rank(22, 'o' as u64), Some(4));
        assert_eq!(wm.select(2, 't' as u64), Some(9));

        assert_eq!(wm.quantile(0..len, 0), Some('a' as u64)); // min
        assert_eq!(wm.quantile(0..len, len / 2), Some('o' as u64)); // median
        assert_eq!(wm.quantile(0..len, len - 1), Some('u' as u64)); // max
        assert_eq!(wm.quantile(0..3, 0), Some('b' as u64)); // zero-th in "tob" should be "b"

        let ranges = vec![0..3, 3..6];
        assert_eq!(wm.intersect(&ranges, 1), Some(vec!['o' as u64]));
    }

    #[test]
    fn test_serialize() {
        let text = "tobeornottobethatisthequestion";
        let mut seq = CompactVector::new(8).unwrap();
        seq.extend(text.chars().map(|c| c as u64)).unwrap();
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();

        let mut bytes = vec![];
        let size = wm.serialize_into(&mut bytes).unwrap();
        let other = WaveletMatrix::deserialize_from(&bytes[..]).unwrap();
        assert_eq!(wm, other);
        let other = WaveletMatrix::<Rank9Sel>::deserialize_from_unchecked(&bytes[..]).unwrap();
        assert_eq!(wm, other);
        assert_eq!(size, bytes.len());
        assert_eq!(size, wm.size_in_bytes());
    }

    #[test]
    fn test_deserialize_inconsistent_zeros() {
        let seq = CompactVector::from_slice(&[1u64, 2, 3, 4]);
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();

        let mut bytes = vec![];
        wm.layers.serialize_into(&mut bytes).unwrap();
        wm.max_value.serialize_into(&mut bytes).unwrap();
        wm.zeros[1..].to_vec().serialize_into(&mut bytes).unwrap();
        wm.len.serialize_into(&mut bytes).unwrap();
        let e = WaveletMatrix::<Rank9Sel>::deserialize_from(&bytes[..]);
        assert!(matches!(e, Err(SucdsError::InvalidState(_))));
    }

    #[test]
    fn test_iter_size_hint() {
        let seq = CompactVector::from_slice(&[1u64, 2, 3, 4]);
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();
        let mut it = wm.iter();
        assert_eq!(it.size_hint(), (4, Some(4)));
        it.next();
        it.next();
        assert_eq!(it.size_hint(), (2, Some(2)));
        it.next();
        it.next();
        assert_eq!(it.size_hint(), (0, Some(0)));
        assert_eq!(it.next(), None);
        assert_eq!(it.size_hint(), (0, Some(0)));
    }

    #[test]
    fn test_val_gt_max_value() {
        let seq = CompactVector::from_slice(&[0u64, 1, 2]);
        let wm = WaveletMatrix::new(seq, Rank9Sel::new).unwrap();
        assert_eq!(wm.rank_range(0..3, 4), Some(0));
        assert_eq!(wm.rank(3, 4), Some(0));
        assert_eq!(wm.rank_range(0..4, 4), None);
        assert_eq!(wm.select(0, 4), None);
        assert_eq!(wm.select(0, 5), None);
    }

    #[test]
    fn test_default_empty() {
        let wm = WaveletMatrix::<Rank9Sel>::default();
        assert_eq!(wm.rank(0, 0), Some(0));
        assert_eq!(wm.rank(1, 0), None);
        assert_eq!(wm.select(0, 0), None);
        assert_eq!(wm.select(1, 0), None);
        assert_eq!(wm.intersect(&[], 0), Some(vec![]));
        assert_eq!(
            wm.intersect(core::slice::from_ref(&(0..0)), 0),
            Some(vec![])
        );
        assert_eq!(wm.intersect(core::slice::from_ref(&(0..1)), 0), None);
    }
}
