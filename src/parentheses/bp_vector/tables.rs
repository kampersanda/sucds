//! Lookup tables of excess values for every byte of a parenthesis sequence.
//!
//! In a byte, the bit `1` is an opening parenthesis, `0` is a closing one,
//! and bits are scanned forwards from the LSB or backwards from the MSB.

/// Precomputed excess properties of all the 256 bytes.
pub struct ExcessTables {
    /// `fwd_exc[b]`: The excess of byte `b` (the number of `1`s minus the number of `0`s).
    pub fwd_exc: [i8; 256],

    /// `fwd_pos[b][e]`: The 1-based index of the first bit (from the LSB) in byte `b`
    /// at which the forward excess becomes $`-e`$, or `0` if it does not.
    pub fwd_pos: [[u8; 9]; 256],

    /// `bwd_pos[b][e]`: The 1-based index of the first bit (from the MSB) in byte `b`
    /// at which the backward excess becomes $`e`$, or `0` if it does not.
    pub bwd_pos: [[u8; 9]; 256],

    /// `bwd_min[b]`: The **maximum** excess reached by the backward scan of byte `b`, or `0`.
    /// The name follows upstream (`m_bwd_min`).
    pub bwd_min: [u8; 256],

    /// `fwd_min[b]`: The negated minimum excess reached by the forward scan of byte `b`, or `0`.
    pub fwd_min: [u8; 256],

    /// `fwd_min_idx[b]`: The 1-based index of the bit at which the minimum of `fwd_min[b]` is first reached,
    /// or `0` if the minimum is not negative.
    pub fwd_min_idx: [u8; 256],
}

impl ExcessTables {
    /// Builds the tables.
    pub const fn new() -> Self {
        let mut fwd_exc = [0i8; 256];
        let mut fwd_pos = [[0u8; 9]; 256];
        let mut bwd_pos = [[0u8; 9]; 256];
        let mut bwd_min = [0u8; 256];
        let mut fwd_min = [0u8; 256];
        let mut fwd_min_idx = [0u8; 256];

        let mut c_int = 0;
        while c_int < 256 {
            let c = c_int as u8;
            let c_idx = c as usize;

            // populate fwd_pos, fwd_min, and fwd_min_idx
            let mut excess: i8 = 0;
            fwd_min[c_idx] = 0;
            fwd_min_idx[c_idx] = 0;

            let mut i = 0;
            while i < 8 {
                if (c >> i) & 1 != 0 {
                    // opening
                    excess += 1;
                } else {
                    // closing
                    excess -= 1;
                    if excess < 0 {
                        let neg_excess_idx = (-excess) as usize;
                        if fwd_pos[c_idx][neg_excess_idx] == 0 {
                            // not already found
                            fwd_pos[c_idx][neg_excess_idx] = (i + 1) as u8;
                        }
                    }
                }

                let neg_excess = -excess;
                if neg_excess > fwd_min[c_idx] as i8 {
                    fwd_min[c_idx] = neg_excess as u8;
                    fwd_min_idx[c_idx] = (i + 1) as u8;
                }
                i += 1;
            }
            fwd_exc[c_idx] = excess;

            // populate bwd_pos and bwd_min
            excess = 0;
            bwd_min[c_idx] = 0;

            let mut i = 0;
            while i < 8 {
                if (c << i) & 128 != 0 {
                    // opening
                    excess += 1;
                    if excess > 0 {
                        let excess_idx = excess as usize;
                        if bwd_pos[c_idx][excess_idx] == 0 {
                            // not already found
                            bwd_pos[c_idx][excess_idx] = (i + 1) as u8;
                        }
                    }
                } else {
                    // closing
                    excess -= 1;
                }

                if excess > bwd_min[c_idx] as i8 {
                    bwd_min[c_idx] = excess as u8;
                }
                i += 1;
            }
            c_int += 1;
        }

        Self {
            fwd_exc,
            fwd_pos,
            bwd_pos,
            bwd_min,
            fwd_min,
            fwd_min_idx,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_tables_naive() {
        let t = ExcessTables::new();
        for c in 0..256usize {
            let mut exc = 0i32;
            let mut min = 0i32;
            let mut min_idx = 0;
            for i in 0..8 {
                exc += if (c >> i) & 1 == 1 { 1 } else { -1 };
                if exc < 0 && t.fwd_pos[c][(-exc) as usize] == 0 {
                    panic!("fwd_pos[{}][{}] is missing", c, -exc);
                }
                if exc < min {
                    min = exc;
                    min_idx = i + 1;
                }
            }
            assert_eq!(i32::from(t.fwd_exc[c]), exc);
            assert_eq!(i32::from(t.fwd_min[c]), -min);
            assert_eq!(t.fwd_min_idx[c], min_idx);

            let mut exc = 0i32;
            let mut max = 0i32;
            for i in 0..8 {
                exc += if (c << i) & 128 != 0 { 1 } else { -1 };
                max = max.max(exc);
            }
            assert_eq!(i32::from(t.bwd_min[c]), max);
        }
    }
}
