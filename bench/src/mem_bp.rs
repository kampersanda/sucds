use rand::{Rng, SeedableRng};
use rand_chacha::ChaChaRng;

use sucds::Serializable;

const SEED_BITS: u64 = 113;
const NUM_BITS: usize = 1 << 20;

fn main() {
    show_memories(0.5);
    show_memories(0.6);
}

/// Generates a random balanced sequence of `len` bits (`len` must be even).
///
/// When both parentheses are allowed, it opens one with probability `p`,
/// so a higher `p` builds a deeper tree.
fn gen_random_balanced(len: usize, p: f64, seed: u64) -> Vec<bool> {
    let mut rng = ChaChaRng::seed_from_u64(seed);
    let pairs = len / 2;
    let mut bits = Vec::with_capacity(len);
    let (mut opened, mut excess) = (0, 0);
    while bits.len() < len {
        let open = if excess == 0 {
            true
        } else if opened == pairs {
            false
        } else {
            rng.gen_bool(p)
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

fn show_memories(p: f64) {
    let bits = gen_random_balanced(NUM_BITS, p, SEED_BITS);
    println!("[p = {p}]");

    let bytes = {
        let idx = sucds::bit_vectors::Rank9Sel::from_bits(bits.iter().cloned());
        idx.size_in_bytes()
    };
    print_memory("Rank9Sel", bytes);

    let bytes = {
        let idx = sucds::parentheses::BpVector::from_bits(bits.iter().cloned()).unwrap();
        idx.size_in_bytes()
    };
    print_memory("BpVector", bytes);

    let bytes = {
        let idx = sucds::parentheses::BpVector::from_bits(bits.iter().cloned())
            .unwrap()
            .select1_hints()
            .select0_hints();
        idx.size_in_bytes()
    };
    print_memory("BpVector (with select hints)", bytes);
}

fn print_memory(name: &str, bytes: usize) {
    println!(
        "{}: {:.3} bits per bit",
        name,
        (bytes * 8) as f64 / NUM_BITS as f64
    );
}
