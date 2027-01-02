use std::time::Duration;

use rand::{Rng, SeedableRng};
use rand_chacha::ChaChaRng;

use criterion::{
    criterion_group, criterion_main, measurement::WallTime, BenchmarkGroup, Criterion, SamplingMode,
};

use sucds::parentheses::BpVector;

const SAMPLE_SIZE: usize = 30;
const WARM_UP_TIME: Duration = Duration::from_secs(5);
const MEASURE_TIME: Duration = Duration::from_secs(10);

const SEED_BITS: u64 = 334;
const SEED_QUERIES: u64 = 114514;
const NUM_QUERIES: usize = 1000;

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

/// Picks `num` random positions `i` with `bits[i] == bit`.
fn gen_random_positions(bits: &[bool], bit: bool, num: usize, seed: u64) -> Vec<usize> {
    let positions: Vec<usize> = (0..bits.len()).filter(|&i| bits[i] == bit).collect();
    let mut rng = ChaChaRng::seed_from_u64(seed);
    (0..num)
        .map(|_| positions[rng.gen_range(0..positions.len())])
        .collect()
}

/// Picks `num` random non-empty ranges of excess positions in `0..=len`.
fn gen_random_ranges(len: usize, num: usize, seed: u64) -> Vec<(usize, usize)> {
    let mut rng = ChaChaRng::seed_from_u64(seed);
    (0..num)
        .map(|_| {
            let a = rng.gen_range(0..=len);
            let b = rng.gen_range(a..=len);
            (a, b + 1)
        })
        .collect()
}

fn perform_bp_ops(group: &mut BenchmarkGroup<WallTime>, bits: &[bool]) {
    let bp = BpVector::from_bits(bits.iter().cloned()).unwrap();
    let opens = gen_random_positions(bits, true, NUM_QUERIES, SEED_QUERIES);
    let closes = gen_random_positions(bits, false, NUM_QUERIES, SEED_QUERIES);
    let ranges = gen_random_ranges(bits.len(), NUM_QUERIES, SEED_QUERIES);

    group.bench_function("sucds/BpVector/find_close", |b| {
        b.iter(|| {
            let mut sum = 0;
            for &q in &opens {
                sum += bp.find_close(q).unwrap();
            }
            if sum == 0 {
                panic!("Should not come.");
            }
        });
    });

    group.bench_function("sucds/BpVector/find_open", |b| {
        b.iter(|| {
            let mut sum = 0;
            for &q in &closes {
                sum += bp.find_open(q).unwrap();
            }
            if sum == 0 {
                panic!("Should not come.");
            }
        });
    });

    group.bench_function("sucds/BpVector/enclose", |b| {
        b.iter(|| {
            let mut sum = 0;
            for &q in &opens {
                // A top-level pair has no enclosing pair.
                sum += bp.enclose(q).map_or(1, |p| p + 1);
            }
            if sum == 0 {
                panic!("Should not come.");
            }
        });
    });

    group.bench_function("sucds/BpVector/excess", |b| {
        b.iter(|| {
            let mut sum = 0;
            for &q in &opens {
                sum += bp.excess(q).unwrap() + 1;
            }
            if sum == 0 {
                panic!("Should not come.");
            }
        });
    });

    group.bench_function("sucds/BpVector/excess_rmq", |b| {
        b.iter(|| {
            let mut sum = 0;
            for &(a, e) in &ranges {
                sum += bp.excess_rmq(a..e).unwrap().0 + 1;
            }
            if sum == 0 {
                panic!("Should not come.");
            }
        });
    });
}

macro_rules! criterion_common {
    ($name:ident, $open:expr, $size:expr) => {
        fn $name(c: &mut Criterion) {
            let mut group = c.benchmark_group(format!("timing_bp_ops/p{}/n{}", $open, $size));
            group.sample_size(SAMPLE_SIZE);
            group.warm_up_time(WARM_UP_TIME);
            group.measurement_time(MEASURE_TIME);
            group.sampling_mode(SamplingMode::Flat);

            let bits = gen_random_balanced($size, $open as f64 / 100.0, SEED_BITS);

            perform_bp_ops(&mut group, &bits);
        }
    };
}

criterion_common!(criterion_bp_p50_n1000, 50, 1000);
criterion_common!(criterion_bp_p60_n1000, 60, 1000);
criterion_common!(criterion_bp_p50_n1000000, 50, 1000000);
criterion_common!(criterion_bp_p60_n1000000, 60, 1000000);

criterion_group!(
    benches,
    criterion_bp_p50_n1000,
    criterion_bp_p60_n1000,
    criterion_bp_p50_n1000000,
    criterion_bp_p60_n1000000,
);

criterion_main!(benches);
