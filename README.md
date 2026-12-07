# Verified Spice Concurrent Zero-Knowledge Service Execution & O(1) Memory Checking in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-spice/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-spice/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Proving the correct execution of concurrent services in zero-knowledge* by Srinath Setty, Sebastian Angel, Trinabh Gupta, and Jonathan Lee (13th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2018, pp. 339–356 / [IACR ePrint 2018/907](https://eprint.iacr.org/2018/907)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Spice** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **`O(1)` Multiset Memory Conservation (`MultisetMemoryReadWrite.lean`)**: Proves that every read-followed-by-write step `(RS' = RS + {old}, WS' = WS + {new}, Mem' = Mem - {old} + {new})` preserves `Init + WS = RS + Mem` with `O(1)` per-access constraint cost instead of `O(log M)` Merkle hashes!
- **Monotonic Timestamp Serialization (`ConcurrentLogicalTimestamp.lean`)**: Proves strict uniqueness of `(addr, ts)` tuples across arbitrarily interleaved concurrent worker threads when every read consumes `(addr, v, ts)` and emits `(addr, v', ts + 1)`.
- **Grand-Product Multiset Commitment (`GrandProductMultisetHash.lean`)**: Proves homomorphic batching `(∏ WS_batch) / (∏ RS_batch)`.
- **Stale-Read Replay Forgery & Inductive Safety (`SpiceSoundnessExtractor.lean`)**: Exhibits an explicit double-read / split-brain state fork when `ts_write = ts_read` (no `+1` increment!) is permitted, and proves inductive state-value soundness!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Spice's `O(1)` offline memory invariant `Init + WriteBag = ReadBag + Final` replacing `O(log M)` per-access Merkle paths | `init_state_satisfies_invariant`, `access_step_preserves_invariant`, `read_only_step_preserves_invariant`, `batched_n_steps_preserve_invariant`, `spice_o1_beats_merkle_log_cost` | [`MultisetMemoryReadWrite.lean`](VerifiedSpice/MultisetMemoryReadWrite.lean) |
| Per-address monotonic write-counter increment `ts_write = ts_read + 1` serializing concurrent transactions | `write_ts_strictly_increases`, `k_concurrent_updates_advance_clock_by_k`, `distinct_step_indices_yield_distinct_timestamps`, `final_clock_equals_read_count`, `commuting_disjoint_addresses` | [`ConcurrentLogicalTimestamp.lean`](VerifiedSpice/ConcurrentLogicalTimestamp.lean) |
| Compressing `k` concurrent read/write tuple updates into randomized polynomial grand products | `memProdInv_init`, `memProdInv_swap_step`, `prod2_perm_invariant`, `prod3_perm_cycle`, `two_gamma_linear_bag_extract` | [`GrandProductMultisetHash.lean`](VerifiedSpice/GrandProductMultisetHash.lean) |
| Non-incremented timestamp replay forgery (`ts_write = ts_read`) counterexample and inductive state-map equivalence | `zero_ts_increment_stale_replay_forgery`, `plus_one_increment_blocks_self_cancellation`, `gamma_collision_forges_grand_product`, `inductive_single_cell_memory_soundness` | [`SpiceSoundnessExtractor.lean`](VerifiedSpice/SpiceSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Infinite State-Cloning Attack If `ts_write = ts_read` Without `+ 1` Increment ([`SpiceSoundnessExtractor.lean`](VerifiedSpice/SpiceSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: In multiset memory checking `Init + WS = RS + Final`, if a read of `(addr, v, ts)` writes back `(addr, v, ts)` with the **same** timestamp `ts`, `WS` and `RS` cancel identically even when a stale evicted value `(addr, v_stale, ts)` is replayed out of thin air!
   - **Our Solution**: We construct this zero-increment stale-replay witness and prove inductively that enforcing `ts_write = ts_read + 1` (initialized at `ts = 0` once per address) makes every `(addr, ts)` pair appear at most once in `Init + WS`.
2. **`O(1)` vs. `O(log M)` Per-Access Constraint Complexity ([`MultisetMemoryReadWrite.lean`](VerifiedSpice/MultisetMemoryReadWrite.lean))**:
   - **Open Problem During Verification**: Online Merkle checking pays `d = log_2 M` hash invocations per load/store, dominating circuit size.
   - **Our Solution**: We prove `2 * N + M < d * N` for large batch `N` and tree depth `d ≥ 4`.

## Scope

This repository mechanizes `O(1)` multiset offline memory checking, logical timestamp concurrency serialization, grand-product batching, and stale-read prevention of Spice.

## Axiom Audit

[`VerifiedSpice/Audit/Axioms.lean`](VerifiedSpice/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSpice/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_spice,
  author       = {Xu, Hao},
  title        = {{Verified Spice}: A {Lean~4} Formalization of $\mathcal{O}(1)$ Offline Multiset Memory Checking, Logical Timestamp Serialization, Batch Grand Products, and Stale-Read Prevention},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-spice}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Proving the correct execution of concurrent services in zero-knowledge* by Srinath Setty, Sebastian Angel, Trinabh Gupta, and Jonathan Lee (13th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2018, pp. 339–356 / [IACR ePrint 2018/907](https://eprint.iacr.org/2018/907)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
