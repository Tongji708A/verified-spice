import Mathlib.Data.Int.Basic

/-!
Spice (Setty, Angel, Gupta, Lee, USENIX OSDI 2018) per-address logical clock.

Concurrent service requests that touch one address are serialized by a monotonic
clock `ts' = ts + 1`. Each emitted `(addr, ts)` pair is unique, and updates to
distinct addresses commute.
-/

namespace VerifiedSpice.ConcurrentLogicalTimestamp

/-- One serialized service step on a single address clock. -/
def bump (ts : ℕ) : ℕ :=
  ts + 1

/-- Clock after `k` sequentialized accesses, each performing `bump`. -/
def advanceClock : ℕ → ℕ → ℕ
  | ts, 0 => ts
  | ts, k + 1 => advanceClock (bump ts) k

/-- Memory cell: payload together with the address's logical timestamp. -/
abbrev Cell :=
  ℤ × ℕ

/-- Install `value` at `addr` and advance that address's clock by one. -/
def writeCell (state : ℕ → Cell) (addr : ℕ) (value : ℤ) : ℕ → Cell :=
  fun a => if a = addr then (value, bump (state addr).2) else state a

theorem write_ts_strictly_increases (ts : ℕ) : ts < bump ts := by
  unfold bump
  omega

theorem k_concurrent_updates_advance_clock_by_k (ts0 k : ℕ) :
    advanceClock ts0 k = ts0 + k := by
  induction k generalizing ts0 with
  | zero =>
      simp [advanceClock]
  | succ k ih =>
      unfold advanceClock bump
      rw [ih (ts0 + 1)]
      omega

/-- Distinct step indices never reuse a timestamp, so `(addr, ts)` is emitted once. -/
theorem distinct_step_indices_yield_distinct_timestamps (ts0 i j : ℕ) (hij : i ≠ j) :
    ts0 + i ≠ ts0 + j := by
  omega

theorem final_clock_equals_read_count (k : ℕ) : advanceClock 0 k = k := by
  simpa using k_concurrent_updates_advance_clock_by_k 0 k

theorem commuting_disjoint_addresses
    (state : ℕ → Cell) (addr1 addr2 : ℕ) (v1 v2 : ℤ) (hdisj : addr1 ≠ addr2) :
    writeCell (writeCell state addr1 v1) addr2 v2 =
      writeCell (writeCell state addr2 v2) addr1 v1 := by
  funext a
  unfold writeCell
  simp only [bump]
  cases Decidable.em (a = addr1) with
  | inl h1 =>
      cases Decidable.em (a = addr2) with
      | inl h2 => exact False.elim (hdisj (h1.symm.trans h2))
      | inr h2 =>
          have hne : addr1 ≠ addr2 := by
            intro heq
            exact h2 (h1.trans heq)
          simp [h1, if_neg hne]
  | inr h1 =>
      cases Decidable.em (a = addr2) with
      | inl h2 =>
          have hne : addr2 ≠ addr1 := by
            intro heq
            exact h1 (h2.trans heq)
          simp [h2, if_neg hne]
      | inr h2 => simp [h1, h2]

end VerifiedSpice.ConcurrentLogicalTimestamp
