import Mathlib.Tactic.Ring

/-!
Spice offline memory checking: counterexamples to a missing timestamp increment
and to a grand-product challenge collision, plus the one-cell clock invariant
that a `+1` write restores.
-/

namespace VerifiedSpice.SpiceSoundnessExtractor

/-- Tuple hash that projects onto the logical timestamp. -/
def h (addr v ts : ℤ) : ℤ :=
  ts + (addr - addr) + (v - v)

/-- One-cell memory trace. Step `k` stores some value together with timestamp `k`,
because every valid step reads `(val, ts)` and writes `(vNew, ts + 1)`. -/
inductive CellTrace : ℕ → ℤ → ℕ → Prop
  | init (v0 : ℤ) : CellTrace 0 v0 0
  | step {k : ℕ} {val vNew : ℤ} {ts : ℕ}
      (_read : CellTrace k val ts) : CellTrace (k + 1) vNew (ts + 1)

/-- Replaying a phantom tuple `staleH = 999` with `newH = staleH` (no `+1` on the timestamp)
preserves the additive bag equation for every balanced prefix. The phantom value need not
occur in `finalSum`; the two copies cancel, so the attack can be repeated. -/
theorem zero_ts_increment_stale_replay_forgery
    (initSum wsSum rsSum finalSum staleH newH : ℤ)
    (hStale : staleH = 999)
    (hNoInc : newH = staleH)
    (hBal : initSum + wsSum = rsSum + finalSum) :
    initSum + (wsSum + newH) = (rsSum + staleH) + finalSum := by
  rw [hNoInc, hStale]
  omega

/-- A timestamp projection `h(addr, v, ts) = ts` with `newTs = oldTs + 1` contributes a net `+1`
that the read of `oldTs` does not cancel. `finalSum` must absorb that clock advance. -/
theorem plus_one_increment_blocks_self_cancellation
    (addr v wsSum rsSum oldTs newTs : ℤ)
    (hProj : h addr v oldTs = oldTs ∧ h addr v newTs = newTs)
    (hInc : newTs = oldTs + 1) :
    (wsSum + h addr v newTs) - (rsSum + h addr v oldTs) = (wsSum - rsSum) + 1 ∧
      (wsSum + h addr v newTs) - (rsSum + h addr v oldTs) ≠ wsSum - rsSum := by
  rcases hProj with ⟨hOld, hNew⟩
  rw [hOld, hNew, hInc]
  constructor
  · omega
  · intro hEq
    omega

/-- If the grand-product challenge collides with the initial hash (`γ - hInit = 0`),
the factor vanishes on the real write product and on every forged final product. -/
theorem gamma_collision_forges_grand_product
    (γ hInit wsP fakeFinalP : ℤ)
    (hColl : γ = hInit) :
    (γ - hInit) * wsP = 0 ∧ 0 = (γ - hInit) * fakeFinalP := by
  rw [hColl]
  constructor
  · ring
  · ring

/-- After `k` valid steps from `(v0, 0)`, the cell timestamp equals the step index. -/
theorem inductive_single_cell_memory_soundness
    (k : ℕ) (val : ℤ) (ts : ℕ)
    (hTrace : CellTrace k val ts) :
    ts = k := by
  induction hTrace with
  | init _ => rfl
  | step _ ih => omega

end VerifiedSpice.SpiceSoundnessExtractor
