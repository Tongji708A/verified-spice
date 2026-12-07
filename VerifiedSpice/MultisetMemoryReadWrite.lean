import Mathlib.Tactic.Ring

/-!
Spice (Setty, Angel, Gupta, Lee, USENIX OSDI 2018) offline memory checking.

An additive multiset (bag) checksum over a commutative ring tracks four sums:
the initial memory bag, the write-set bag, the read-set bag, and the final memory bag.
Each access consumes a tuple hash `oldH` and emits a tuple hash `newH`.
The checker stores only the four running sums, so the offline check is constant size.
-/

namespace VerifiedSpice.MultisetMemoryReadWrite

variable {R : Type} [CommRing R]

/-- Bag-checksum invariant: initial memory plus writes equals reads plus final memory. -/
def memBagInvariant (initSum wsSum rsSum finalSum : R) : Prop :=
  initSum + wsSum = rsSum + finalSum

/-- One memory access: append `newH` to the write bag, `oldH` to the read bag,
and replace `oldH` by `newH` in the final memory bag. -/
def applyAccess (wsSum rsSum finalSum oldH newH : R) : R × R × R :=
  (wsSum + newH, rsSum + oldH, finalSum - oldH + newH)

/-- Fold a batch of `(oldH, newH)` accesses, starting from the current three bags. -/
def foldAccess (wsSum rsSum finalSum : R) : List (R × R) → R × R × R
  | [] => (wsSum, rsSum, finalSum)
  | (oldH, newH) :: rest =>
      let step := applyAccess wsSum rsSum finalSum oldH newH
      foldAccess step.1 step.2.1 step.2.2 rest

theorem init_state_satisfies_invariant (initSum : R) :
    memBagInvariant initSum 0 0 initSum := by
  unfold memBagInvariant
  ring

theorem access_step_preserves_invariant
    (initSum wsSum rsSum finalSum oldH newH : R)
    (hInv : memBagInvariant initSum wsSum rsSum finalSum) :
    memBagInvariant initSum (wsSum + newH) (rsSum + oldH) (finalSum - oldH + newH) := by
  unfold memBagInvariant at *
  calc
    initSum + (wsSum + newH) = initSum + wsSum + newH := by ring
    _ = rsSum + finalSum + newH := by rw [hInv]
    _ = rsSum + oldH + (finalSum - oldH + newH) := by ring

/-- A pure read re-emits the consumed tuple hash (`newH = oldH`), so the final bag sum is unchanged. -/
theorem read_only_step_preserves_invariant
    (initSum wsSum rsSum finalSum oldH : R)
    (hInv : memBagInvariant initSum wsSum rsSum finalSum) :
    finalSum - oldH + oldH = finalSum ∧
      memBagInvariant initSum (wsSum + oldH) (rsSum + oldH) finalSum := by
  have hEq : finalSum - oldH + oldH = finalSum := by ring
  refine ⟨hEq, ?_⟩
  rw [← hEq]
  exact access_step_preserves_invariant initSum wsSum rsSum finalSum oldH oldH hInv

theorem batched_n_steps_preserve_invariant
    (initSum wsSum rsSum finalSum : R)
    (ops : List (R × R))
    (hInv : memBagInvariant initSum wsSum rsSum finalSum) :
    memBagInvariant initSum
      (foldAccess wsSum rsSum finalSum ops).1
      (foldAccess wsSum rsSum finalSum ops).2.1
      (foldAccess wsSum rsSum finalSum ops).2.2 := by
  induction ops generalizing wsSum rsSum finalSum with
  | nil =>
      simpa [foldAccess] using hInv
  | cons op rest ih =>
      cases op with
      | mk oldH newH =>
          simpa [foldAccess, applyAccess] using
            ih (wsSum + newH) (rsSum + oldH) (finalSum - oldH + newH)
              (access_step_preserves_invariant initSum wsSum rsSum finalSum oldH newH hInv)

/-- Spice's checker touches two hashes per access plus one pass over the memory cells.
A Merkle path of depth at least 3 costs more once there are at least two accesses
and fewer cells than accesses. -/
theorem spice_o1_beats_merkle_log_cost
    (nAccesses treeDepth memCells : ℕ)
    (hDepth : treeDepth ≥ 3)
    (hAcc : nAccesses ≥ 2)
    (hCells : memCells < nAccesses) :
    2 * nAccesses + memCells < treeDepth * nAccesses := by
  have hOne : 1 ≤ nAccesses := by omega
  have hPred : memCells ≤ nAccesses - 1 := Nat.le_sub_one_of_lt hCells
  have hBound : 2 * nAccesses + memCells ≤ 2 * nAccesses + (nAccesses - 1) :=
    Nat.add_le_add_left hPred (2 * nAccesses)
  have hEq : 2 * nAccesses + (nAccesses - 1) = 3 * nAccesses - 1 := by
    omega
  have hStrict : 3 * nAccesses - 1 < 3 * nAccesses :=
    Nat.sub_lt (by omega : 0 < 3 * nAccesses) (by decide : 0 < 1)
  have hMul : 3 * nAccesses ≤ treeDepth * nAccesses :=
    Nat.mul_le_mul_right nAccesses hDepth
  calc
    2 * nAccesses + memCells ≤ 2 * nAccesses + (nAccesses - 1) := hBound
    _ = 3 * nAccesses - 1 := hEq
    _ < 3 * nAccesses := hStrict
    _ ≤ treeDepth * nAccesses := hMul

end VerifiedSpice.MultisetMemoryReadWrite
