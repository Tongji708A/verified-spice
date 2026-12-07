import Mathlib.Tactic.Ring

/-!
Spice (Setty, Angel, Gupta, Lee, USENIX OSDI 2018) randomized grand-product
multiset hash. A bag of handles `hᵢ` is committed as `∏ (γ - hᵢ)`. Membership
updates preserve the invariant `initP * wsP = rsP * finalP`, and the product is
independent of the order in which a concurrent batch is folded.
-/

namespace VerifiedSpice.GrandProductMultisetHash

variable {R : Type*} [CommRing R]

/-- Two-factor grand product `(γ - a) * (γ - b)`. -/
def prod2 (γ a b : R) : R :=
  (γ - a) * (γ - b)

/-- Memory-read/write product invariant relating the initial product, the
write-set product, the read-set product, and the final product. -/
def memProdInv (initP wsP rsP finalP : R) : Prop :=
  initP * wsP = rsP * finalP

theorem memProdInv_init (initP : R) : memProdInv initP 1 1 initP := by
  unfold memProdInv
  ring

theorem memProdInv_swap_step (initP wsP rsP restP γ oldH newH : R)
    (h : memProdInv initP wsP rsP (restP * (γ - oldH))) :
    memProdInv initP (wsP * (γ - newH)) (rsP * (γ - oldH)) (restP * (γ - newH)) := by
  unfold memProdInv at h ⊢
  calc
    initP * (wsP * (γ - newH)) = (initP * wsP) * (γ - newH) := by ring
    _ = (rsP * (restP * (γ - oldH))) * (γ - newH) := by rw [h]
    _ = rsP * (γ - oldH) * (restP * (γ - newH)) := by ring

theorem prod2_perm_invariant (γ a b : R) : prod2 γ a b = prod2 γ b a := by
  unfold prod2
  ring

theorem prod3_perm_cycle (γ a b c : R) :
    (γ - a) * (γ - b) * (γ - c) = (γ - c) * (γ - a) * (γ - b) := by
  ring

theorem two_gamma_linear_bag_extract (γ a b : R) (h : γ - a = γ - b) : a = b := by
  apply eq_of_sub_eq_zero
  have hdiff : a - b = (γ - b) - (γ - a) := by ring
  rw [hdiff, h]
  ring

end VerifiedSpice.GrandProductMultisetHash
