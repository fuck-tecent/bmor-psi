import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TeichmullerLift

/-!
Teichmüller coefficients of the positive-coordinate presentation.
The dummy variable in the rank-six case has coefficient one, so the same
identity for λAB works for both ranks.
-/

noncomputable section
namespace Dwork.FKM
variable {p : ℕ} [Fact p.Prime]

def teichA (a : ZMod p) : ℂ_[p] :=
  teichLift p (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a)

def teichB (large : Bool) (b : ZMod p) : ℂ_[p] :=
  teichA (if large then b else 1)

def teichL (large : Bool) (a b c : ZMod p) : ℂ_[p] :=
  teichA (c / (a * (if large then b else 1)))

theorem teichA_norm {a : ZMod p} (ha : a ≠ 0) : ‖teichA a‖ = 1 :=
  norm_teichLift_eq_one (fun h => ha
    ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (h.trans (map_zero _).symm)))

theorem teichA_pow (a : ZMod p) : teichA a ^ p = teichA a := by
  unfold teichA
  rw [← teichLift_pow, ← map_pow, ZMod.pow_card]

theorem teichA_diff {a : ZMod p} (ha : a ≠ 1) : ‖1 - teichA a‖ = 1 := by
  let u := algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) a
  change ‖1 - teichLift p u‖ = 1
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le norm_one.le (by rw [norm_neg]; exact norm_teichLift_le_one _))
  · apply not_lt.mp
    intro h
    have e := (padicRed_eq_iff p 1 ⟨teichLift p u, norm_teichLift_le_one u⟩).mpr h
    rw [map_one, padicRed_teichLift, ← map_one (padicResidueLift p)] at e
    have hu : 1 = u := padicResidueLift_injective p e
    exact ha ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
      (hu.symm.trans (map_one _).symm))

theorem teich_props {large : Bool} {a b c : ZMod p}
    (ha : a ≠ 0) (hc : c ≠ 0) (hab : c ≠ a*b) (hb : large = true ↔ b ≠ 0) :
    let A := teichA a
    let B := teichB large b
    let l := teichL large a b c
    ‖A‖ = 1 ∧ ‖B‖ = 1 ∧ ‖l‖ = 1 ∧ A^p = A ∧ B^p = B ∧ l^p = l ∧
      (large = true → ‖1 - l‖ = 1) ∧ (large = false → B = 1) := by
  have hb' : (if large then b else 1) ≠ 0 := by
    split
    · exact hb.mp ‹_›
    · exact one_ne_zero
  refine ⟨teichA_norm ha, teichA_norm hb', teichA_norm (div_ne_zero hc (mul_ne_zero ha hb')),
    teichA_pow _, teichA_pow _, teichA_pow _, ?_, ?_⟩
  · intro hl
    apply teichA_diff
    intro he
    have hd := (div_eq_iff (mul_ne_zero ha hb')).mp he
    exact hab (by simpa only [hl, ite_true, one_mul] using hd)
  · intro hl
    simp [teichB, teichA, hl]

end Dwork.FKM
