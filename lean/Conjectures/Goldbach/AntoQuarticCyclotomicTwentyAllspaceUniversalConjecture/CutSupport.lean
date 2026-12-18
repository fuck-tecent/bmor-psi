import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.TestGap

/- Conductor twenty. Detect a large entry by testing two coordinates.
   Based on @zhengjieji's seven-coordinate-system estimates, 108bb05fa.
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset CMGold Seven
open scoped Classical BigOperators ComplexConjugate
namespace Twenty
noncomputable section

lemma edgeHermitian {H : Type} [AddCommGroup H] [Fintype H] (π : O →+ H)
    (z : O) (U : Finset O) (ξ : AddChar H ℂ) (i j : Fin 4) :
    edgeSymbol π z (positions realPeriod) U ξ j i =
      conj (edgeSymbol π z (positions realPeriod) U ξ i j) := by
  simp only [edgeSymbol,← phaseVector_gram,phaseGram,expect_eq_sum_div_card,map_div₀,map_sum,
    map_mul,starRingEnd_self_apply, Complex.conj_natCast]
  simp [mul_comm]

lemma cost_pair (A : SixArray) (i j : Fin 4) (h : i ≠ j) (he : A j i = conj (A i j)) :
    ‖A i j‖ ≤ cost6 A := by
  let a := A i j
  let v : SixVector := fun k => if k = i then (‖a‖:ℂ) else if k = j then -a else 0
  have hp : power6 v = 2 * ‖a‖^2 := by
    have eq (k : Fin 4) : ‖v k‖ ^ 2 = (if k = i then ‖a‖^2 else 0) +
        (if k = j then ‖a‖^2 else 0) := by
      by_cases hk : k = i
      · subst k; simp [v,h]
      by_cases hj : k = j <;> simp [v,hk,hj,h.symm]
    simp only [power6,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,two_mul]
  have ht (k l : Fin 4) :
      (if k = l then 0 else (v k * conj (v l) * A k l).re) =
      (if k = i then if l = j then -‖a‖^3 else 0 else 0) +
      (if k = j then if l = i then -‖a‖^3 else 0 else 0) := by
    by_cases hk : k = i
    · subst k
      by_cases hl : l = j
      · subst l
        simp only [v,h,h.symm,ite_false,ite_true,map_neg,add_zero]
        change ((‖a‖:ℂ) * -conj a * a).re = _
        rw [mul_neg, neg_mul,mul_assoc,Complex.conj_mul',Complex.neg_re,
          ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
        ring
      by_cases hl' : l = i <;> simp [v,h,hl,hl',Ne.symm]
    by_cases hj : k = j
    · subst k
      by_cases hl : l = i
      · subst l
        simp only [v,h,h.symm,ite_false,ite_true,he,Complex.conj_ofReal,zero_add]
        change (-a * (‖a‖:ℂ) * conj a).re = _
        rw [neg_mul,neg_mul,mul_right_comm,Complex.mul_conj,Complex.neg_re,
          Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re]
        ring
      by_cases hl' : l = j <;> simp [v,h,h.symm,hl,hl']
    simp [v,hk,hj,h.symm]
  have ho := offForm_cost6 A v
  rw [hp,offForm] at ho
  simp only [ht,sum_add_distrib] at ho
  rw [sum_comm (f:=fun k l => if k = i then if l = j then -‖a‖^3 else 0 else 0),
    sum_comm (f:=fun k l => if k = j then if l = i then -‖a‖^3 else 0 else 0)] at ho
  simp only [sum_ite_eq',mem_univ,ite_true] at ho
  by_cases ha : a = 0
  · change ‖a‖ ≤ _
    rw [ha,norm_zero]
    exact cost6_nonneg _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr ha))
  change ‖a‖ * _ ≤ _
  linarith only [ho]

namespace Cut
open Twenty.Window Twenty.ConeSelection Twenty.WedgeGrid
variable (b : Cut) {m k n N D : ℕ} [NeZero k] [NeZero N] {γ C : ℝ}

lemma support [NeZero D] [Fintype (Γ n)]
    (W : WedgeGrid m k N γ C) (π : O →+ Γ n) (z : O) (T : ℕ)
    {θ : ℝ} (hθ : 0 < θ) (g : ℤ × ℤ) (P : Γ n → ℝ) (i : Fin D)
    (χ : AddChar (Γ n) ℂ)
    (h : fiberFourier (layerTest P (gateLevel D) (b.packet W π z T D θ g) i) χ ≠ 0) :
    let y := cost6 (edgeSymbol π z (positions realPeriod) (unitPool m T) χ)
    θ/120 < y ∧ (1-b.d < gateLevel D i → b.s/120 < y) := by
  let A := edgeSymbol π z (positions realPeriod) (unitPool m T) χ
  have hi : b.packet W π z T D θ g χ i ≠ 0 := by
    intro hz
    apply h
    rw [layerTest_fourier,hz]
    simp
  have aux (u : ℝ) (hu : 0 < u) (ht : rise (threshold u) (threshold u) (powerMean A) ≠ 0) :
      u/120 < cost6 A := by
    obtain ⟨a,b',hab,hh⟩ := powerMean_edge A hu ht
    exact lt_of_lt_of_le (by linarith only [hh,hu]) (cost_pair A a b' hab (edgeHermitian ..))
  refine ⟨aux θ hθ ?_,fun hi' => aux b.s b.pos ?_⟩
  · intro e
    apply hi
    unfold packet gates gateWeight
    change rise _ _ (powerMean A) * _ = 0
    rw [e,zero_mul]
  intro e
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  let y := W.localCost π z g χ
  have hg := gate_pack (D:=D) (x := b.capped (powerMean A) y)
      ((min_le_left _ _).trans (W.localCost_bounds π z g χ).2)
      (q := rise (threshold θ) (threshold θ) (powerMean A))
      (clip_bounds _).1 (clip_bounds _).2 (h := hinge D (b.capped (powerMean A) y))
      (fun _ => rise_ramp _ (inv_pos.mpr hd) _)
  have hh := (hg.2.2.1 i hi).trans (min_le_right _ _)
  rw [limit,e,mul_zero,add_zero] at hh
  exact hi'.not_ge hh

end Cut
end
end Twenty
