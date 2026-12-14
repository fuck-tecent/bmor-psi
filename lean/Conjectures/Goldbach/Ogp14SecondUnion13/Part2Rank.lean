import Conjectures.Goldbach.Ogp14SecondUnion13.Part1Base

-- Adapted from Ogp14FirstUnion13.Part2Rank at 25b08373e, with fresh local certificates.

/- Adapted from the local First17 work by astra_gb_ogp14_first_union17_3767,
   files Local, Tests, Descent, Rank and Family. The six rows are quadratic
   character tests at simple cubic roots. Each test detects one coordinate. -/

noncomputable section
namespace SecondUnion.Descent
open Polynomial
def xs : Fin 6 → ℤ := ![-49,-47,-44,-16,13,21]

def cubic {R : Type} [CommRing R] (x : R) := 4*x^3 - 5548*x + 272185

variable {p : ℕ} [Fact p.Prime]

lemma reduces_zero (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

lemma liftRoot (r : ℕ) (hr : cubic (r : ZMod p) = 0)
    (hd : 12*(r : ZMod p)^2 - 5548 ≠ 0) :
    ∃ z : ℤ_[p], cubic z = 0 ∧ PadicInt.toZMod z = r := by
  let f : Polynomial ℤ := 4*X^3 - 5548*X + 272185
  have evalf (x : ℤ_[p]) : f.aeval x = cubic x := by simp [f, cubic, map_ofNat]
  have d : f.derivative.aeval (r : ℤ_[p]) = 12*(r : ℤ_[p])^2 - 5548 := by
    simp [map_ofNat, f, derivative_mul, derivative_pow]
    ring
  have h1 : ‖f.derivative.aeval (r : ℤ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    rw [← reduces_zero, d]
    simpa [map_ofNat] using hd
  have h2 : ‖f.aeval (r : ℤ_[p])‖ < ‖f.derivative.aeval (r : ℤ_[p])‖^2 := by
    rw [h1, one_pow, ← reduces_zero, evalf]
    simpa [map_ofNat, cubic] using hr
  obtain ⟨z,hz,hm,_⟩ := hensels_lemma h2
  rw [h1, ← reduces_zero, map_sub, map_natCast, sub_eq_zero] at hm
  exact ⟨z, (evalf _).symm.trans hz, hm⟩

lemma reduceSquare (z : ℤ_[p]) (hz : IsSquare (z : ℚ_[p])) :
    IsSquare (PadicInt.toZMod z) := by
  apply IsSquare.map
  obtain ⟨a, ha⟩ := hz
  have hnorm : ‖a‖ ≤ 1 := by
    have h : ‖(z : ℚ_[p])‖ ≤ 1 := z.2
    rw [ha, norm_mul] at h
    nlinarith
  exact ⟨⟨a,hnorm⟩, Subtype.ext ha⟩

def Row (j : Fin 6) (p r : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ cubic (r : ZMod p) = 0 ∧
    12*(r : ZMod p)^2 - 5548 ≠ 0 ∧
    ∀ i : Fin 6, ((xs i : ZMod p) - r)^(p/2) = if i = j then -1 else 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma rows (j : Fin 6) : ∃ p r, Row j p r := by
  fin_cases j
  · exact ⟨191,158,by unfold Row; decide⟩
  · exact ⟨229,81,by unfold Row; decide⟩
  · exact ⟨281,263,by unfold Row; decide⟩
  · exact ⟨19,4,by unfold Row; decide⟩
  · exact ⟨59,54,by unfold Row; decide⟩
  · exact ⟨31,30,by unfold Row; decide⟩

end SecondUnion.Descent

namespace SecondUnion.Descent
lemma noRoot (x : ℚ) : cubic x ≠ 0 := by
  intro e
  rw [← x.num_div_den] at e
  unfold cubic at e
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  field_simp at e
  have h : 4*x.num^3 - 5548*x.num*(x.den : ℤ)^2 + 272185*(x.den : ℤ)^3 = 0 := by
    exact_mod_cast (show 4*(x.num : ℚ)^3 - 5548*x.num*(x.den : ℚ)^2 + 272185*(x.den : ℚ)^3 = 0 by
      linear_combination e)
  have h3 := congrArg (Int.castRingHom (ZMod 3)) h
  have check3 : ∀ a b : ZMod 3, 4*a^3 - 5548*a*b^2 + 272185*b^3 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨ha,hb⟩ := check3 (x.num : ZMod 3) x.den (by simpa [map_ofNat] using h3)
  apply Nat.Prime.not_coprime_iff_dvd.mpr _ x.reduced
  exact ⟨3,by decide, Int.natCast_dvd_natCast.mp (by
    exact Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha)),
    (ZMod.natCast_eq_zero_iff _ _).mp hb⟩
end SecondUnion.Descent
end

noncomputable section
namespace SecondUnion.Descent
lemma testSet (S : Finset (Fin 6)) (j : Fin 6) (hj : j ∈ S)
    (p r : ℕ) [Fact p.Prime] (h : Row j p r) :
    ¬ IsSquare (∏ i ∈ S, ((xs i : ZMod p)-r)) := by
  obtain ⟨_,h2,_,_,hrow⟩ := h
  let x := ∏ i ∈ S, ((xs i : ZMod p)-r)
  have hm : x ^ (p/2) = -1 := by
    unfold x
    rw [← Finset.prod_pow]
    rw [Finset.prod_eq_single_of_mem j hj (fun i _ hij => by rw [hrow, ite_eq_right hij])]
    rw [hrow, ite_eq_left rfl]
  have hn : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (show p/2 ≠ 0 by omega)] at hm
    exact neg_ne_zero.mpr one_ne_zero hm.symm
  intro hsq
  have eq := (ZMod.euler_criterion p hn).mp hsq
  rw [hm] at eq
  have e2 : (2 : ZMod p) = 0 := by linear_combination -eq
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e2)
  exact (not_le.mpr h2) (Nat.le_of_dvd (by decide) hd)

lemma liftedTest (S : Finset (Fin 6)) (j : Fin 6) (hj : j ∈ S)
    (p r : ℕ) [Fact p.Prime] (h : Row j p r) :
    ∃ u : ℚ_[p], cubic u = 0 ∧ ¬ IsSquare (∏ i ∈ S, ((xs i : ℚ_[p])-u)) := by
  obtain ⟨z,hz,hr⟩ := liftRoot r h.2.2.1 h.2.2.2.1
  refine ⟨z, ?_, ?_⟩
  · have he := congrArg (algebraMap ℤ_[p] ℚ_[p]) hz
    simp only [cubic, map_mul, map_pow, map_sub, map_add, map_ofNat, map_zero] at he
    exact he
  intro hs
  have ha : IsSquare ((algebraMap ℤ_[p] ℚ_[p]) (∏ i ∈ S, ((xs i : ℤ_[p])-z))) := by
    simpa only [map_prod, map_sub, map_intCast, PadicInt.algebraMap_apply] using hs
  rw [PadicInt.algebraMap_apply] at ha
  apply testSet S j hj p r h
  simpa only [map_prod, map_sub, map_intCast, hr] using reduceSquare _ ha
end SecondUnion.Descent
end

noncomputable section
namespace SecondUnion.Descent
open WeierstrassCurve Affine Point Polynomial

lemma noTwo (P : E.Point) (h : P + P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    have e := isRoot_twoTorsionPolynomial_of_add_self hxy h
    rw [IsRoot.def, eval_toPoly_twoTorsionPolynomial, b₂, b₄, b₆] at e
    norm_num [E, W, WeierstrassCurve.map, WeierstrassCurve.toAffine] at e
    exfalso
    apply noRoot x
    unfold cubic
    linear_combination e

variable {K : Type} [Field K] [CharZero K] {u : K}
def delta (u : K) : E.Point → K
| .zero => 1
| .some x _ _ => (x : K) - u

lemma delta_ne (hu : cubic u = 0) (P : E.Point) : delta u P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y _ =>
    intro e
    have he : (x : K) = u := sub_eq_zero.mp e
    rw [← he] at hu
    apply noRoot x
    unfold cubic at *
    exact_mod_cast hu

lemma delta_add (hu : cubic u = 0) (P Q : E.Point) :
    IsSquare (delta u P * delta u Q * delta u (P+Q)) := by
  cases P with
  | zero =>
    rw [show (Point.zero : E.Point) = 0 from rfl, zero_add]
    exact ⟨delta u Q, by simp [show delta u 0 = 1 from rfl]⟩
  | some x y h =>
    cases Q with
    | zero =>
      rw [show (Point.zero : E.Point) = 0 from rfl, add_zero]
      exact ⟨delta u (.some x y h), by simp [show delta u 0 = 1 from rfl]⟩
    | some a b k =>
      by_cases hv : x = a ∧ y = E.negY a b
      · rw [add_of_Y_eq hv.1 hv.2]
        exact ⟨(a : K) - u, by simp [delta, hv.1]⟩
      rw [add_some hv]
      have eq := congrArg (aeval u) (addPolynomial_slope h.1 k.1 hv)
      rw [addPolynomial_eq, Cubic.toPoly] at eq
      let m := E.slope x a y b
      let z := E.addX x a m
      change IsSquare (((x : K)-u) * ((a : K)-u) * ((z : K)-u))
      refine ⟨(m : K) * (u - x) + y + 1/2, ?_⟩
      rw [show E.slope x a y b = m from rfl, show E.addX x a m = z from rfl] at eq
      norm_num [E, W, WeierstrassCurve.map, WeierstrassCurve.toAffine, map_ofNat] at eq
      unfold cubic at hu
      linear_combination -eq - hu/4

lemma delta_sum (hu : cubic u = 0) (P : Fin 6 → E.Point) (S : Finset (Fin 6)) :
    IsSquare ((∏ i ∈ S, delta u (P i)) * delta u (∑ i ∈ S, P i)) := by
  induction S using Finset.induction_on with
  | empty => simp [show delta u 0 = 1 from rfl]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := delta_add hu (P i) (∑ j ∈ S, P j)
    have hn := delta_ne hu (∑ j ∈ S, P j)
    have hs : IsSquare (delta u (∑ j ∈ S, P j) * delta u (∑ j ∈ S, P j)) := ⟨_,rfl⟩
    convert (ih.mul h).div hs using 1
    field_simp

lemma square_of_double (hu : cubic u = 0) (P : Fin 6 → E.Point) (S : Finset (Fin 6))
    (Q : E.Point) (he : ∑ i ∈ S, P i = Q+Q) :
    IsSquare (∏ i ∈ S, delta u (P i)) := by
  have h := delta_sum hu P S
  rw [he] at h
  have hq : IsSquare (delta u (Q+Q)) := by
    have hn := delta_ne hu Q
    have hs : IsSquare (delta u Q * delta u Q) := ⟨_,rfl⟩
    convert (delta_add hu Q Q).div hs using 1
    field_simp
  simpa [delta_ne hu] using h.div hq
end SecondUnion.Descent
end

noncomputable section
namespace SecondUnion.Descent
open WeierstrassCurve Affine Point Finset

lemma noSubset (P : Fin 6 → E.Point) (hP : coords P)
    (S : Finset (Fin 6)) (Q : E.Point) (he : ∑ i ∈ S, P i = Q+Q) : S = ∅ := by
  apply eq_empty_of_forall_notMem
  intro j hj
  obtain ⟨p,r,hr⟩ := rows j
  let : Fact p.Prime := ⟨hr.1⟩
  obtain ⟨u,hu,hs⟩ := liftedTest S j hj p r hr
  apply hs
  have hdelta (i : Fin 6) : delta u (P i) = (xs i : ℚ_[p]) - u := by
    obtain ⟨h,hx⟩ := hP i
    rw [hx,delta,show (xy i).1 = (xs i : ℚ) from by fin_cases i <;> norm_num [xy,xs]]
    norm_cast
  simpa only [hdelta] using square_of_double hu P S Q he

lemma halve (P : Fin 6 → E.Point) (hP : coords P) (a : Fin 6 → ℤ)
    (R : E.Point) (ha : (∑ i, a i • P i) = (2 : ℕ) • R) :
    (∀ i, a i = 2 * (a i / 2)) ∧ (∑ i, (a i / 2) • P i) = R := by
  let Q := ∑ i, (a i / 2) • P i
  let S := univ.filter (fun i => a i % 2 = 1)
  have he : (∑ i ∈ S, P i) = (R - Q) + (R - Q) := by
    rw [← add_sub_add_comm, eq_sub_iff_add_eq, ← two_zsmul Q, ← two_zsmul R]
    rw [two_nsmul, ← two_zsmul] at ha
    unfold Q S
    rw [sum_filter, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ ha
    apply sum_congr rfl
    intro i _
    rw [← mul_smul]
    split
    · calc
        _ = (1 + 2 * (a i / 2) : ℤ) • P i := by rw [add_zsmul, one_zsmul]
        _ = _ := congrArg (fun n : ℤ => n • P i) (by omega)
    · rw [zero_add]
      exact congrArg (fun n : ℤ => n • P i) (by omega)
  have hs := noSubset P hP S (R - Q) he
  rw [hs, sum_empty] at he
  refine ⟨fun i => ?_, (sub_eq_zero.mp (noTwo _ he.symm)).symm⟩
  have h : a i % 2 ≠ 1 := fun e => by
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _, e⟩
    simp [hs] at hi
  omega

end SecondUnion.Descent

namespace SecondUnion
open WeierstrassCurve Affine Descent

theorem realized : ∃ P, coords P := by
  have pts (i : Fin 6) : E.Nonsingular (xy i).1 (xy i).2 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    fin_cases i <;> norm_num [xy, E, W, WeierstrassCurve.map, WeierstrassCurve.toAffine]
  exact ⟨fun i => Affine.Point.some _ _ (pts i), fun i => ⟨pts i, rfl⟩⟩

theorem saturated_two (P : Fin 6 → E.Point) (hP : coords P) (a : Fin 6 → ℤ)
    (Q : E.Point) (ha : (∑ i, a i • P i) = (2 : ℕ) • Q) (i : Fin 6) : (2 : ℤ) ∣ a i :=
  ⟨_, (halve P hP a Q ha).1 i⟩

theorem independent (P : Fin 6 → E.Point) (hP : coords P) (a : Fin 6 → ℤ)
    (ha : (∑ i, a i • P i) = 0) (j : Fin 6) : a j = 0 := by
  by_contra h
  obtain ⟨hd,hq⟩ := halve P hP a 0 (by simpa using ha)
  have e := hd j
  have lt : (a j / 2).natAbs < (a j).natAbs := by omega
  have hh := independent P hP (fun i => a i / 2) hq j
  omega
termination_by (a j).natAbs
decreasing_by exact lt
end SecondUnion
end
