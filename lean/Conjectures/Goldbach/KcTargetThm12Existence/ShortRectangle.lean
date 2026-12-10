import Mathlib
import Conjectures.Goldbach.KcTargetThm12Existence.RectangleRelation
import Conjectures.Goldbach.KcTargetThm12Existence.RectangleFinish

open Filter Polynomial
open scoped BigOperators


namespace KCSevenRectangle

set_option maxRecDepth 4096 in
private theorem eventually_small_height :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ Q : ℕ, Q₀ ≤ Q →
      ((30 : ℕ).factorial : ℝ) * (((Q : ℝ) ^ (1 / 250 : ℝ)) ^ 210 *
        ((Q : ℝ) ^ (87 / 100 : ℝ)) ^ 15) < (Q : ℝ) ^ 14 := by
  have ht : Tendsto (fun Q : ℕ => (Q : ℝ) ^ (11 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have he := (eventually_ge_atTop (1 : ℕ)).and
    (ht.eventually (eventually_gt_atTop ((30 : ℕ).factorial : ℝ)))
  obtain ⟨Q₀, hQ₀⟩ := (eventually_atTop.mp he)
  refine ⟨max 1 Q₀, le_max_left _ _, fun Q hQ => ?_⟩
  obtain ⟨h1, hpow⟩ := hQ₀ Q ((le_max_right _ _).trans hQ)
  have hpos : 0 < (Q : ℝ) := by exact_mod_cast (one_pos.trans_le h1)
  have heq : ((Q : ℝ) ^ (1 / 250 : ℝ)) ^ 210 *
        ((Q : ℝ) ^ (87 / 100 : ℝ)) ^ 15 = (Q : ℝ) ^ (1389 / 100 : ℝ) := by
    rw [← Real.rpow_mul_natCast hpos.le, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
    congr 1
    norm_num
  rw [heq]
  calc
    _ < (Q : ℝ) ^ (11 / 100 : ℝ) * (Q : ℝ) ^ (1389 / 100 : ℝ) :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hpos _)
    _ = _ := by rw [← Real.rpow_add hpos]; norm_num

set_option maxRecDepth 4096 in
private theorem taylor_eval_add {R : Type*} [CommSemiring R] (P : R[X]) (a x : R) :
    (P.taylor a).eval x = P.eval (x + a) := by simp [taylor_apply, eval_comp]

set_option maxRecDepth 4096 in
private noncomputable def shiftLeft {R : Type*} [CommRing R] (a : R) (L : R[X]) : R[X] :=
  L.taylor a

set_option maxRecDepth 4096 in
private noncomputable def shiftRight {R : Type*} [CommRing R] (a b : R) (L U : R[X]) : R[X] :=
  U.taylor a - C b * L.taylor a

set_option maxRecDepth 4096 in
private theorem shift_data {R : Type*} [CommRing R] (a b : R) {L U : R[X]}
    (hL : L.natDegree ≤ 1) (hU : U.natDegree ≤ 1) (hne : L ≠ 0 ∨ U ≠ 0) :
    let L' := shiftLeft a L
    let U' := shiftRight a b L U
    L'.natDegree ≤ 1 ∧ U'.natDegree ≤ 1 ∧ (L' ≠ 0 ∨ U' ≠ 0) := by
  refine ⟨by simpa [shiftLeft] using hL, ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le (by simpa using hU)
      ((natDegree_C_mul_le ..).trans (by simpa using hL)))
  · rcases hne with hL' | hU'
    · exact Or.inl (by simpa [shiftLeft] using hL')
    · by_cases hz : L = 0
      · exact Or.inr (by simpa [shiftRight, hz] using hU')
      · exact Or.inl (by simpa [shiftLeft] using hz)

set_option maxRecDepth 4096 in
private theorem shift_congruence {R : Type*} [CommRing R] (a b x y : R) (L U : R[X])
    (h : L.eval x * y = U.eval x) :
    (shiftLeft a L).eval (x - a) * (y - b) = (shiftRight a b L U).eval (x - a) := by
  simp only [shiftLeft, shiftRight, taylor_eval_add, sub_add_cancel, eval_sub, eval_mul, eval_C]
  rw [← h]
  ring

set_option maxRecDepth 4096 in
/-- Appendix C.5 for integer points of bounded coordinate diameters. -/
theorem shortRectangle {I : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (Q : ℕ), Q₀ ≤ Q → Squarefree Q → ∀ (S : Finset I) (x y : I → ℤ),
      Set.InjOn x (↑S : Set I) →
      (∀ a ∈ S, ∀ b ∈ S, |((x a - x b : ℤ) : ℝ)| ≤ (Q : ℝ) ^ (1 / 250 : ℝ)) →
      (∀ a ∈ S, ∀ b ∈ S, |((y a - y b : ℤ) : ℝ)| ≤ (Q : ℝ) ^ (87 / 100 : ℝ)) →
      (∀ p : ℕ, p.Prime → p ∣ Q → ∃ L U : (ZMod p)[X],
        L.natDegree ≤ 1 ∧ U.natDegree ≤ 1 ∧ (L ≠ 0 ∨ U ≠ 0) ∧
        ∀ i ∈ S, L.eval (x i : ZMod p) * (y i : ZMod p) = U.eval (x i : ZMod p)) →
      (∃ p : ℕ, p.Prime ∧ (Q : ℝ) ^ (1 / 250 : ℝ) < p ∧
        ∃ (L U : (ZMod p)[X]) (z : ZMod p), L ≠ 0 ∧
          L.natDegree ≤ 1 ∧ U.natDegree ≤ 1 ∧ L.eval z = 0 ∧ U.eval z ≠ 0 ∧
          ∀ i ∈ S, L.eval (x i : ZMod p) * (y i : ZMod p) = U.eval (x i : ZMod p)) →
      (S.card : ℝ) ≤ C * (Q : ℝ) ^ ε := by
  classical
  obtain ⟨Q₀, hQ₀, hheight⟩ := eventually_small_height
  obtain ⟨C, hC, hfinish⟩ :=
    KcShortRectangle.exists_card_bound_of_integer_relation (I := I) 14 14 ε hε
  refine ⟨Q₀, hQ₀, C, hC, fun Q hQ hsq S x y hinj hx hy hmod hdist => ?_⟩
  have hQreal : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ₀.trans hQ
  obtain hEmpty | ⟨i₀, hi₀⟩ := S.eq_empty_or_nonempty
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    positivity
  let xx : I → ℤ := fun i => x i - x i₀
  let yy : I → ℤ := fun i => y i - y i₀
  let Xb := (Q : ℝ) ^ (1 / 250 : ℝ)
  let Yb := (Q : ℝ) ^ (87 / 100 : ℝ)
  obtain ⟨A, B, hne, hA, hB, hAc, hBc, hrel⟩ :=
    exists_relation_of_height (I := S) hsq (X := Xb) (Y := Yb)
      (Real.one_le_rpow hQreal (by positivity)) (Real.one_le_rpow hQreal (by positivity))
      (hheight Q hQ) (fun i => xx i) (fun i => yy i)
      (fun i => hx i i.2 i₀ hi₀) (fun i => hy i i.2 i₀ hi₀) (by
        intro p hp hpd
        obtain ⟨L, U, hL, hU, hLU, h⟩ := hmod p hp hpd
        obtain ⟨hLd, hUd, hne'⟩ := shift_data (x i₀ : ZMod p) (y i₀ : ZMod p) hL hU hLU
        refine ⟨_, _, hLd, hUd, hne', fun i => ?_⟩
        simpa [xx, yy, Int.cast_sub] using
          shift_congruence (x i₀ : ZMod p) (y i₀ : ZMod p) _ _ L U (h i i.2))
  obtain ⟨p, pp, hp, L, U, z, hL0, hLd, hUd, hLz, hUz, h⟩ := hdist
  have hshort (a) (ha : a ∈ S) (b) (hb : b ∈ S) : (xx a - xx b).natAbs < p := by
    have hxx : xx a - xx b = x a - x b := by dsimp [xx]; ring
    rw [hxx]
    have hm : |((x a - x b : ℤ) : ℝ)| < (p : ℝ) := (hx a ha b hb).trans_lt hp
    have hm' : ((x a - x b).natAbs : ℝ) < (p : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hm
    exact_mod_cast hm'
  obtain ⟨hLd', hUd', _⟩ := shift_data (x i₀ : ZMod p) (y i₀ : ZMod p) hLd hUd (Or.inl hL0)
  apply hfinish Q hQreal S xx yy p pp A B hne hA hB hAc hBc
    (fun a ha b hb hab => hinj ha hb (sub_left_inj.mp hab)) hshort
    (shiftLeft (x i₀ : ZMod p) L) (shiftRight (x i₀ : ZMod p) (y i₀ : ZMod p) L U)
    (z - (x i₀ : ZMod p)) (by simpa [shiftLeft] using hL0) hLd' hUd'
  · simpa [shiftLeft, taylor_eval_add] using hLz
  · simpa [shiftRight, taylor_eval_add, hLz] using hUz
  · exact fun i hi => hrel ⟨i, hi⟩
  · intro i hi
    simpa [xx, yy, Int.cast_sub] using
      shift_congruence (x i₀ : ZMod p) (y i₀ : ZMod p) _ _ L U (h i hi)


end KCSevenRectangle
