import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorScale
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.CofactorSifted
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SelbergScales
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.TupleSelberg

open Filter Finset

namespace KcShiftTuple

/-- Lemma 15.5, uniformly over all distinct positive coefficients in a fixed
polylogarithmic box and including the case of no shifted forms. -/
theorem simultaneous_prime_count (r : ℕ) {N : ℤ} (hN : N ≠ 0) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ a : Fin r → ℕ, Function.Injective a →
      (∀ i, 0 < a i ∧ (a i : ℝ) ≤ (Real.log Q)^b) →
      (((Ioc ⌊Q⌋₊ ⌊2*Q⌋₊).filter fun q : ℕ => q.Prime ∧ ∀ i, Nat.Prime (((a i : ℤ)*q+N).toNat)).card : ℝ) ≤
        C * Q / (Real.log Q)^(r+1) * Real.log (Real.log Q) := by
  let s := r+1
  have hs : 1 ≤ s := Nat.succ_pos _
  obtain ⟨A,hA,hsc⟩ := selberg_scales s hs
  obtain ⟨B,hB,hdensity⟩ := selberg_density s
  refine ⟨6*A*B+1,by positivity,?_⟩
  filter_upwards [hsc,discriminant_factor_scale r hN hb,
    eventually_ge_atTop (2*(N.natAbs : ℝ)+2),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with Q hsc hdis hQ hll hL
  intro a hi ha
  let L := Real.log Q
  let w := (Real.log L)^2
  let d := tupleDiscriminant N a
  obtain ⟨z,ξ,hw,hsw,hwz,hzQ,hξ,hm,hd,herr⟩ := hsc
  have hQ0 : 0 ≤ Q := by linarith [(Nat.cast_nonneg N.natAbs : (0:ℝ) ≤ N.natAbs)]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  change 1 ≤ Real.log L at hll
  let P := selbergPrimes w z d
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ r+1 < p ∧ ¬p ∣ d := by
    obtain ⟨hp',hpw,hpd⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp').2,by exact_mod_cast hsw.trans_lt hpw,hpd⟩
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ (p : ℝ) ≤ z := by
    have h := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    exact ⟨(hP p hp).1,(Nat.le_floor_iff (by linarith : 0 ≤ z)).mp h⟩
  have hM := selberg_log_moment (w := w) (by linarith : 1 ≤ z) d s
  have hm' := (mul_le_mul_of_nonneg_left hM (by norm_num : (0:ℝ) ≤ 2)).trans
    (by simpa only [mul_assoc] using hm)
  let X := ⌊2*Q⌋₊ + 1
  have hsel := tuple_selberg N a 0 X P hP hξ (by simpa [s] using hm')
  have hcnt := card_le_card (cofactor_sifted N a (fun i => (ha i).1) hQ0 (by linarith) hzQ P hP')
  have hd' := hdensity w z d hw hwz (discriminant_pos hN (fun i => (ha i).1) hi).ne' (hdis a hi ha) hsw
  have hX : (X : ℝ) ≤ 3*Q := by
    dsimp [X]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 2*Q)]
  have hD := hd'.trans (mul_le_mul_of_nonneg_left hd hB.le)
  have hscale := mul_le_mul (by linarith only [hX] : 2*(X : ℝ) ≤ 6*Q) hD
    (prod_nonneg (fun p hp => by
      have h := (mem_filter.mp hp).2.1
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0 : ℝ) < p)).mpr (hsw.trans h.le)))) (by positivity)
  have he := add_le_add hscale herr
  have hcR : _ ≤ ((Ico 0 (0+X)).filter fun q : ℕ => ∀ p ∈ P, ¬p ∣ (sieveValue N a (q : ℤ)).natAbs).card := hcnt
  refine (Nat.cast_le.mpr hcR).trans (hsel.trans ?_)
  change 2*(X:ℝ)*(∏ p ∈ P, (1-((r:ℝ)+1)/p)) + (ξ:ℝ)^8 ≤ _
  have he' : 2*(X:ℝ)*(∏ p ∈ P, (1-((r:ℝ)+1)/p)) + (ξ:ℝ)^8 ≤
      6*Q*(B*(A*Real.log L/L^s))+Q/L^s := by simpa [s,L] using he
  refine he'.trans ?_
  change _ ≤ (6*A*B+1)*Q/L^s*Real.log L
  have hn := mul_le_mul_of_nonneg_left hll (div_nonneg hQ0 (pow_nonneg hL0.le s))
  simp only [div_eq_mul_inv] at hn ⊢
  linear_combination hn

end KcShiftTuple
