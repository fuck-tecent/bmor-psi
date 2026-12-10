import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.SmoothMain
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.BandTransform
import Conjectures.Cuts.Task31e1f893f221331ee19710f3

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_neg kusmin_landau)
open scoped ComplexConjugate

/-- The nonstationary branch on page 423. When the largest derivative is at most
    one half, the first derivative test gives an inverse first derivative error. -/
theorem small_monomial_sum {γ u M : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hu : 0 < u)
    (hM : 1 ≤ M) {a b : ℕ} (ha : M ≤ a) (hb : (b : ℝ) ≤ 2*M)
    (hs : u*γ*M^(γ-1) ≤ 1/2) :
    ‖∑ m ∈ Ioc a b, eK (u*(m : ℝ)^γ)‖ ≤ 3/(u*γ*M^(γ-1)) := by
  let v := u*γ*M^(γ-1)
  have hM0 : 0 < M := by linarith
  have hv : 0 < v := mul_pos (mul_pos hu hg) (Real.rpow_pos_of_pos hM0 _)
  have hd : 0 < v/3 := by positivity
  have hd' : v/3 ≤ 1/2 := by change v ≤ 1/2 at hs; linarith
  have hneg : γ-1 ≤ 0 := by linarith
  have bounds (n : ℕ) (hn₁ : a < n) (hn₂ : n ≤ b) : v/3 ≤ u*powerIncrement γ n ∧
      u*powerIncrement γ n ≤ v := by
    have hnM : M ≤ n := ha.trans (by exact_mod_cast hn₁.le)
    have hn0 := hM0.trans_le hnM
    have hn' : (n : ℝ)+1 ≤ 3*M := by
      have hnb : (n : ℝ) ≤ b := by exact_mod_cast hn₂
      linarith
    have h3 : (1/3:ℝ) ≤ 3^(γ-1) := calc
      _ = (3:ℝ)^(-1:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hpow := Real.rpow_le_rpow_of_nonpos (show 0 < (n : ℝ)+1 by positivity) hn' hneg
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hM0.le] at hpow
    have hlow := (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hM0.le (γ-1))).trans hpow
    have hhigh := Real.rpow_le_rpow_of_nonpos hM0 hnM hneg
    obtain ⟨hl,hh⟩ := PSScratch.PSIndicator.increment_bounds hg hg' hn0
    simp only [powerIncrement, Nat.cast_add, Nat.cast_one]
    dsimp only [v]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl hu.le, mul_le_mul_of_nonneg_left hlow (mul_pos hu hg).le]
    · linarith only [mul_le_mul_of_nonneg_left hh hu.le, mul_le_mul_of_nonneg_left hhigh (mul_pos hu hg).le]
  let F (n : ℕ) := -u*(n : ℝ)^γ
  have hstep (n : ℕ) : F (n+1) - F n = -u*powerIncrement γ n := by
    simp only [F, powerIncrement, Nat.cast_add, Nat.cast_one]; ring
  have h := kusmin_landau (f := F) (a := a) (b := b) (m := (-1:ℤ)) hd hd'
    (fun n h₁ h₂ => by rw [hstep]; norm_num; linarith only [(bounds n h₁ h₂).2, hs, hd'])
    (fun n h₁ h₂ => by rw [hstep]; norm_num; linarith only [(bounds n h₁ h₂).1])
    (fun n _ _ => by
      change F (n+1)-F n ≤ F ((n+1)+1)-F (n+1)
      rw [hstep, hstep]
      exact mul_le_mul_of_nonpos_left (powerIncrement_decreasing hg.le hg' n) (neg_nonpos.mpr hu.le))
  rw [← Complex.norm_conj] at h
  simpa only [F, map_sum, ← eK_neg, neg_mul, neg_neg, one_div_div] using h

/-- The complementary derivative range is covered by the second derivative
    estimate. Both its terms are controlled by the same stationary scale. -/
theorem large_monomial_sum {γ u M : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (hM : 1 ≤ M) {a b : ℕ} (ha : M ≤ a) (hb : (b : ℝ) ≤ 2*M) (hab : a ≤ b)
    (hs : 1/2 ≤ u*γ*M^(γ-1)) :
    ‖∑ m ∈ Ioc a b, eK (u*(m : ℝ)^γ)‖ ≤
      (128 + 256/(1-γ)) * (Real.sqrt u * M^(γ/2)) := by
  have hM0 : 0 < M := by linarith
  have hsub : 0 < 1-γ := by linarith
  let l := monomialCurvature γ u M / 16
  have hl : 0 < l := by unfold l monomialCurvature; positivity
  have hdom (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) ((b : ℝ)+2)) := hM0.trans_le (ha.trans ht.1)
  have hbds (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) ((b : ℝ)+2)) :
      l ≤ monomialCurvature γ u t ∧ monomialCurvature γ u t ≤ 16*l := by
    have htM := ha.trans ht.1
    have ht4 : t ≤ 4*M := by linarith only [ht.2, hb, hM]
    have h₁ := Real.rpow_le_rpow_of_nonpos (hdom t ht) ht4 (show γ-2 ≤ 0 by linarith)
    have h₂ := Real.rpow_le_rpow_of_nonpos hM0 htM (show γ-2 ≤ 0 by linarith)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hM0.le] at h₁
    have h4 : (1/16:ℝ) ≤ 4^(γ-2) := calc
      _ = (4:ℝ)^(-2:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hh := (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hM0.le _)).trans h₁
    have hc : 0 ≤ u*γ*(1-γ) := by positivity
    dsimp [l,monomialCurvature]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hh hc]
    · linarith only [mul_le_mul_of_nonneg_left h₂ hc]
  have hv := PSScratch.TypeII.vdC_second_deriv_real (F := fun t : ℝ => -u*t^γ)
    (F' := monomialSlope γ u) (F'' := monomialCurvature γ u)
    hab hl (by linarith : l ≤ 16*l)
    (fun t ht => (monomial_derivatives (hdom t ht) γ u).1)
    (fun t ht => (monomial_derivatives (hdom t ht) γ u).2.1) (Or.inl hbds)
  rw [← Complex.norm_conj] at hv
  simp only [map_sum, ← eK_neg, neg_mul, neg_neg, mul_div_cancel_right₀ _ hl.ne'] at hv
  have hpow : M^(γ-2)*M=M^(γ-1) := by
    nth_rw 2 [← Real.rpow_one M]
    rw [← Real.rpow_add hM0, show γ-2+1=γ-1 by ring]
  have hM_l : 1-γ ≤ 32*M*l := by
    unfold l monomialCurvature
    linear_combination 2 * (mul_le_mul_of_nonneg_right hs hsub.le) -
      2*u*γ*(1-γ)*hpow
  have hlow : 1 / Real.sqrt l ≤ (32/(1-γ))*(M*Real.sqrt l) := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hl)).mpr
    rw [show 32/(1-γ)*(M*Real.sqrt l)*Real.sqrt l=32*M*l/(1-γ) by
      calc
        _ = 32*M*(Real.sqrt l)^2/(1-γ) := by ring
        _ = _ := by rw [Real.sq_sqrt hl.le]]
    exact (le_div_iff₀ hsub).mpr (by simpa using hM_l)
  have hfactor : M*Real.sqrt l ≤ Real.sqrt u*M^(γ/2) := by
    have hMpow : M^(γ-2)*M^2 = M^γ := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM0]
      norm_num
    have hhalf : (M^(γ/2))^2 = M^γ := by
      rw [← Real.rpow_natCast (M^(γ/2)) 2, ← Real.rpow_mul hM0.le]
      congr 1; norm_num
    have hcoef : γ*(1-γ) ≤ 16 := by nlinarith [sq_nonneg γ]
    have hsq : (M*Real.sqrt l)^2 ≤ (Real.sqrt u*M^(γ/2))^2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hu.le, hhalf]
      unfold l monomialCurvature
      calc
        _ = u * (γ*(1-γ)/16) * (M^(γ-2)*M^2) := by ring
        _ ≤ _ := by
          rw [hMpow]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu.le (by linarith))
            (Real.rpow_nonneg hM0.le _)
    exact le_of_sq_le_sq hsq (by positivity)
  have hlen : (b : ℝ)-a ≤ M := by linarith only [ha,hb]
  calc
    _ ≤ _ := hv
    _ ≤ (128+256/(1-γ))*(M*Real.sqrt l) := by
      calc
        _ ≤ 8*(16*(M*Real.sqrt l)+(32/(1-γ))*(M*Real.sqrt l)) := by
          linarith only [mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg l), hlow]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor (by positivity)

/-- The bound holds throughout a positive dyadic band, uniformly in its endpoints. -/
theorem band_monomial_sum {γ u U M : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hU : 0 < U) (hlo : U ≤ u) (hhi : u ≤ 2*U) (hM : 1 ≤ M)
    {a b : ℕ} (ha : M ≤ a) (hb : (b : ℝ) ≤ 2*M) (hab : a ≤ b) :
    ‖∑ m ∈ Ioc a b, eK (u*(m : ℝ)^γ)‖ ≤
      (128+256/(1-γ))*(Real.sqrt (2*U)*M^(γ/2)) + 3/(U*γ*M^(γ-1)) := by
  have hu := hU.trans_le hlo
  have hM0 := zero_lt_one.trans_le hM
  have hs : 0 < 1-γ := by linarith
  by_cases h : u*γ*M^(γ-1) ≤ 1/2
  · apply (small_monomial_sum hg hg'.le hu hM ha hb h).trans
    refine le_trans ?_ (le_add_of_nonneg_left (a := 3/(U*γ*M^(γ-1))) (by positivity))
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hg.le)
        (Real.rpow_nonneg hM0.le _))
  · apply (large_monomial_sum hg hg' hu hM ha hb hab (le_of_not_ge h)).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhi) (Real.rpow_nonneg hM0.le _))
      (by positivity)

/-- The first bound on a positive frequency-difference band on page 423.
    It includes the near-diagonal spacing estimate and all twists and tent weights. -/
theorem small_gap_band_bound {γ ξ W U M : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hM : 1 ≤ M) {a b : ℕ} (ha : M ≤ a) (hb : (b : ℝ) ≤ 2*M) (hab : a ≤ b)
    (hU : 0 < U) (hW : 0 < W) {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (P : ℝ → Prop) [DecidablePred P] (hP : ∀ u, P u → U ≤ u ∧ u ≤ 2*U) :
    (∑ h ∈ Ico H (2*H), ∑ k ∈ Ico H (2*H),
      ‖signedGapBlock (Ioc a b) (Ioc N (2*N)) γ ξ W h k P‖) ≤
      ((4096/γ)*(2*U)*H*(N : ℝ)^(2-γ) + 32*(H : ℝ)*N*logWidth H N) *
        ((128+256/(1-γ))*(Real.sqrt (2*U)*M^(γ/2)) + 3/(U*γ*M^(γ-1))) := by
  let A := Ico H (2*H)
  let B := Ioc N (2*N)
  let E := (128+256/(1-γ))*(Real.sqrt (2*U)*M^(γ/2)) + 3/(U*γ*M^(γ-1))
  let F (q : Quad) := if P (frequencyGap γ q) then E else 0
  have hsub : 0 < 1-γ := by linarith
  have hM0 := zero_lt_one.trans_le hM
  have hE : 0 ≤ E := by unfold E; positivity
  have row (h k : ℕ) : ‖signedGapBlock (Ioc a b) B γ ξ W h k P‖ ≤
      ∑ n ∈ B, ∑ r ∈ B, F ((h,k),(n,r)) := by
    unfold signedGapBlock
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro n _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro r _
    let u := frequencyGap γ ((h,k),(n,r))
    change ‖(if P u then weightedGapTerm _ _ _ _ _ _ _ _ else 0)‖ ≤ if P u then E else 0
    by_cases hp : P u
    · simp only [ite_eq_left hp]
      rw [weightedGapTerm_factor, norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (bandMultiplier_norm hW n r)).trans
      exact band_monomial_sum hg hg' hU (hP u hp).1 (hP u hp).2 hM ha hb hab
    · simp [hp]
  calc
    _ ≤ ∑ h ∈ A, ∑ k ∈ A, ∑ n ∈ B, ∑ r ∈ B, F ((h,k),(n,r)) :=
      sum_le_sum fun h _ => sum_le_sum fun k _ => row h k
    _ = ((bandQuadruples A B γ P).card : ℝ)*E := by
      have hsum : (∑ q ∈ (A ×ˢ A) ×ˢ (B ×ˢ B), F q) = ((bandQuadruples A B γ P).card : ℝ)*E := by
        dsimp [F]
        rw [← sum_filter]
        simp [bandQuadruples]
      simpa only [sum_product] using hsum
    _ ≤ _ := mul_le_mul_of_nonneg_right (bandQuadruples_card_le hg hg'.le hU hH hN P hP) hE

end RivatSargos2001
