import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeylMajor

namespace KawadaWooley.QuarticMonomial
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

private theorem positive_residual {A L : ℕ} {P β : ℝ}
    (hP : 0 < P) (hβ : 0 < β) (hA : P ≤ (A:ℝ)+1) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : β*P^3 ≤ 1/64) (hL : 0 < L) :
    ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4)‖ ≤ 1/(4*β*P^3) := by
  let g := fun x : ℝ => β*x^4
  let l := 4*β*P^3
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hd (x : ℝ) : deriv g x = 4*β*x^3 := by
    convert ((hasDerivAt_pow 4 x).const_mul β).deriv using 1 <;> norm_num <;> ring
  have hm : MonotoneOn (deriv g) (Set.Icc ((A+1:ℕ):ℝ) ((A+L:ℕ):ℝ)) := by
    intro u hu v hv huv
    rw [hd,hd]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hu.1) huv 3) (by positivity)
  have hl : 0 < l := by dsimp [l]; positivity
  have hl' : l ≤ 1/2 := by dsimp [l]; linarith only [hsmall]
  have hb x (hx : ((A+1:ℕ):ℝ) ≤ x) (hx' : x ≤ ((A+L:ℕ):ℝ)) : l ≤ deriv g x ∧ deriv g x ≤ 1-l := by
    rw [hd]
    have hxP : P ≤ x := hA.trans (by simpa only [Nat.cast_add,Nat.cast_one] using hx)
    have hlower := pow_le_pow_left₀ hP.le hxP 3
    have hupper := pow_le_pow_left₀ (hP.le.trans hxP) (hx'.trans hB) 3
    dsimp only [l]
    constructor
    · exact mul_le_mul_of_nonneg_left hlower (by positivity)
    · nlinarith only [mul_le_mul_of_nonneg_left hupper (show 0 ≤ 4*β by positivity),hsmall]
  have he := KusminLandau.continuous_estimate (A+1) (A+L) (by omega) g hg hm l hl hl' hb
  have hset : Ioc A (A+L) = Icc (A+1) (A+L) := by ext; simp
  rw [hset]
  change ‖∑ n ∈ Icc (A+1) (A+L), Complex.exp (2*Real.pi*Complex.I*(g n:ℂ))‖ ≤ 1/l at he
  have hphase (n : ℕ) : e (β*(n:ℝ)^4) = Complex.exp (2*Real.pi*Complex.I*(g n:ℂ)) := by
    unfold g e
    congr 1
    ring
  simp_rw [hphase]
  exact he

/-- Dyadic first-derivative decay for the zero Fourier coefficient on every subinterval. -/
theorem residual_bound {A L : ℕ} {P β : ℝ}
    (hP : 0 < P) (hA : P ≤ (A:ℝ)+1) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : |β| *P^3 ≤ 1/64) :
    ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4)‖ ≤ 4*P/(1+|β| *P^4) := by
  have habs := abs_nonneg β
  have hden : 0 < 1+|β| *P^4 := by positivity
  by_cases h : |β| *P^4 ≤ 1
  · have htriv : ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4)‖ ≤ (L:ℝ) := by
      apply (norm_sum_le ..).trans
      simp
    apply htriv.trans
    apply (le_div_iff₀ hden).mpr
    have hl : (L:ℝ) ≤ 2*P := by
      push_cast at hB
      linarith only [hB,(Nat.cast_nonneg A : 0 ≤ (A : ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L),hl]
  by_cases hl : L=0
  · subst L; simpa using (show 0 ≤ 4*P/(1+|β| *P^4) by positivity)
  have hβ : 0 < |β| := by
    by_contra! he
    have := le_antisymm he habs
    rw [this,zero_mul] at h
    norm_num at h
  have he := positive_residual hP hβ hA hB hsmall (Nat.pos_of_ne_zero hl)
  have hn : ‖∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4)‖ = ‖∑ n ∈ Ioc A (A+L), e (|β| *(n:ℝ)^4)‖ := by
    rcases le_total 0 β with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      simp_rw [neg_mul,←star_e,←star_sum,norm_star]
  rw [hn]
  apply he.trans
  apply (div_le_div_iff₀ (by positivity) hden).mpr
  nlinarith only [lt_of_not_ge h]

/-- A reduced rational approximation for the dyadic integer quartic sum. -/
theorem major_estimate {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a A L : ℕ) (P β : ℝ),
      a.Coprime q → 0 < P → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      |β| *P^3*q ≤ 1/64 →
      ‖∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^4)‖ ≤
        128*KawadaWooley.QuarticWeight.w4 q*P/(1+|β| *P^4) + C*(q:ℝ)^(7/8+ε) := by
  obtain ⟨C,hC,herr⟩ := local_power_error hε
  refine ⟨C,hC,?_⟩
  intro q _ a A L P β hcop hP hA hB hsmall
  have he := herr a A L P β hcop hP hB hsmall
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hs : |β| *P^3 ≤ 1/64 :=
    (le_mul_of_one_le_right (by positivity) hq1).trans hsmall
  have hr := residual_bound hP hA hB hs
  have hc := KawadaWooley.QuarticWeight.complete_sum_bound q a (NeZero.pos q) hcop
  have hw := KawadaWooley.QuarticWeight.w4_nonneg q
  have hzero : ‖(q:ℂ)⁻¹ * completeExpSum q a 4 * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4))‖ ≤
        128*KawadaWooley.QuarticWeight.w4 q*P/(1+|β| *P^4) := by
    rw [norm_mul,norm_mul,show ‖(q:ℂ)⁻¹‖=(q:ℝ)⁻¹ by simp]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hr (norm_nonneg _) (by positivity)).trans_eq
    field_simp
    ring
  exact (norm_le_insert' _ _).trans (add_le_add hzero he)

end
end KawadaWooley.QuarticMonomial
