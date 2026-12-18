import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.BoxGrowthGeneral
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.Hoheisel
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.Linnik

namespace LeinsterPrimeInput

open Filter BigOperators

theorem least_prime_nat_power :
    ∃ E : ℕ, 1 ≤ E ∧ ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q=a % q ∧ (p : ℝ) ≤ (q : ℝ)^E := by
  obtain ⟨L,hL,H⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.exists_prime_modEq_le_pow
  obtain ⟨E,hE⟩ := exists_nat_gt L
  have hE1 : 1 ≤ E := by
    have hE0 : (0 : ℝ)<E := hL.trans hE
    have hEN : 0 < E := by exact_mod_cast hE0
    omega
  refine ⟨E,hE1,?_⟩
  intro q a hq ha
  obtain ⟨p,hp,hmod,hbound⟩ := H hq ha
  refine ⟨p,hp,hmod,le_trans hbound ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hq1 hE.le
  simpa only [Real.rpow_natCast] using hpow

theorem short_interval_input :
    ∃ θ X : ℝ, 0<θ ∧ θ<1 ∧ ∀ x : ℝ, X ≤ x →
      ∃ p : ℕ, p.Prime ∧ x+x^θ<(p : ℝ) ∧ (p : ℝ) ≤ x+3*x^θ := by
  obtain ⟨θ,hθ,H⟩ := LixiangAnalyticNumberTheory.PrimeDistribution.hoheisel_primes_in_power_intervals
  have hp := H θ ⟨le_refl _,hθ.2⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp hp
  refine ⟨θ,max 2 X,by linarith [hθ.1],hθ.2,?_⟩
  intro x hx
  have hx2 : (2 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hx2]
  have hx0 : (0 : ℝ)<x := by linarith only [hx2]
  have hθ0 : (0 : ℝ) ≤ θ := by linarith [hθ.1]
  have hxp : (0 : ℝ) ≤ x^θ := Real.rpow_nonneg hx0.le _
  have hxpow : x^θ ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hθ.2.le
  have hyX : X ≤ x+x^θ := by
    have hXX : X ≤ x := (le_max_right _ _).trans hx
    linarith only [hXX,hxp]
  obtain ⟨p,hpP,hpx,hpy⟩ := (hX _ hyX).2
  have h2θ : (2 : ℝ)^θ ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hθ.2.le
  have hypow : (x+x^θ)^θ ≤ 2*x^θ := by
    calc
      _ ≤ (2*x)^θ := Real.rpow_le_rpow (by positivity) (by linarith only [hxpow]) hθ0
      _ = (2 : ℝ)^θ*x^θ := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h2θ hxp
  exact ⟨p,hpP,hpx,by linarith only [hpy,hypow]⟩

theorem unconditional_prime_inputs :
    ∃ E : ℕ, 1 ≤ E ∧ ∃ x₀ : ℝ, 2 ≤ x₀ ∧ ∃ K : ℕ,
      LeinsterSplice.LeastPrimePowerBound 1 E ∧
      LeinsterSplice.GreedyPrimeInput x₀ K := by
  obtain ⟨E,hE,hAP⟩ := least_prime_nat_power
  obtain ⟨θ,X,hθ,hθ1,hp⟩ := short_interval_input
  obtain ⟨x₀,hx₀,K,hI⟩ := LeinsterSplice.greedy_input_of_short_interval hθ hθ1 hp
  refine ⟨E,hE,x₀,hx₀,K,?_,hI⟩
  intro q a hq ha
  simpa only [one_mul] using hAP q a hq ha

open scoped Classical in
theorem unbounded_of_box_packages
    (boxes : ∀ N L₀ : ℕ, ∀ R₀ C' : ℝ, ∀ k : ℕ,
      R₀ < 2 → 0 < C' → Nonempty (LeinsterSplice.BoxPackage N L₀ R₀ C' k)) :
    ¬ ∃ n : ℕ, ∀ (G : Type) [Group G] [Fintype G],
      (∑ H : {H : Subgroup G // H.Normal}, Nat.card H) = 2 * Fintype.card G →
      Fintype.card G < n := by
  obtain ⟨E,_,x₀,hx₀,K,hAP,hI⟩ := unconditional_prime_inputs
  apply LeinsterSplice.unbounded_from_quantitative_boxes (by norm_num : (0:ℝ) < 1) hAP hx₀ hI
  intro N L₀ R₀ C' hR₀ hC'
  exact boxes N L₀ R₀ C' (2*K+2*E+2) hR₀ hC'

end LeinsterPrimeInput
