import Conjectures.Erdos.P1057.Part021

universe u uA uE uF uG uJ uK uP uX uY v w z

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_sum_filter_coprime_relative_error (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (F : ℕ → ℂ) (hF : ∀ p ∈ S, ‖F p‖ ≤ 1)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hlower : ∀ p ∈ S, a ≤ (p : ℝ)) (hupper : ∀ p ∈ S, (p : ℝ) ≤ B)
    {m : ℕ} (hm : m ≠ 0) :
    ‖∑ p ∈ S.filter (fun p => p.Coprime m), F p‖ ≤
      ‖∑ p ∈ S, F p‖ + (B / a) * (m.primeFactors.card : ℝ) := by
  classical
  let E := S.filter (fun p => ¬ p.Coprime m)
  have hE : E ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpS, hpc⟩ := mem_filter.mp hp
    apply (hS p hpS).mem_primeFactors _ hm
    simpa only [(hS p hpS).coprime_iff_not_dvd, not_not] using hpc
  have herr : ‖∑ p ∈ E, F p‖ ≤ (B / a) * (m.primeFactors.card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ E, ‖F p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ E, B / a := by
        apply sum_le_sum
        intro p hp
        have hpS := (mem_filter.mp hp).1
        apply (hF p hpS).trans
        exact (one_le_div ha).mpr ((hlower p hpS).trans (hupper p hpS))
      _ = (B / a) * (E.card : ℝ) := by simp [mul_comm]
      _ ≤ (B / a) * (m.primeFactors.card : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hE)) (div_nonneg hB ha.le)
  have hsplit : (∑ p ∈ S.filter (fun p => p.Coprime m), F p) =
      (∑ p ∈ S, F p) - ∑ p ∈ E, F p := by
    apply eq_sub_iff_add_eq.mpr
    rw [show E = S.filter (fun p => ¬ p.Coprime m) from rfl,
      sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    by_cases h : p.Coprime m <;> simp [h]
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl herr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_product_coprime_relative_bound
    (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ a b c U V : ℝ, 2 ≤ a → 0 ≤ b → 0 < c → 0 ≤ U → 0 ≤ V →
      ∀ m : ℕ, m ≠ 0 →
        ‖∑ p ∈ ((primeBand a b).filter
            (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V)).filter
              (fun p => p.Coprime m), χ (p : ZMod q)‖ ≤
          (V / c) * (2 * C * a ^ (-(1 : ℝ) / 32) *
            (1 + Real.log q / Real.log a) + (m.primeFactors.card : ℝ) / a) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_relative_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ a b c U V ha hb hc hU hV m hm
  let S := (primeBand a b).filter
    (fun p : ℕ => U < c * (p : ℝ) ∧ c * (p : ℝ) ≤ V)
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ a < (p : ℝ) ∧ (p : ℝ) ≤ b :=
    (mem_primeBand_iff (by linarith) hb p).mp (mem_filter.mp hp).1
  have hupper (p : ℕ) (hp : p ∈ S) : (p : ℝ) ≤ V / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using (mem_filter.mp hp).2.2
  have herr := prime_sum_filter_coprime_relative_error S (fun p hp => (hS p hp).1)
    (fun p => χ (p : ZMod q)) (fun p _ => χ.norm_le_one _)
    (by linarith : 0 < a) (div_nonneg hV hc.le)
    (fun p hp => (hS p hp).2.1.le) hupper hm
  apply herr.trans
  apply le_trans (add_le_add (hbound q hq χ hχ a b c U V ha hb hc hU hV) le_rfl)
  exact le_of_eq (by ring)
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteFourierSum_separated_bound {ι : Type*}
    (samples : Finset ι) (x : ι → ℝ) {δ N : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hx : ∀ i ∈ samples, 0 ≤ x i ∧ x i ≤ 1)
    (hsep : ∀ i ∈ samples, ∀ j ∈ samples, i ≠ j → δ ≤ |x i - x j|)
    (freq : Finset ℤ) (a : ℤ → ℂ) (hN : 0 ≤ N)
    (hfreq : ∀ n ∈ freq, |(n : ℝ)| ≤ N) :
    (∑ i ∈ samples, ‖finiteFourierSum freq a (x i)‖ ^ 2) ≤
      2 * (δ⁻¹ + 2 + 4 * Real.pi * N) * ∑ n ∈ freq, ‖a n‖ ^ 2 := by
  have henergy : 0 ≤ 2 * ∑ n ∈ freq, ‖a n‖ ^ 2 := by positivity
  have hK : 0 < 1 + 2 * Real.pi * N := by positivity
  have hK2 : (2 * Real.pi * N) ^ 2 ≤ (1 + 2 * Real.pi * N) ^ 2 := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hN]
  have hderiv : (∫ y in (0 : ℝ)..2, ‖finiteFourierDerivative freq a y‖ ^ 2) ≤
      (1 + 2 * Real.pi * N) ^ 2 * (2 * ∑ n ∈ freq, ‖a n‖ ^ 2) :=
    (finiteFourierDerivative_energy_two_le freq a hN hfreq).trans
      (mul_le_mul_of_nonneg_right hK2 henergy)
  have h := separated_samples_norm_sq_le_energy samples x hδ (by norm_num : (0 : ℝ) ≤ 2)
    (fun i hi => (hx i hi).1) (fun i hi => by linarith [(hx i hi).2]) hsep
    (finiteFourierSum freq a) (finiteFourierDerivative freq a)
    (hasDerivAt_finiteFourierSum freq a) (continuous_finiteFourierDerivative freq a)
    hK (finiteFourierSum_energy_two freq a).le hderiv
  convert h using 1; ring
section
variable
  (samples : Finset (ℕ × ℕ))
  {R N : ℝ}
  (hR : 1 ≤ R)
  (hsamples : ∀ v ∈ samples,
      0 < v.2 ∧ v.1 < v.2 ∧ v.1.Coprime v.2 ∧ (v.2 : ℝ) ≤ R)
  (freq : Finset ℤ)
  (a : ℤ → ℂ)
  (hN : 0 ≤ N)
  (hfreq : ∀ n ∈ freq, |(n : ℝ)| ≤ N)
include samples R N hR hsamples freq a hN hfreq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem additive_large_sieve_reduced_fractions
     :
    (∑ v ∈ samples, ‖finiteFourierSum freq a ((v.1 : ℝ) / v.2)‖ ^ 2) ≤
      2 * (R ^ 2 + 2 + 4 * Real.pi * N) * ∑ n ∈ freq, ‖a n‖ ^ 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hδ : 0 < 1 / R ^ 2 := by positivity
  have hδ1 : 1 / R ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos hR0)).mpr (one_le_pow₀ hR)
  obtain ⟨hrange, hsep⟩ := reduced_fraction_samples_data samples hsamples
  have h := finiteFourierSum_separated_bound samples (fun v => (v.1 : ℝ) / v.2)
    hδ hδ1 (fun v hv => ⟨(hrange v hv).1, (hrange v hv).2.le⟩)
    hsep freq a hN hfreq
  simpa only [one_div, inv_inv] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem additive_large_sieve_reduced_fractions_coarse
     :
    (∑ v ∈ samples, ‖finiteFourierSum freq a ((v.1 : ℝ) / v.2)‖ ^ 2) ≤
      (6 + 8 * Real.pi) * (N + R ^ 2) * ∑ n ∈ freq, ‖a n‖ ^ 2 := by
  apply (additive_large_sieve_reduced_fractions samples hR hsamples freq a hN hfreq).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  nlinarith [mul_nonneg (by positivity : 0 ≤ Real.pi) hN,
    mul_nonneg (by positivity : 0 ≤ Real.pi) (sq_nonneg R)]
end
end
section
open scoped BigOperators Classical
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (π : X → ℕ)
  (τ : Y → ℕ)
  (hπ : ∀ x, 0 < π x)
  (hτ : ∀ y, 0 < τ y)
  (U V : ℕ)
  (hU : 0 < U)
  (hV : 0 < V)
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (hμ : ∀ x, 0 ≤ μ x)
  (hν : ∀ y, 0 ≤ ν y)
  (KA : X → X → ℂ)
  (KB : Y → Y → ℂ)
  (f : X → ℂ)
  (g : Y → ℂ)
include X Y sharedInstance1 sharedInstance2 π τ hπ hτ U V hU hV μ ν hμ hν KA KB f g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_kernel_full_phase_enlarged_dyadic_bound
    (hf : ∀ x, finiteKernelTestTransform μ KA f x ≠ 0 →
      (U : ℝ) / 2 ≤ π x ∧ (π x : ℝ) ≤ 4 * U)
    (hg : ∀ y, finiteKernelTestTransform ν KB g y ≠ 0 →
      (V : ℝ) / 2 ≤ τ y ∧ (τ y : ℝ) ≤ 4 * V)
    (hEA : (∑ x, μ x * ‖finiteKernelTestTransform μ KA f x‖ ^ 2) ≤
      4 * ∑ x, μ x * ‖f x‖ ^ 2)
    (hEB : (∑ y, ν y * ‖finiteKernelTestTransform ν KB g y‖ ^ 2) ≤
      4 * ∑ y, ν y * ‖g y‖ ^ 2)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (ζ : ℝ) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      finiteTwoKernelAverage μ ν KA KB x y
        (fun d e => minorProductPhase ζ ((u : ℝ) / r + β) (π d) (τ e))‖ ^ 2 ≤
      1024 * (6 * C * D * (1 + Real.log r) *
        (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (V : ℝ) + (r : ℝ) / ((U : ℝ) * V)) *
        (∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  have hUR : (0 : ℝ) < U := by exact_mod_cast hU
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hpr : ∀ x, finiteKernelTestTransform μ KA f x ≠ 0 →
      1 ≤ π x ∧ π x < 1 + 4 * U := by
    intro x hx
    have hu : π x ≤ 4 * U := by exact_mod_cast (hf x hx).2
    exact ⟨hπ x, by omega⟩
  have htr : ∀ y, finiteKernelTestTransform ν KB g y ≠ 0 →
      (0 : ℤ) ≤ τ y ∧ (τ y : ℤ) ≤ 0 + (4 * V : ℕ) := by
    intro y hy
    have hv : τ y ≤ 4 * V := by exact_mod_cast (hg y hy).2
    constructor
    · positivity
    · exact_mod_cast (show τ y ≤ 0 + 4 * V by omega)
  have hb := two_kernel_supported_rational_bound π τ 1 (4 * U) 0 (4 * V)
    μ ν hμ hν KA KB f g
    (fun x => Complex.exp ((ζ * Real.log (π x : ℝ) : ℝ) * Complex.I))
    (fun y => Complex.exp ((ζ * Real.log (τ y : ℝ) : ℝ) * Complex.I))
    (fun x => real_mellin_factor_norm ζ (π x)) (fun y => real_mellin_factor_norm ζ (τ y))
    hpr htr hC hD (show 0 < (U : ℝ) / 2 by positivity)
    (show 0 < (V : ℝ) / 2 by positivity)
    (fun x hx => (hf x hx).1) (fun y hy => (hg y hy).1)
    hEA hEB hμatom hνatom hr hcop hβ
  have heq : (fun d e => minorProductPhase ζ ((u : ℝ) / r + β) (π d) (τ e)) =
      (fun d e => Complex.exp ((ζ * Real.log (π d : ℝ) : ℝ) * Complex.I) *
        Complex.exp ((ζ * Real.log (τ e : ℝ) : ℝ) * Complex.I) *
        (Complex.exp (Complex.I * (2 * Real.pi * (((u : ℝ) / r + β) * τ e) : ℝ))) ^ π d) := by
    funext d e
    exact minor_product_phase_factor ζ _ (hπ d) (hτ e)
  rw [heq]
  apply hb.trans
  have hL : 1 ≤ 1 + Real.log (r : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast hr : (1 : ℝ) ≤ r)
    linarith
  have hEf : 0 ≤ ∑ x, μ x * ‖f x‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  have hEg : 0 ≤ ∑ y, ν y * ‖g y‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _))
  convert rational_enlarged_dyad_energy_le hUR hVR hrR hL hC hD hEf hEg using 1 <;>
    first | rfl | (push_cast; ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_full_phase_dyadic_comparison
    (hf : ∀ x, f x ≠ 0 → U ≤ π x ∧ π x < 2 * U)
    (hg : ∀ y, g y ≠ 0 → V ≤ τ y ∧ τ y < 2 * V)
    (hTf : ∀ x, finiteKernelTestTransform μ KA f x ≠ 0 →
      (U : ℝ) / 2 ≤ π x ∧ (π x : ℝ) ≤ 4 * U)
    (hTg : ∀ y, finiteKernelTestTransform ν KB g y ≠ 0 →
      (V : ℝ) / 2 ≤ τ y ∧ (τ y : ℝ) ≤ 4 * V)
    (hEA : (∑ x, μ x * ‖finiteKernelTestTransform μ KA f x‖ ^ 2) ≤
      4 * ∑ x, μ x * ‖f x‖ ^ 2)
    (hEB : (∑ y, ν y * ‖finiteKernelTestTransform ν KB g y‖ ^ 2) ≤
      4 * ∑ y, ν y * ‖g y‖ ^ 2)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (ζ : ℝ) :
    let phase := fun x y => minorProductPhase ζ ((u : ℝ) / r + β) (π x) (τ y)
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) *
      ((phase x y - finiteTwoKernelAverage μ ν KA KB x y phase) * f x * g y)‖ ≤
      33 * Real.sqrt (6 * C * D * (1 + Real.log r) *
        (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (V : ℝ) + (r : ℝ) / ((U : ℝ) * V))) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  intro phase
  have hraw := minor_product_phase_dyadic_bound π τ hπ hτ U V hU hV μ ν hμ hν
    f g hf hg hC hD hμatom hνatom hr hcop hβ ζ
  have havg := two_kernel_full_phase_enlarged_dyadic_bound π τ hπ hτ U V hU hV μ ν hμ hν
    KA KB f g hTf hTg hEA hEB hC hD hμatom hνatom hr hcop hβ ζ
  let H := 6 * C * D * (1 + Real.log r) *
    (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (V : ℝ) + (r : ℝ) / ((U : ℝ) * V))
  have hH : 0 ≤ H := by
    have hl := Real.log_nonneg (by exact_mod_cast hr : (1 : ℝ) ≤ r)
    dsimp only [H]
    positivity
  have hEf : 0 ≤ ∑ x, μ x * ‖f x‖ ^ 2 :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _))
  have hEg : 0 ≤ ∑ y, ν y * ‖g y‖ ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _))
  have hp := norm_sub_le_thirty_three_sqrt (mul_nonneg (mul_nonneg hH hEf) hEg) hraw havg
  have he : (∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) *
      ((phase x y - finiteTwoKernelAverage μ ν KA KB x y phase) * f x * g y)) =
      (∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * phase x y) -
      (∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
        finiteTwoKernelAverage μ ν KA KB x y phase) := by
    simp_rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    push_cast
    ring
  rw [he]
  convert hp using 1
  rw [mul_assoc H, Real.sqrt_mul hH]
  ring
end
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathMaximum {K : Type u} {X : Type v} (E : K → X → Type w)
    (target : ∀ k x, E k x → X) (height : X → ℕ) :
    ∀ steps x, FiniteEventPath E target steps x → ℕ
  | [], x, _ => height x
  | _ :: steps, x, ⟨_, p⟩ => max (height x) (finiteEventPathMaximum E target height steps _ p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventTarget_memory_le {P Z : Type*} (t B : ℕ)
    (s : BoundedOrderedState P Z t B) (e : BoundedGhostEvent t B s) :
    (boundedGhostEventTarget t B s e).2.1.val ≤ s.2.1.val + e.1.val := by
  unfold boundedGhostEventTarget
  dsimp only
  split_ifs
  · change e.2.1.card + e.1.val ≤ s.2.1.val + e.1.val
    exact Nat.add_le_add_right (by simpa only [Fintype.card_fin] using card_le_univ e.2.1) _
  · exact Nat.le_add_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostJointEventTarget_memory_le {G : Type*} [Fintype G]
    {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (e : CoupledGhostEvent t B s) :
    productTotalMemory (coupledGhostJointEventTarget t B s e) ≤
      productTotalMemory s + ∑ g, (e g).1.val := by
  rw [productTotalMemory, productTotalMemory, ← sum_add_distrib]
  exact sum_le_sum fun g _ => boundedGhostEventTarget_memory_le (t g) B (s g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedBoundedEventTarget_memory_le {P : Type*} (n : P → ℕ)
    (Δ D : ℤ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) :
    (unrestrictedBoundedEventTarget n Δ D t B s e).2.1.val ≤ s.2.1.val + t := by
  unfold unrestrictedBoundedEventTarget
  dsimp only
  split_ifs
  · change (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1).1 ≤ _
    simp only [unrestrictedEdgeOutput, unrestrictedEdgeMemory_length]
    have hstore : e.1.card ≤ t := by simpa only [Fintype.card_fin] using card_le_univ e.1
    omega
  · exact Nat.le_add_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedJointEventTarget_memory_le {G : Type*} [Fintype G]
    {P : G → Type*} (n : ∀ g, P g → ℕ) (Δ D : G → ℤ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (e : UnrestrictedJointEvent n Δ D t B s) :
    productTotalMemory (unrestrictedJointEventTarget n Δ D t B s e) ≤
      productTotalMemory s + ∑ g, t g := by
  rw [productTotalMemory, productTotalMemory, ← sum_add_distrib]
  exact sum_le_sum fun g _ => unrestrictedBoundedEventTarget_memory_le
    (n g) (Δ g) (D g) (t g) B (s g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMemoryEdgeIndicator {J K : Type*} : Option (J ⊕ K) → ℕ
  | some (.inr _) => 1
  | _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMemoryEdgeCount {J K : Type*} (steps : List (Option (J ⊕ K))) : ℕ :=
  (steps.map fullMemoryEdgeIndicator).sum
section Full
variable {J K G : Type*} [Fintype G] {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEventTarget_memory_le (k : K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) s) :
    productTotalMemory (fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s e) ≤
      productTotalMemory s + ∑ g, (S k g)ᶜ.card := by
  rw [fullActiveEdgeEventTarget_total]
  have h := unrestrictedJointEventTarget_memory_le n
    (Δ k (productActiveMemorySplit (S k) B s).1 e.1)
    (D k (productActiveMemorySplit (S k) B s).1 e.1)
    (fun g => (S k g)ᶜ.card) B (productActiveMemorySplit (S k) B s).2 e.2
  rw [productActiveMemorySplit_total_memory] at h
  exact h
end Full
end
section
open Finset
open scoped Classical
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  {I X : G → Type*}
  [sharedInstance3 : ∀ g, DecidableEq (I g)]
  [sharedInstance4 : ∀ g, Fintype (X g)]
  (μ : ∀ g, X g → ℝ)
  (S : Finset (Sigma I))
include G sharedInstance1 I X sharedInstance3 sharedInstance4 μ S
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_components  (A : ∀ g, Finset (I g))
    (is : ∀ g, List (I g)) (gs : List G)
    (hS : ∀ g ∈ gs, ∀ i ∈ is g, (⟨g, i⟩ : Sigma I) ∈ S ↔ i ∈ A g)
    (f : (∀ g, I g → X g) → ℂ) :
    finiteCoordinateComponent (fun a : Sigma I => μ a.1) S (gs.sigma is)
        (finiteGroupFlattenFunction f) =
      finiteGroupFlattenFunction (finiteCoordinateCompose
        (fun g (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g) (A g) (is g) v) gs f) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change finiteCoordinateComponent _ S ((is g).map (Sigma.mk g) ++ gs.sigma is) _ = _
    rw [finite_coordinate_component_append,
      ih (fun h hh => hS h (List.mem_cons_of_mem _ hh)),
      finite_group_flatten_component μ g S (A g) (is g) (hS g (List.mem_cons_self))]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_finset_action  (A B : ∀ g, Finset (I g))
    (s : Finset G)
    (hS : ∀ g ∈ s, ∀ i ∈ B g, (⟨g, i⟩ : Sigma I) ∈ S ↔ i ∈ A g)
    (f : (∀ g, I g → X g) → ℂ) :
    finiteCoordinateComponent (fun a : Sigma I => μ a.1) S (s.sigma B).toList
        (finiteGroupFlattenFunction f) =
      finiteGroupFlattenFunction (finiteCoordinateFinsetAction
        (fun g (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g) (A g) (B g).toList v) s f) := by
  rw [← finite_coordinate_component_perm (fun a : Sigma I => μ a.1) S
    (finite_sigma_toList_perm s B) (finiteGroupFlattenFunction f)]
  exact finite_group_flatten_components μ S A (fun g => (B g).toList) s.toList
    (fun g hg i hi => hS g (mem_toList.mp hg) i (mem_toList.mp hi)) f
end
end
section
section Full
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedLedgerPath (steps : List (Option (J ⊕ K)))
    (s : FullMixedLedgerState n (M := M) B) :=
  FiniteEventPath (fun i (s : FullMixedLedgerState n (M := M) B) =>
    FullPermutationMixedEvent n S B A Δ D i s.2) (fullMixedLedgerTarget n S B A Δ D) steps s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerInducedPhase (steps : List (Option (J ⊕ K)))
    (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
      (g : Fin N) → Finset (P g))
    (phase : ∀ s, FullMixedLedgerPath n S B A Δ D steps s → ℂ) :
    ∀ x, FullPermutationMixedPath n S B A Δ D steps x → ℂ :=
  finiteInitialLedgerPhase (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (fullMixedLedgerUpdate n S B A Δ D)
    steps initial phase
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerPathAction (steps : List (Option (J ⊕ K)))
    (phase : ∀ s, FullMixedLedgerPath n S B A Δ D steps s → ℂ)
    (F : FullMixedLedgerState n (M := M) B → ℂ) : FullMixedLedgerState n (M := M) B → ℂ :=
  let _ : ∀ (i : Option (J ⊕ K)) x, Fintype (FullPermutationMixedEvent n S B A Δ D i x) :=
    fullPermutationMixedEventFintype n S B A Δ D
  finiteEventPathAction (fun i (s : FullMixedLedgerState n (M := M) B) =>
    FullPermutationMixedEvent n S B A Δ D i s.2) (fullMixedLedgerTarget n S B A Δ D)
    (fun i s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V i s.2) steps phase F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_path_action_eq (steps : List (Option (J ⊕ K)))
    (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
      (g : Fin N) → Finset (P g))
    (phase : ∀ s, FullMixedLedgerPath n S B A Δ D steps s → ℂ)
    (F : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ) :
    (fun x => fullMixedLedgerPathAction n S B A Δ D ω μ q ρ V steps phase
      (fun s => F s.2) (initial x, x)) =
    fullPermutationMixedPathAction n S B A Δ D ω μ q ρ V steps
      (fullMixedLedgerInducedPhase n S B A Δ D steps initial phase) F := by
  let _ : ∀ (i : Option (J ⊕ K)) x, Fintype (FullPermutationMixedEvent n S B A Δ D i x) :=
    fullPermutationMixedEventFintype n S B A Δ D
  exact finite_initial_ledger_path_action (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (fullMixedLedgerUpdate n S B A Δ D)
    steps initial (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) phase F
end Full
end
section
open Finset
section Full
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  [∀ g, DecidableEq (P g)] [∀ g, Fintype (P g)]
  (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)] {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_raw_visit_row (β : (g : Fin N) → P g → ℝ)
    (a : (g : Fin N) → P g → Bool) (hV : ∀ g, V g ≠ 0) (j : J)
    (F : GlobalBirthJointState (fun g p => ZMod (n g p)) → ℂ)
    (s : FullMixedLedgerState n (M := M) B) :
    globalBirthJointCutRawRow
      (fun g => GlobalBirthRawStep.visit (a := a g) (fun _ => 0) (β g)
        (1 - q j) (V g) ρ (hV g) B) B B F (fullMixedLedgerDecode n B s) =
    fullMixedLedgerRow n S B A Δ D edgePhase ω (fun g p => β g p / V g) q ρ V
      (some (.inl j)) (F ∘ fullMixedLedgerDecode n B) s := by
  have h := full_mixed_ghost_raw_visit_events n S B A Δ D ω β q ρ V j a hV F
    (fun g => (s.1 g, s.2 g))
  refine h.trans ?_
  unfold fullMixedLedgerRow finiteLocalPhasedRow
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _
    rfl
end Full
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_linear_exponential_profile_le_rpow {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (C D s : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      C * Real.exp (-c * L) + D * L * Real.exp (-d * L) ≤ L ^ (-s) := by
  have ht1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).const_mul C
  have ht2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 1) d hd).const_mul D
  have ht := ht1.add ht2
  have he : ∀ᶠ L : ℝ in atTop,
      C * (L ^ s * Real.exp (-c * L)) +
        D * (L ^ (s + 1) * Real.exp (-d * L)) ≤ 1 :=
    ht.eventually_le_const (by simp)
  filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with L hL hL0
  rw [Real.rpow_add hL0, Real.rpow_one] at hL
  rw [Real.rpow_neg hL0.le, ← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL0 s)).mpr
  nlinarith only [hL]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_coprime_relative_profile_bound {c L C : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hC : 0 ≤ C)
    {f m : ℕ} (hf : 0 < f) (hfL : (f : ℝ) ≤ Real.exp L)
    (hm : m ≠ 0) (hmL : (m : ℝ) ≤ Real.exp L) :
    2 * C * (Real.exp (c * L)) ^ (-(1 : ℝ) / 32) *
        (1 + Real.log (f : ℝ) / Real.log (Real.exp (c * L))) +
          (m.primeFactors.card : ℝ) / Real.exp (c * L) ≤
      (2 * C * (1 + 1 / c)) * Real.exp (-(c / 32) * L) +
        (1 / Real.log 2) * L * Real.exp (-c * L) := by
  have hf0 : (0 : ℝ) < f := by exact_mod_cast hf
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hflog : Real.log (f : ℝ) ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log hf0 hfL
  have hmlog : Real.log (m : ℝ) ≤ L := by
    simpa only [Real.log_exp] using Real.log_le_log hm0 hmL
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (m.primeFactors.card : ℝ) ≤ L / Real.log 2 :=
    (primeFactors_card_le_log_div_log_two (Nat.pos_of_ne_zero hm)).trans
      (div_le_div_of_nonneg_right hmlog hlog2.le)
  have hquot : Real.log (f : ℝ) / (c * L) ≤ 1 / c := by
    apply (div_le_iff₀ (mul_pos hc hL)).mpr
    calc
      Real.log (f : ℝ) ≤ L := hflog
      _ = (1 / c) * (c * L) := by field_simp
  rw [Real.log_exp, ← Real.exp_mul]
  have hexp : c * L * (-(1 : ℝ) / 32) = -(c / 32) * L := by ring
  rw [hexp]
  calc
    _ ≤ 2 * C * Real.exp (-(c / 32) * L) * (1 + 1 / c) +
        (L / Real.log 2) / Real.exp (c * L) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hquot) (by positivity)
      · exact div_le_div_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := by simp only [neg_mul, Real.exp_neg]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_band_coprime_relative_power_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ b t U V : ℝ, 0 ≤ b → 0 < t → 0 ≤ U → 0 ≤ V →
      ∀ m : ℕ, m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ p ∈ ((primeBand (Real.exp (c * L)) b).filter
          (fun p : ℕ => U < t * (p : ℝ) ∧ t * (p : ℝ) ≤ V)).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          (V / t) * L ^ (-B) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_coprime_relative_bound hZ
  have hlarge : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ Real.exp (c * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop 2
  filter_upwards [eventually_linear_exponential_profile_le_rpow
    (div_pos hc (by norm_num : (0 : ℝ) < 32)) hc
    (2 * C * (1 + 1 / c)) (1 / Real.log 2) B,
    hlarge, eventually_gt_atTop (0 : ℝ)] with L hdecay hlarge hL
  intro f hf hfL χ hχ b t U V hb ht hU hV m hm hmL
  apply (hbound f hf χ hχ (Real.exp (c * L)) b t U V hlarge hb ht hU hV m hm).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hV ht.le)
  exact (prime_coprime_relative_profile_bound hc hL hC.le hf hfL hm hmL).trans hdecay
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem stdAddChar_mul_eq_fourier {q : ℕ} [NeZero q] (n : ℤ) (k : ZMod q) :
    ZMod.stdAddChar ((n : ZMod q) * k) =
      fourier n (((k.val : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) := by
  have hcast : (n : ZMod q) * k = ((n * (k.val : ℤ) : ℤ) : ZMod q) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe, fourier_coe_apply]
  push_cast
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_stdAddChar_mul_eq_finiteFourierSum {q : ℕ} [NeZero q]
    (freq : Finset ℤ) (a : ℤ → ℂ) (k : ZMod q) :
    (∑ n ∈ freq, a n * ZMod.stdAddChar ((n : ZMod q) * k)) =
      finiteFourierSum freq a ((k.val : ℝ) / q) := by
  simp only [stdAddChar_mul_eq_fourier, finiteFourierSum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reducedResidues (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun a => a.Coprime q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reducedResidues_eq_unit_val_image (q : ℕ) [NeZero q] :
    reducedResidues q =
      (Finset.univ.filter (fun k : ZMod q => IsUnit k)).image ZMod.val := by
  classical
  ext a
  simp only [reducedResidues, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, hacop⟩
    exact ⟨(a : ZMod q), (ZMod.isUnit_iff_coprime a q).mpr hacop,
      ZMod.val_natCast_of_lt ha⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨ZMod.val_lt k, ?_⟩
    apply (ZMod.isUnit_iff_coprime k.val q).mp
    simpa only [ZMod.natCast_zmod_val] using hk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_unit_stdAddChar_energy_eq_reducedResidues {q : ℕ} [NeZero q]
    (freq : Finset ℤ) (a : ℤ → ℂ) :
    (∑ k ∈ Finset.univ.filter (fun k : ZMod q => IsUnit k),
      ‖∑ n ∈ freq, a n * ZMod.stdAddChar ((n : ZMod q) * k)‖ ^ 2) =
      ∑ k ∈ reducedResidues q, ‖finiteFourierSum freq a ((k : ℝ) / q)‖ ^ 2 := by
  classical
  rw [reducedResidues_eq_unit_val_image, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro k _
    rw [sum_stdAddChar_mul_eq_finiteFourierSum]
  · intro k _ l _ hkl
    exact ZMod.val_injective q hkl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reducedFractionSamples (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Q.sigma reducedResidues).image (fun v => (v.2, v.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_reducedFractionSamples {Q : Finset ℕ} {a q : ℕ} :
    (a, q) ∈ reducedFractionSamples Q ↔ q ∈ Q ∧ a ∈ reducedResidues q := by
  simp [reducedFractionSamples, Finset.mem_sigma, Prod.ext_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_reducedFractionSamples (Q : Finset ℕ) (F : ℕ × ℕ → ℝ) :
    (∑ v ∈ reducedFractionSamples Q, F v) =
      ∑ q ∈ Q, ∑ a ∈ reducedResidues q, F (a, q) := by
  rw [reducedFractionSamples, Finset.sum_image]
  · rw [Finset.sum_sigma]
  · rintro ⟨q, a⟩ _ ⟨r, b⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem additive_large_sieve_moduli (Q : Finset ℕ) {R N : ℝ} (hR : 1 ≤ R)
    (hQ0 : ∀ q ∈ Q, 0 < q) (hQR : ∀ q ∈ Q, (q : ℝ) ≤ R)
    (freq : Finset ℤ) (a : ℤ → ℂ) (hN : 0 ≤ N)
    (hfreq : ∀ n ∈ freq, |(n : ℝ)| ≤ N) :
    (∑ q ∈ Q, ∑ k ∈ reducedResidues q,
      ‖finiteFourierSum freq a ((k : ℝ) / q)‖ ^ 2) ≤
      (6 + 8 * Real.pi) * (N + R ^ 2) * ∑ n ∈ freq, ‖a n‖ ^ 2 := by
  rw [← sum_reducedFractionSamples Q (fun v => ‖finiteFourierSum freq a ((v.1 : ℝ) / v.2)‖ ^ 2)]
  apply additive_large_sieve_reduced_fractions_coarse _ hR _ freq a hN hfreq
  intro v hv
  obtain ⟨hq, hk⟩ := mem_reducedFractionSamples.mp hv
  have hk' : v.1 < v.2 ∧ v.1.Coprime v.2 := by
    simpa only [reducedResidues, Finset.mem_filter, Finset.mem_range] using hk
  exact ⟨hQ0 _ hq, hk'.1, hk'.2, hQR _ hq⟩
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_transform_dyadic_support
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (Q : ℕ)
    (hp : ∀ i p, p ∈ P i → 0 < p) {h : ℝ} (hh : 0 < h) (hh2 : h ≤ Real.log 2)
    (kept : Finset ℤ) {U : ℕ} (f : (∀ i, P i) → ℂ)
    (hf : ∀ x, f x ≠ 0 → U ≤ (∏ i, (x i).val : ℕ) ∧ (∏ i, (x i).val : ℕ) < 2 * U)
    (d : ∀ i, P i)
    (hd : finiteKernelTestTransform (finiteProductWeight (physicalLabelLaw V))
      (primeProductIdealKernel P V Q h kept) f d ≠ 0) :
    (U : ℝ) / 2 ≤ (∏ i, (d i).val : ℕ) ∧ ((∏ i, (d i).val : ℕ) : ℝ) ≤ 4 * U := by
  have hpos (x : ∀ i, P i) : (0 : ℝ) < (∏ i, (x i).val : ℕ) := by
    exact_mod_cast Finset.prod_pos (fun i _ => hp i (x i).val (x i).property)
  apply log_localized_kernel_transform_dyadic_support
    (fun x : ∀ i, P i => ((∏ i, (x i).val : ℕ) : ℝ))
    (fun x : ∀ i, P i => ((∏ i, (x i).val : ℕ) : ℝ))
    (finiteProductWeight (physicalLabelLaw V)) (primeProductIdealKernel P V Q h kept) f
    (fun d x hx => ⟨hpos d, hpos x,
      (prime_ideal_kernel_log_localized P V Q hh kept d x hx).le.trans hh2⟩) _ d hd
  intro x hx
  exact ⟨by exact_mod_cast (hf x hx).1, by exact_mod_cast (hf x hx).2.le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_minor_arc_dyadic_pairing (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ Q : ℕ, 0 < Q →
    ∀ {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J],
    ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I)
      (R : J → Finset ℕ) (W : J → ℝ) (j : J),
    (∀ k, 0 < V k) → (∀ k, 0 < W k) →
    (∀ k p, p ∈ P k → p.Prime ∧ Q < p) →
    (∀ k p, p ∈ R k → p.Prime ∧ Q < p) →
    (∀ k, ∑ p ∈ P k, 1 / (p : ℝ) = V k) →
    (∀ k, ∑ p ∈ R k, 1 / (p : ℝ) = W k) →
    ∀ a b a' b' : ℝ, P i = primeBand a b → R j = primeBand a' b' →
    2 ≤ a → 0 ≤ b → 2 ≤ a' → 0 ≤ b' →
    ∀ h ξ : ℝ, 0 < h → h ≤ Real.log 2 → 0 < ξ →
    (Q * Q - 1 : ℕ) * (((C₀ / V i) * a ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
    (Q * Q - 1 : ℕ) * (((C₀ / W j) * a' ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a')) / ξ) ≤ 1 →
    ∀ U T : ℕ, 0 < U → 0 < T →
    ∀ (f : (∀ k, P k) → ℂ) (g : (∀ k, R k) → ℂ),
    (∀ x, f x ≠ 0 → U ≤ (∏ k, (x k).val : ℕ) ∧ (∏ k, (x k).val : ℕ) < 2 * U) →
    (∀ y, g y ≠ 0 → T ≤ (∏ k, (y k).val : ℕ) ∧ (∏ k, (y k).val : ℕ) < 2 * T) →
    ∀ C D : ℝ, 0 ≤ C → 0 ≤ D →
    (∀ m : ℕ, (∑ x ∈ Finset.univ.filter (fun x : (∀ k, P k) => (∏ k, (x k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw V) x) ≤ C / (m : ℝ)) →
    (∀ m : ℕ, (∑ y ∈ Finset.univ.filter (fun y : (∀ k, R k) => (∏ k, (y k).val : ℕ) = m),
      finiteProductWeight (physicalLabelLaw W) y) ≤ D / (m : ℝ)) →
    ∀ r : ℕ, 0 < r → ∀ u : ℤ, (r : ℤ).gcd u = 1 →
    ∀ β : ℝ, |β| ≤ 1 / (r : ℝ) ^ 2 → ∀ ζ : ℝ,
    let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
    let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
    let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
    let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
    let phase := fun (x : ∀ k, P k) (y : ∀ k, R k) => Complex.exp (Complex.I *
      (ζ * Real.log (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ)) +
        2 * Real.pi * (((u : ℝ) / r + β) *
          (((∏ k, (x k).val : ℕ) : ℝ) * (∏ k, (y k).val : ℕ))) : ℝ))
    ‖∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) *
      ((phase x y - finiteTwoKernelAverage μ ν KA KB x y phase) * f x * g y)‖ ≤
      33 * Real.sqrt (6 * C * D * (1 + Real.log r) *
        (1 / (r : ℝ) + 1 / (U : ℝ) + 1 / (T : ℝ) + (r : ℝ) / ((U : ℝ) * T))) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  obtain ⟨C₀, hC₀, henergy⟩ := prime_product_ideal_kernel_energy.{u} hZ
  refine ⟨C₀, hC₀, ?_⟩
  intro Q hQ I J _ _ _ _ P V i R W j hV hW hP hR hVP hWR
    a b a' b' hPi hRj ha hb ha' hb' h ξ hh hh2 hξ hsmallP hsmallR
    U T hU hT f g hf hg C D hC hD hμatom hνatom r hr u hcop β hβ ζ
  let μ := finiteProductWeight (physicalLabelLaw (P := P) V)
  let ν := finiteProductWeight (physicalLabelLaw (P := R) W)
  let KA := primeProductIdealKernel P V Q h (primeProductRetainedCells P V h ξ)
  let KB := primeProductIdealKernel R W Q h (primeProductRetainedCells R W h ξ)
  have hμ (x : ∀ k, P k) : 0 ≤ μ x :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg V (fun k => (hV k).le) k (x k))
  have hν (y : ∀ k, R k) : 0 ≤ ν y :=
    Finset.prod_nonneg (fun k _ => physical_label_law_nonneg W (fun k => (hW k).le) k (y k))
  have hπ (x : ∀ k, P k) : 0 < (∏ k, (x k).val : ℕ) :=
    Finset.prod_pos (fun k _ => (hP k (x k).val (x k).property).1.pos)
  have hτ (y : ∀ k, R k) : 0 < (∏ k, (y k).val : ℕ) :=
    Finset.prod_pos (fun k _ => (hR k (y k).val (y k).property).1.pos)
  have hEA := henergy Q hQ P V i hV hP hVP a b hPi ha hb h ξ hh hξ
    (primeProductRetainedCells P V h ξ)
    (fun d hd => prime_product_retained_cell_mass P V h ξ hd) hsmallP f
  have hEB := henergy Q hQ R W j hW hR hWR a' b' hRj ha' hb' h ξ hh hξ
    (primeProductRetainedCells R W h ξ)
    (fun d hd => prime_product_retained_cell_mass R W h ξ hd) hsmallR g
  have hTf := prime_kernel_transform_dyadic_support P V Q
    (fun k p hp => (hP k p hp).1.pos) hh hh2 (primeProductRetainedCells P V h ξ) f hf
  have hTg := prime_kernel_transform_dyadic_support R W Q
    (fun k p hp => (hR k p hp).1.pos) hh hh2 (primeProductRetainedCells R W h ξ) g hg
  exact kernel_full_phase_dyadic_comparison
    (fun x : ∀ k, P k => ∏ k, (x k).val) (fun y : ∀ k, R k => ∏ k, (y k).val)
    hπ hτ U T hU hT μ ν hμ hν KA KB f g hf hg hTf hTg hEA hEB
    hC hD hμatom hνatom hr hcop hβ ζ
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (V : G → ℝ)
end
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_flatten_probe_tail {G : Type*} [Fintype G] [DecidableEq G]
    {I X : G → Type*} [∀ g, DecidableEq (I g)] [∀ g, Fintype (X g)]
    (μ : ∀ g, X g → ℝ) (A B : ∀ g, Finset (I g))
    (hAB : ∀ g, Disjoint (A g) (B g)) (s : Finset G)
    (f : (∀ g, I g → X g) → ℂ) :
    finiteGroupFlattenFunction
      (finiteCoordinateFinsetAction (fun g (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g)
        ∅ (B g).toList v) sᶜ
        (finiteCoordinateFinsetAction (fun g (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g)
          (A g) (A g ∪ B g).toList v) s f)) =
      finiteCoordinateComponent (fun a : Sigma I => μ a.1) (s.sigma A) (s.sigma A).toList
        (finiteCoordinateComponent (fun a : Sigma I => μ a.1) ∅ (univ.sigma B).toList
          (finiteGroupFlattenFunction f)) := by
  have hin := finite_group_flatten_finset_action μ (s.sigma A) A (fun g => A g ∪ B g) s
    (fun g hg i _ => by simp only [mem_sigma, hg, true_and]) f
  have hout := finite_group_flatten_finset_action μ ∅ (fun g => (∅ : Finset (I g))) B sᶜ
    (fun g _ i _ => by simp)
    (finiteCoordinateFinsetAction (fun g (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g)
      (A g) (A g ∪ B g).toList v) s f)
  rw [← hout, ← hin]
  have houter (v : (∀ a : Sigma I, X a.1) → ℂ) :
      finiteCoordinateComponent (fun a : Sigma I => μ a.1) ∅ (sᶜ.sigma B).toList v =
        finiteCoordinateComponent (fun a : Sigma I => μ a.1) (s.sigma A) (sᶜ.sigma B).toList v := by
    apply finite_coordinate_component_congr
    intro a ha
    have hnot : a ∉ s.sigma A := by
      intro h
      exact (mem_compl.mp (mem_sigma.mp (mem_toList.mp ha)).1) (mem_sigma.mp h).1
    simp [hnot]
  rw [houter, ← finite_coordinate_component_append]
  rw [finite_coordinate_component_perm (fun a : Sigma I => μ a.1) (s.sigma A)
    (finite_disjoint_toList_append_perm (sᶜ.sigma B) (s.sigma (fun g => A g ∪ B g))
      (finite_sigma_outside_inside_disjoint s A B))]
  rw [finite_sigma_outside_inside_union]
  exact (finite_probe_after_tail_component (fun a : Sigma I => μ a.1)
    (s.sigma A) (univ.sigma B) (finite_sigma_probe_tail_disjoint s A B hAB)
      (finiteGroupFlattenFunction f)).symm
end
section
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)] {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : (g : Fin N) → P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Full
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open Finset
open scoped Classical
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {I X : G → Type*}
  [sharedInstance4 : ∀ g, Fintype (I g)]
  [sharedInstance5 : ∀ g, DecidableEq (I g)]
  [sharedInstance6 : ∀ g, Fintype (X g)]
  (μ : ∀ g, X g → ℝ)
  (hμ : ∀ g x, 0 ≤ μ g x)
  (hmass : ∀ g, ∑ x, μ g x = 1)
  (A B : ∀ g, Finset (I g))
  (hAB : ∀ g, Disjoint (A g) (B g))
  (m ell : ℕ)
  (hm : 0 < m)
  (hA : ∀ g, (A g).card = m)
  (hB : ∀ g, (B g).card = ell)
  (s : Finset G)
  (f : (∀ g, I g → X g) → ℂ)
  (hf : ∀ g, finiteGroupSlotSymmetric g f)
include G sharedInstance1 sharedInstance2 I X sharedInstance4 sharedInstance5 sharedInstance6 μ hμ hmass A B hAB m ell hm hA hB s f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_flatten_probe_tail_energy  :
    finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
      (finiteCoordinateComponent (fun a : Sigma I => μ a.1) (s.sigma A) (s.sigma A).toList
        (finiteCoordinateComponent (fun a : Sigma I => μ a.1) ∅ (univ.sigma B).toList
          (finiteGroupFlattenFunction f))) ≤
      (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ s.card) *
        finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  have heq (v : (∀ g, I g → X g) → ℂ) :
      finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
        (finiteGroupFlattenFunction v) =
      finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) v := by
    convert finite_group_flatten_energy μ v using 1 <;> congr 1 <;> exact Subsingleton.elim _ _
  rw [← finite_group_flatten_probe_tail μ A B hAB s f, heq]
  exact finite_symmetric_probe_tensor_tail_energy μ hμ hmass A B hAB m ell hm hA hB s sᶜ f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_flatten_probe_tail_norm  :
    Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun a : Sigma I => μ a.1))
      (finiteCoordinateComponent (fun a : Sigma I => μ a.1) (s.sigma A) (s.sigma A).toList
        (finiteCoordinateComponent (fun a : Sigma I => μ a.1) ∅ (univ.sigma B).toList
          (finiteGroupFlattenFunction f)))) ≤
      Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ s.card) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f) := by
  have h := Real.sqrt_le_sqrt
    (finite_flatten_probe_tail_energy μ hμ hmass A B hAB m ell hm hA hB s f hf)
  rw [Real.sqrt_mul (by positivity)] at h
  exact h
end
end
end Bounty
section
open Finset ZMod
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_conj_apply_unit {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    conj (χ b) = χ b⁻¹ := by
  rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply]
  rcases hb with ⟨u, rfl⟩
  rw [Ring.inverse_unit, ZMod.inv_coe_unit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_parseval {q : ℕ} [NeZero q]
    (S : Finset (ZMod q)) (hS : ∀ k ∈ S, IsUnit k) (F : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ k ∈ S, F k * χ k‖ ^ 2) =
      (q.totient : ℝ) * ∑ k ∈ S, ‖F k‖ ^ 2 := by
  classical
  have hnorm (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hexpand (χ : DirichletCharacter ℂ q) :
      conj (∑ k ∈ S, F k * χ k) * (∑ k ∈ S, F k * χ k) =
        ∑ k ∈ S, ∑ l ∈ S, (conj (F k) * F l) * (χ k⁻¹ * χ l) := by
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    apply sum_congr rfl
    intro l hl
    rw [character_conj_apply_unit χ (hS k hk)]
    ring
  have hc :
      (∑ χ : DirichletCharacter ℂ q,
        conj (∑ k ∈ S, F k * χ k) * (∑ k ∈ S, F k * χ k)) =
        (q.totient : ℂ) * ∑ k ∈ S, conj (F k) * F k := by
    simp_rw [hexpand]
    rw [sum_comm]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [sum_comm]
    simp_rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hS k hk)]
    simp [hk, mul_comm]
  simp_rw [hnorm] at hc
  exact_mod_cast hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_inverse_parseval {q : ℕ} [NeZero q]
    (S : Finset (ZMod q)) (hS : ∀ k ∈ S, IsUnit k) (F : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ k ∈ S, F k * χ⁻¹ k‖ ^ 2) =
      (q.totient : ℝ) * ∑ k ∈ S, ‖F k‖ ^ 2 := by
  rw [← character_parseval S hS F]
  exact Fintype.sum_bijective _ inv_involutive.bijective _ _ (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem character_transform_additive_sum {q : ℕ} [NeZero q]
    {ι : Type*} (T : Finset ι) (a : ι → ℂ) (v : ι → ZMod q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    (∑ k ∈ univ.filter IsUnit,
      (∑ t ∈ T, a t * stdAddChar (v t * k)) * χ k) =
      gaussSum χ stdAddChar * ∑ t ∈ T, a t * χ⁻¹ (v t) := by
  classical
  have hfull :
      (∑ k ∈ univ.filter IsUnit,
        (∑ t ∈ T, a t * stdAddChar (v t * k)) * χ k) =
      ∑ k : ZMod q, (∑ t ∈ T, a t * stdAddChar (v t * k)) * χ k := by
    apply sum_subset (filter_subset _ _)
    intro k _ hk
    have hk' : ¬IsUnit k := by simpa only [mem_filter, mem_univ, true_and] using hk
    rw [MulChar.map_nonunit χ hk', mul_zero]
  rw [hfull]
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro t ht
  have hg := gaussSum_mulShift_of_isPrimitive stdAddChar hχ (v t)
  simp only [gaussSum, AddChar.mulShift_apply] at hg
  calc
    (∑ k : ZMod q, a t * stdAddChar (v t * k) * χ k) =
        a t * ∑ k : ZMod q, χ k * stdAddChar (v t * k) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = gaussSum χ stdAddChar * (a t * χ⁻¹ (v t)) := by
      rw [hg]
      simp only [gaussSum]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primitiveCharacters (q : ℕ) : Finset (DirichletCharacter ℂ q) := by
  classical
  exact univ.filter (fun χ => χ.IsPrimitive)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_character_sum_sq_le_additive {q : ℕ} [NeZero q]
    {ι : Type*} (T : Finset ι) (a : ι → ℂ) (v : ι → ZMod q) :
    (q : ℝ) / q.totient *
      (∑ χ ∈ primitiveCharacters q,
        ‖∑ t ∈ T, a t * χ (v t)‖ ^ 2) ≤
      ∑ k ∈ univ.filter IsUnit, ‖∑ t ∈ T, a t * stdAddChar (v t * k)‖ ^ 2 := by
  classical
  unfold primitiveCharacters
  let F : ZMod q → ℂ := fun k => ∑ t ∈ T, a t * stdAddChar (v t * k)
  have hid (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      ‖∑ k ∈ univ.filter IsUnit, F k * χ⁻¹ k‖ ^ 2 =
        (q : ℝ) * ‖∑ t ∈ T, a t * χ (v t)‖ ^ 2 := by
    have hi : χ⁻¹.IsPrimitive := by
      simpa only [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv] using hχ
    have ht := character_transform_additive_sum T a v hi
    simp only [inv_inv] at ht
    change ‖∑ k ∈ univ.filter IsUnit,
      (∑ t ∈ T, a t * stdAddChar (v t * k)) * χ⁻¹ k‖ ^ 2 = _
    rw [ht, norm_mul, mul_pow, primitive_gaussSum_norm_sq hi]
  have hle :
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ k ∈ univ.filter IsUnit, F k * χ⁻¹ k‖ ^ 2) ≤
      ∑ χ : DirichletCharacter ℂ q, ‖∑ k ∈ univ.filter IsUnit, F k * χ⁻¹ k‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun χ _ _ => sq_nonneg _)
  rw [character_inverse_parseval _ (fun k hk => (mem_filter.mp hk).2) F] at hle
  have heq :
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ k ∈ univ.filter IsUnit, F k * χ⁻¹ k‖ ^ 2) =
      (q : ℝ) * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        ‖∑ t ∈ T, a t * χ (v t)‖ ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro χ hχ
    exact hid χ (mem_filter.mp hχ).2
  rw [heq] at hle
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  rw [div_mul_eq_mul_div, div_le_iff₀ hφ]
  simpa only [F, mul_comm] using hle
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primitiveConductorNormTerm {Ω : Type*} (d f : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) : ℝ := by
  classical
  exact ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
    (fun ψ => ψ.IsPrimitive ∧ ψ ≠ 1),
    ‖∑ t ∈ T.filter (fun t => (value t).Coprime (d / f)),
      μ t * ψ (value t : ZMod f)‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smallPrimitiveConductorNormSum {Ω : Type*} (d R : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) : ℝ :=
  ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ R),
    primitiveConductorNormTerm d f T μ value
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def largePrimitiveConductorNormSum {Ω : Type*} (d R : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) : ℝ :=
  ∑ f ∈ d.divisors.filter (fun f => 1 < f ∧ R < f),
    primitiveConductorNormTerm d f T μ value
section
variable
  {Ω : Type*}
  (d R : ℕ)
  (T : Finset Ω)
  (μ : Ω → ℂ)
  (value : Ω → ℕ)
include Ω d R T μ value
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_conductor_norm_split  :
    typeIPrimitiveConductorNormSum d T μ value =
      smallPrimitiveConductorNormSum d R T μ value +
        largePrimitiveConductorNormSum d R T μ value := by
  classical
  have h := sum_filter_add_sum_filter_not (d.divisors.filter (fun f => 1 < f))
    (fun f => f ≤ R) (fun f => primitiveConductorNormTerm d f T μ value)
  simpa only [typeIPrimitiveConductorNormSum, smallPrimitiveConductorNormSum,
    largePrimitiveConductorNormSum, filter_filter, not_le,
    primitiveConductorNormTerm] using h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_primitive_conductor_norm_nonneg  :
    0 ≤ smallPrimitiveConductorNormSum d R T μ value := by
  unfold smallPrimitiveConductorNormSum primitiveConductorNormTerm
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_primitive_conductor_norm_nonneg  :
    0 ≤ largePrimitiveConductorNormSum d R T μ value := by
  unfold largePrimitiveConductorNormSum primitiveConductorNormTerm
  positivity
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSmallPrimitiveTypeIMass (c L q : ℝ) (r jStar N R : ℕ) : ℝ :=
  ∑ d ∈ oddSquarefreeModuli N,
    smallPrimitiveConductorNormSum d R (arithmeticProductWindow 1 (Real.exp L))
      (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
      (d.totient : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateLargePrimitiveTypeIMass (c L q : ℝ) (r jStar N R : ℕ) : ℝ :=
  ∑ d ∈ oddSquarefreeModuli N,
    largePrimitiveConductorNormSum d R (arithmeticProductWindow 1 (Real.exp L))
      (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u) /
      (d.totient : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_primitive_typeI_mass_split (c L q : ℝ) (r jStar N R : ℕ) :
    candidatePrimitiveTypeIMass c L q r jStar N =
      candidateSmallPrimitiveTypeIMass c L q r jStar N R +
        candidateLargePrimitiveTypeIMass c L q r jStar N R := by
  unfold candidatePrimitiveTypeIMass candidateSmallPrimitiveTypeIMass
    candidateLargePrimitiveTypeIMass
  simp_rw [primitive_conductor_norm_split (R := R), add_div]
  exact sum_add_distrib
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_primitive_mass_le (c L q : ℝ) (r jStar N R : ℕ)
    (B : ℕ → ℝ) (hB : ∀ f ∈ Icc 2 R, 0 ≤ B f) {D : ℝ}
    (hD : 1 ≤ D) (hND : (N : ℝ) ≤ D)
    (hbound : ∀ d ∈ (Icc 1 N).filter Squarefree,
      ∀ f ∈ d.divisors.filter (fun f => 1 < f ∧ f ≤ R),
      ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive → ψ ≠ 1 →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter
          (fun u => u.Coprime (d / f)),
          (candidateCoefficient c L q r jStar u : ℂ) * ψ (u : ZMod f)‖ ≤ B f) :
    candidateSmallPrimitiveTypeIMass c L q r jStar N R ≤
      ((2 * primeEulerProductUpperConstant) * Real.log (2 * D)) *
        ∑ f ∈ Icc 2 R, B f := by
  classical
  have h := small_primitive_conductor_mass_le N R
    (arithmeticProductWindow 1 (Real.exp L))
    (fun u => (candidateCoefficient c L q r jStar u : ℂ)) (fun u => u)
    B hB hD hND hbound
  apply le_trans _ h
  change (∑ d ∈ oddSquarefreeModuli N, _) ≤ _
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.1⟩
  · intro d _ _
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact small_primitive_conductor_norm_nonneg d R _ _ _
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shiftPrefixRectangle {α : Type*} (L : ℕ) (r : Finset α × Finset ℕ) :
    Finset α × Finset ℕ := (r.1, r.2.image (fun n => n + L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def dyadicPrefixLayer {α : Type*} (K d : ℕ)
    (M : Finset α) (κ : α → ℕ) : List (Finset α × Finset ℕ) := by
  classical
  exact match K, d with
  | 0, 0 => [(M.filter (fun m => 0 < κ m), {0})]
  | 0, _ + 1 => []
  | K + 1, 0 => [(M.filter (fun m => 2 ^ K ≤ κ m), range (2 ^ K))]
  | K + 1, d + 1 =>
      dyadicPrefixLayer K d (M.filter (fun m => κ m < 2 ^ K)) κ ++
        (dyadicPrefixLayer K d (M.filter (fun m => 2 ^ K ≤ κ m))
          (fun m => κ m - 2 ^ K)).map (shiftPrefixRectangle (2 ^ K))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrefixLayer_bounds {α : Type*} (K d : ℕ)
    (M : Finset α) (κ : α → ℕ) :
    ∀ r ∈ dyadicPrefixLayer K d M κ, r.1 ⊆ M ∧ r.2 ⊆ range (2 ^ K) := by
  classical
  induction K generalizing d M κ with
  | zero =>
    cases d with
    | zero => simp [dyadicPrefixLayer]
    | succ d => simp [dyadicPrefixLayer]
  | succ K ih =>
    cases d with
    | zero =>
      intro r hr
      simp only [dyadicPrefixLayer, List.mem_singleton] at hr
      subst r
      exact ⟨filter_subset _ _, range_mono (by simp only [pow_succ]; omega)⟩
    | succ d =>
      intro r hr
      simp only [dyadicPrefixLayer, List.mem_append, List.mem_map] at hr
      rcases hr with hl | ⟨r', hr', rfl⟩
      · obtain ⟨hm, hn⟩ := ih d _ κ r hl
        exact ⟨hm.trans (filter_subset _ _), hn.trans (range_mono (by simp only [pow_succ]; omega))⟩
      · obtain ⟨hm, hn⟩ := ih d _ (fun m => κ m - 2 ^ K) r' hr'
        refine ⟨hm.trans (filter_subset _ _), ?_⟩
        intro n hn'
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hn'
        have hk' := mem_range.mp (hn hk)
        simp only [mem_range, pow_succ]
        omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrefixLayer_pairwise {α : Type*} (K d : ℕ)
    (M : Finset α) (κ : α → ℕ) :
    (dyadicPrefixLayer K d M κ).Pairwise (fun r s =>
      Disjoint r.1 s.1 ∧ Disjoint r.2 s.2) := by
  classical
  induction K generalizing d M κ with
  | zero => cases d <;> simp [dyadicPrefixLayer]
  | succ K ih =>
    cases d with
    | zero => simp [dyadicPrefixLayer]
    | succ d =>
      rw [dyadicPrefixLayer, List.pairwise_append]
      refine ⟨ih d _ _, ?_, ?_⟩
      · rw [List.pairwise_map]
        apply (ih d _ _).imp
        intro r s hrs
        exact ⟨hrs.1, (Finset.disjoint_image (fun a b h => Nat.add_right_cancel h)).mpr hrs.2⟩
      · intro r hr s hs
        obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
        obtain ⟨hrM, hrN⟩ := dyadicPrefixLayer_bounds K d _ κ r hr
        obtain ⟨hsM, hsN⟩ := dyadicPrefixLayer_bounds K d _
          (fun m => κ m - 2 ^ K) s' hs'
        constructor
        · apply disjoint_left.mpr
          intro m hm hm'
          have h₁ := (mem_filter.mp (hrM hm)).2
          have h₂ := (mem_filter.mp (hsM hm')).2
          omega
        · apply disjoint_left.mpr
          intro n hn hn'
          have h₁ := mem_range.mp (hrN hn)
          obtain ⟨k, hk, hkn⟩ := mem_image.mp hn'
          omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prefixRectangleSum {α E : Type*} [AddCommMonoid E]
    (w : α → ℕ → E) (r : Finset α × Finset ℕ) : E :=
  ∑ m ∈ r.1, ∑ n ∈ r.2, w m n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def prefixLayerSum {α E : Type*} [AddCommMonoid E]
    (w : α → ℕ → E) (L : List (Finset α × Finset ℕ)) : E :=
  (L.map (prefixRectangleSum w)).sum
section
variable
  {α E : Type*}
  [sharedInstance1 : AddCommMonoid E]
  (w : α → ℕ → E)
include α E sharedInstance1 w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefixRectangleSum_shift  (L : ℕ) (r : Finset α × Finset ℕ) :
    prefixRectangleSum w (shiftPrefixRectangle L r) =
      prefixRectangleSum (fun m n => w m (n + L)) r := by
  unfold prefixRectangleSum shiftPrefixRectangle
  apply sum_congr rfl
  intro m hm
  exact sum_image (fun a _ b _ h => Nat.add_right_cancel h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefixLayerSum_append  (L R : List (Finset α × Finset ℕ)) :
    prefixLayerSum w (L ++ R) = prefixLayerSum w L + prefixLayerSum w R := by
  simp only [prefixLayerSum, List.map_append, List.sum_append]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefixLayerSum_shift  (N : ℕ) (L : List (Finset α × Finset ℕ)) :
    prefixLayerSum w (L.map (shiftPrefixRectangle N)) =
      prefixLayerSum (fun m n => w m (n + N)) L := by
  simp only [prefixLayerSum, List.map_map, Function.comp_def, prefixRectangleSum_shift]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefix_sum_split {α E : Type*} [AddCommMonoid E]
    (M : Finset α) (κ : α → ℕ) (L : ℕ) (w : α → ℕ → E) :
    (∑ m ∈ M, ∑ n ∈ range (κ m), w m n) =
      prefixRectangleSum w (M.filter (fun m => L ≤ κ m), range L) +
      (∑ m ∈ M.filter (fun m => κ m < L), ∑ n ∈ range (κ m), w m n) +
      (∑ m ∈ M.filter (fun m => L ≤ κ m),
        ∑ n ∈ range (κ m - L), w m (n + L)) := by
  classical
  have hpart := sum_filter_add_sum_filter_not M (fun m => κ m < L)
    (fun m => ∑ n ∈ range (κ m), w m n)
  simp only [not_lt] at hpart
  rw [← hpart]
  have hright : (∑ m ∈ M.filter (fun m => L ≤ κ m),
      ∑ n ∈ range (κ m), w m n) =
      prefixRectangleSum w (M.filter (fun m => L ≤ κ m), range L) +
      ∑ m ∈ M.filter (fun m => L ≤ κ m),
        ∑ n ∈ range (κ m - L), w m (n + L) := by
    rw [prefixRectangleSum, ← sum_add_distrib]
    apply sum_congr rfl
    intro m hm
    have hLm := (mem_filter.mp hm).2
    nth_rw 1 [← Nat.add_sub_of_le hLm]
    rw [sum_range_add]
    simp only [Nat.add_comm]
  rw [hright]
  ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrefixLayer_weighted_sum {α E : Type*} [AddCommMonoid E]
    (K : ℕ) (M : Finset α) (κ : α → ℕ)
    (hκ : ∀ m ∈ M, κ m ≤ 2 ^ K) (w : α → ℕ → E) :
    (∑ m ∈ M, ∑ n ∈ range (κ m), w m n) =
      ∑ d ∈ range (K + 1), prefixLayerSum w (dyadicPrefixLayer K d M κ) := by
  classical
  induction K generalizing M κ w with
  | zero =>
    simp only [zero_add, sum_range_one, dyadicPrefixLayer, prefixLayerSum,
      List.map_singleton, List.sum_singleton, prefixRectangleSum, sum_singleton]
    rw [sum_filter]
    apply sum_congr rfl
    intro m hm
    have h := hκ m hm
    simp only [pow_zero] at h
    by_cases hm' : 0 < κ m
    · have hk : κ m = 1 := by omega
      simp [hk]
    · have hk : κ m = 0 := by omega
      simp [hk]
  | succ K ih =>
    have hleft : ∀ m ∈ M.filter (fun m => κ m < 2 ^ K), κ m ≤ 2 ^ K := by
      intro m hm
      exact Nat.le_of_lt (mem_filter.mp hm).2
    have hright : ∀ m ∈ M.filter (fun m => 2 ^ K ≤ κ m), κ m - 2 ^ K ≤ 2 ^ K := by
      intro m hm
      have h := hκ m (mem_filter.mp hm).1
      simp only [pow_succ] at h
      omega
    rw [prefix_sum_split M κ (2 ^ K) w]
    rw [ih _ _ hleft w, ih _ _ hright (fun m n => w m (n + 2 ^ K))]
    conv_rhs => rw [sum_range_succ']
    simp only [dyadicPrefixLayer, prefixLayerSum_append, prefixLayerSum_shift]
    simp only [prefixLayerSum, List.map_singleton, List.sum_singleton]
    rw [sum_add_distrib]
    ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicPrefixLayer_eq_nil {α : Type*} (K d : ℕ)
    (M : Finset α) (κ : α → ℕ) (hd : K < d) :
    dyadicPrefixLayer K d M κ = [] := by
  classical
  induction K generalizing d M κ with
  | zero => cases d <;> simp_all [dyadicPrefixLayer]
  | succ K ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [dyadicPrefixLayer, ih d _ _ (by omega), List.map_nil, List.append_nil]
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_profile_exponential {c : ℝ} (hc : 0 < c) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      C * Real.exp (-(c / 32) * L) + D * L * Real.exp (-c * L) ≤
        Real.exp (-(c / 64) * L) := by
  have hsmall : 0 < c / 64 := div_pos hc (by norm_num)
  have hlarge : 0 < 63 * c / 64 := by positivity
  filter_upwards [eventually_linear_exponential_profile_le_rpow hsmall hlarge C D 0] with L hL
  simp only [neg_zero, Real.rpow_zero] at hL
  have hx : Real.exp (-(c / 64) * L) * Real.exp (-(c / 64) * L) =
      Real.exp (-(c / 32) * L) := by rw [← Real.exp_add]; congr 1; ring
  have hy : Real.exp (-(63 * c / 64) * L) * Real.exp (-(c / 64) * L) =
      Real.exp (-c * L) := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (C * Real.exp (-(c / 64) * L) +
        D * L * Real.exp (-(63 * c / 64) * L)) * Real.exp (-(c / 64) * L) := by
      rw [add_mul, mul_assoc C, mul_assoc (D * L), hx, hy]
    _ ≤ 1 * Real.exp (-(c / 64) * L) :=
      mul_le_mul_of_nonneg_right hL (Real.exp_nonneg _)
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_band_coprime_relative_exponential_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ b t U V : ℝ, 0 ≤ b → 0 < t → 0 ≤ U → 0 ≤ V →
      ∀ m : ℕ, m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ p ∈ ((primeBand (Real.exp (c * L)) b).filter
          (fun p : ℕ => U < t * (p : ℝ) ∧ t * (p : ℝ) ≤ V)).filter
            (fun p => p.Coprime m), χ (p : ZMod f)‖ ≤
          (V / t) * Real.exp (-(c / 64) * L) := by
  obtain ⟨C, hC, hbound⟩ := ordinary_prime_band_product_coprime_relative_bound hZ
  have hlarge : ∀ᶠ L : ℝ in atTop, (2 : ℝ) ≤ Real.exp (c * L) :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).eventually_ge_atTop 2
  filter_upwards [eventually_prime_profile_exponential hc
    (2 * C * (1 + 1 / c)) (1 / Real.log 2),
    hlarge, eventually_gt_atTop (0 : ℝ)] with L hdecay hlarge hL
  intro f hf hfL χ hχ b t U V hb ht hU hV m hm hmL
  apply (hbound f hf χ hχ (Real.exp (c * L)) b t U V hlarge hb ht hU hV m hm).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hV ht.le)
  exact (prime_coprime_relative_profile_bound hc hL hC.le hf hfL hm hmL).trans hdecay
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_free_window_complex_test_eq (P S : Finset ℕ)
    (a b W : ℕ → ℝ) (F : ℕ → ℂ) (X : ℝ)
    (hS : ∀ p ∈ S, p ∈ Nat.factoredNumbers P)
    (hb : ∀ n, b n ≠ 0 → n ≠ 0 ∧ Disjoint n.primeFactors P)
    (hprod : ∀ p ∈ S, ∀ n, b n ≠ 0 → W (p*n) = a p*b n)
    (hcovered : ∀ u ∈ arithmeticProductWindow 1 X, W u ≠ 0 →
      ∃ p ∈ S, ∃ n ∈ arithmeticProductWindow p X, b n ≠ 0 ∧ p*n = u) :
    (∑ p ∈ S, (a p : ℂ) * ∑ n ∈ arithmeticProductWindow p X, (b n : ℂ)*F (p*n)) =
      ∑ u ∈ arithmeticProductWindow 1 X, (W u : ℂ)*F u := by
  classical
  let T : Finset (Σ _p : ℕ, ℕ) :=
    S.sigma (fun p => (arithmeticProductWindow p X).filter (fun n => b n ≠ 0))
  let f : (Σ _p : ℕ, ℕ) → ℕ := fun z => z.1*z.2
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hbx := hb x.2 (mem_filter.mp hx'.2).2
    have hby := hb y.2 (mem_filter.mp hy'.2).2
    obtain ⟨hp, hn⟩ := supported_free_product_unique
      (hS x.1 hx'.1) hbx.1 hbx.2 (hS y.1 hy'.1) hby.1 hby.2 hxy
    exact Sigma.ext hp (heq_of_eq hn)
  have hsubset : T.image f ⊆ arithmeticProductWindow 1 X := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    have hz' := mem_sigma.mp hz
    have hwindow := (mem_filter.mp hz'.2).1
    have hp0 := Nat.ne_zero_of_mem_factoredNumbers (hS z.1 hz'.1)
    have hrange := (mem_arithmeticProductWindow_iff hp0 X).mp hwindow
    apply (mem_arithmeticProductWindow_iff one_ne_zero X).mpr
    simpa only [one_mul, f] using hrange
  calc
    _ = ∑ z ∈ T, (W (f z) : ℂ)*F (f z) := by
      dsimp only [T, f]
      rw [sum_sigma]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hbn : b n = 0
      · simp only [hbn, Complex.ofReal_zero, zero_mul, mul_zero, ne_eq, not_true_eq_false, if_false]
      · rw [if_pos hbn, hprod p hp n hbn, Complex.ofReal_mul]
        ring
    _ = ∑ u ∈ T.image f, (W u : ℂ)*F u := (sum_image (f := fun u => (W u : ℂ)*F u) hinj).symm
    _ = _ := by
      apply sum_subset hsubset
      intro u hu hnot
      have hWu : W u = 0 := by
        by_contra hWu
        obtain ⟨p, hp, n, hn, hbn, hpn⟩ := hcovered u hu hWu
        exact hnot (mem_image.mpr
          ⟨⟨p, n⟩, mem_sigma.mpr ⟨hp, mem_filter.mpr ⟨hn, hbn⟩⟩, hpn⟩)
      simp only [hWu, Complex.ofReal_zero, zero_mul]
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  (choices : I → Finset ℕ)
include I sharedInstance1 sharedInstance2 choices
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_complex_window_sum  (normalization : ℝ) (S : Finset ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ S, (orderedSlotWeight choices normalization n : ℂ) * F n) =
      ∑ x : ∀ i, choices i, if orderedSlotProduct choices x ∈ S then
        (1 / (normalization : ℂ)) * F (orderedSlotProduct choices x) else 0 := by
  classical
  simp only [orderedSlotWeight, Complex.ofReal_sum, apply_ite,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_zero, sum_mul]
  rw [sum_comm]
  apply sum_congr
  · ext x
    simp
  · intro x _
    simp only [ite_mul, zero_mul]
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_complex_test_split  (i : I) (F : ℕ → ℂ) :
    (∑ x : ∀ j, choices j, F (orderedSlotProduct choices x)) =
      ∑ p : choices i, ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
        F (p.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y) := by
  classical
  let f : choices i × (∀ j : {j : I // j ≠ i}, choices j.val) → ℂ := fun z =>
    F (z.1.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) z.2)
  calc
    _ = ∑ z, f z := by
      apply Fintype.sum_equiv (Equiv.piSplitAt i (fun j => choices j))
      intro x
      simp only [f, Equiv.piSplitAt_apply]
      rw [ordered_slot_product_split choices i x]
    _ = _ := Fintype.sum_prod_type f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_complex_window_split  (i : I) (normalization : ℝ) (S : Finset ℕ) (F : ℕ → ℂ) :
    (∑ n ∈ S, (orderedSlotWeight choices normalization n : ℂ) * F n) =
      ∑ p : choices i, ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
        if p.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y ∈ S then
          (1 / (normalization : ℂ)) *
            F (p.val * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y) else 0 := by
  rw [ordered_slot_complex_window_sum]
  exact ordered_slot_complex_test_split choices i
    (fun n => if n ∈ S then (1 / (normalization : ℂ)) * F n else 0)
end
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  {Y : Type*}
  [sharedInstance6 : Fintype Y]
  (μ : ∀ i, X i → ℝ)
  (hmass : ∀ i, ∑ v, μ i v = 1)
include I sharedInstance1 sharedInstance2 X sharedInstance4 Y sharedInstance6 μ hmass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_component_zero_left
    (U S : Finset I) (hS : S ⊆ U) (i : I) (hiS : i ∈ S)
    (K : (∀ i, X i) → Y → ℂ) (f : (∀ i, X i) → ℂ) (g : Y → ℂ)
    (hK : ∀ x y v, K (Function.update x i v) y = K x y) :
    cleanKernelPairing (finiteProductWeight μ) K
      (finiteCoordinateComponent μ S U.toList f) g = 0 := by
  have hzero := finite_probe_component_pairing_zero_left μ hmass U S hS i hiS f
    (fun x => ∑ y, K x y * g y) (by
      intro x v
      apply sum_congr rfl
      intro y _
      rw [hK])
  simpa only [cleanKernelPairing, mul_sum, mul_assoc] using hzero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_component_zero_right
    (V T : Finset I) (hT : T ⊆ V) (i : I) (hiT : i ∈ T)
    (w : Y → ℝ) (H : Y → (∀ i, X i) → ℂ) (f : Y → ℂ) (g : (∀ i, X i) → ℂ)
    (hH : ∀ x y v, H x (Function.update y i v) = H x y) :
    cleanKernelPairing w (fun x y => (finiteProductWeight μ y : ℂ) * H x y)
      f (finiteCoordinateComponent μ T V.toList g) = 0 := by
  unfold cleanKernelPairing
  apply sum_eq_zero
  intro x _
  have hzero : (∑ y, (finiteProductWeight μ y : ℂ) *
      (H x y * finiteCoordinateComponent μ T V.toList g y)) = 0 := by
    simpa using finite_probe_component_pairing_zero_right μ hmass V T hT i hiT g
      (fun y => (starRingEnd ℂ) (H x y)) (by
        intro y v
        rw [hH])
  calc
    _ = ((w x : ℂ) * (starRingEnd ℂ) (f x)) *
        ∑ y, (finiteProductWeight μ y : ℂ) *
          (H x y * finiteCoordinateComponent μ T V.toList g y) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ = 0 := by rw [hzero, mul_zero]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_components_zero_of_not_admissible
    {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (hmass : ∀ i, ∑ v, μ i v = 1)
    (U V S T A B : Finset I) (hS : S ⊆ U) (hT : T ⊆ V)
    (hA : A ⊆ U) (hB : B ⊆ V)
    (H : (∀ i, X i) → (∀ i, X i) → ℂ) (f g : (∀ i, X i) → ℂ)
    (hleft : ∀ i ∈ A, ∀ x y v, H (Function.update x i v) y = H x y)
    (hright : ∀ i ∈ B, ∀ x y v, H x (Function.update y i v) = H x y)
    (hnot : ¬(A ⊆ U \ S ∧ B ⊆ V \ T)) :
    cleanKernelPairing (finiteProductWeight μ)
      (fun x y => (finiteProductWeight μ y : ℂ) * H x y)
      (finiteCoordinateComponent μ S U.toList f)
      (finiteCoordinateComponent μ T V.toList g) = 0 := by
  by_cases hAS : A ⊆ U \ S
  · have hBT : ¬ B ⊆ V \ T := fun h => hnot ⟨hAS, h⟩
    obtain ⟨i, hiB, hi⟩ := not_subset.mp hBT
    have hiT : i ∈ T := by simpa [mem_sdiff, hB hiB] using hi
    exact clean_kernel_component_zero_right μ hmass V T hT i hiT
      (finiteProductWeight μ) H (finiteCoordinateComponent μ S U.toList f) g
      (hright i hiB)
  · obtain ⟨i, hiA, hi⟩ := not_subset.mp hAS
    have hiS : i ∈ S := by simpa [mem_sdiff, hA hiA] using hi
    apply clean_kernel_component_zero_left μ hmass U S hS i hiS
      (fun x y => (finiteProductWeight μ y : ℂ) * H x y) f
      (finiteCoordinateComponent μ T V.toList g)
    intro x y v
    rw [hleft i hiA]
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteCoordinateRestrict {I : Type*} {X : I → Type*}
    (s : Finset I) (x : ∀ i, X i) : ∀ i : s, X i.val := fun i => x i.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_restrict_update {I : Type*} [DecidableEq I] {X : I → Type*}
    (s : Finset I) (i : I) (hi : i ∉ s) (x : ∀ i, X i) (v : X i) :
    finiteCoordinateRestrict s (Function.update x i v) = finiteCoordinateRestrict s x := by
  funext j
  have hj : j.val ≠ i := fun he => hi (he ▸ j.property)
  exact Function.update_of_ne hj _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteSharedCompatible {I : Type*} {X : I → Type*}
    (s : Finset I) (x y : ∀ i, X i) : Prop := ∀ i ∈ s, x i = y i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteSharedDensity {I : Type*} {X : I → Type*}
    (μ : ∀ i, X i → ℝ) (s : Finset I) (x y : ∀ i, X i) : ℝ :=
  ∏ i ∈ s, if x i = y i then (μ i (y i))⁻¹ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteFreshMass {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    (μ : ∀ i, X i → ℝ) (s : Finset I) (y : ∀ i, X i) : ℝ :=
  ∏ i ∈ sᶜ, μ i (y i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_density_of_compatible {I : Type*} {X : I → Type*}
    (μ : ∀ i, X i → ℝ) (s : Finset I) (x y : ∀ i, X i)
    (hxy : finiteSharedCompatible s x y) :
    finiteSharedDensity μ s x y = (∏ i ∈ s, μ i (y i))⁻¹ := by
  unfold finiteSharedDensity
  simp only [← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro i hi
  rw [if_pos (hxy i hi)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_density_of_not_compatible {I : Type*} {X : I → Type*}
    (μ : ∀ i, X i → ℝ) (s : Finset I) (x y : ∀ i, X i)
    (hxy : ¬ finiteSharedCompatible s x y) : finiteSharedDensity μ s x y = 0 := by
  classical
  obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, x i ≠ y i := by
    simpa only [finiteSharedCompatible, not_forall, exists_prop] using hxy
  exact prod_eq_zero hi (if_neg hne)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_mul_shared_density {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (s : Finset I)
    (hμ : ∀ i ∈ s, ∀ v, μ i v ≠ 0) (x y : ∀ i, X i) :
    finiteProductWeight μ y * finiteSharedDensity μ s x y =
      if finiteSharedCompatible s x y then finiteFreshMass μ s y else 0 := by
  by_cases hxy : finiteSharedCompatible s x y
  · rw [if_pos hxy, finite_shared_density_of_compatible μ s x y hxy]
    have hp : (∏ i ∈ s, μ i (y i)) ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => hμ i hi _)
    have he := prod_mul_prod_compl s (fun i => μ i (y i))
    change (∏ i, μ i (y i)) * (∏ i ∈ s, μ i (y i))⁻¹ = ∏ i ∈ sᶜ, μ i (y i)
    rw [← he]
    field_simp
  · rw [if_neg hxy, finite_shared_density_of_not_compatible μ s x y hxy, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteAsymmetricKernel {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (shared A B : Finset I)
    (F : (∀ i : shared, X i.val) → (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (x y : ∀ i, X i) : ℂ :=
  if finiteSharedCompatible shared x y then
    (finiteFreshMass μ shared y : ℂ) *
      F (finiteCoordinateRestrict shared x) (finiteCoordinateRestrict A y) (finiteCoordinateRestrict B x)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteAsymmetricDensity {I : Type*} {X : I → Type*}
    (μ : ∀ i, X i → ℝ) (shared A B : Finset I)
    (F : (∀ i : shared, X i.val) → (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (x y : ∀ i, X i) : ℂ :=
  (finiteSharedDensity μ shared x y : ℂ) *
    F (finiteCoordinateRestrict shared x) (finiteCoordinateRestrict A y) (finiteCoordinateRestrict B x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_asymmetric_kernel_eq_density {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (μ : ∀ i, X i → ℝ) (shared A B : Finset I)
    (hμ : ∀ i ∈ shared, ∀ v, μ i v ≠ 0)
    (F : (∀ i : shared, X i.val) → (∀ i : A, X i.val) → (∀ i : B, X i.val) → ℂ)
    (x y : ∀ i, X i) :
    finiteAsymmetricKernel μ shared A B F x y =
      (finiteProductWeight μ y : ℂ) * finiteAsymmetricDensity μ shared A B F x y := by
  unfold finiteAsymmetricKernel finiteAsymmetricDensity
  rw [← mul_assoc, ← Complex.ofReal_mul, finite_product_weight_mul_shared_density μ shared hμ x y]
  split_ifs <;> simp only [Complex.ofReal_zero, zero_mul]
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeTuplePhase (ζ Θ : ℝ) (N : ℕ) : ℂ :=
  physicalPhase ζ N * physicalReturnPhase Θ (N : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_phase_eq_exp (ζ Θ : ℝ) (N : ℕ) :
    primeTuplePhase ζ Θ N =
      Complex.exp (Complex.I * (ζ * Real.log (N : ℝ) + 2 * Real.pi * Θ * N : ℝ)) := by
  unfold primeTuplePhase physicalPhase physicalReturnPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_phase_norm (ζ Θ : ℝ) (N : ℕ) :
    ‖primeTuplePhase ζ Θ N‖ = 1 := by
  rw [prime_tuple_phase_eq_exp, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_phase_shared_mul (ζ Θ : ℝ) (C N : ℕ)
    (hC : 0 < C) (hN : 0 < N) :
    primeTuplePhase ζ Θ (C * N) =
      physicalPhase ζ C * primeTuplePhase ζ (Θ * C) N := by
  rw [prime_tuple_phase_eq_exp, prime_tuple_phase_eq_exp, physicalPhase, ← Complex.exp_add]
  have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hC)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [Nat.cast_mul, Real.log_mul hCr hNr]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeAsymmetricValue {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (shared A B : Finset I)
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ) (ζ Θ : ℝ)
    (c : ∀ i : shared, P i.1) (a : ∀ i : A, P i.1) (b : ∀ i : B, P i.1) : ℂ :=
  finiteTwoKernelAverage
    (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1) (fun i => V i.1)))
    (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1) (fun i => V i.1)))
    (primeProductIdealKernel (fun i : A => P i.1) (fun i => V i.1) Q h keptA)
    (primeProductIdealKernel (fun i : B => P i.1) (fun i => V i.1) Q h keptB) a b
    (fun d e => primeTuplePhase ζ Θ
      ((∏ i : shared, (c i).val) * (∏ i : A, (d i).val) * (∏ i : B, (e i).val)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_asymmetric_value_eq_sum {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (shared A B : Finset I)
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ) (ζ Θ : ℝ)
    (c : ∀ i : shared, P i.1) (a : ∀ i : A, P i.1) (b : ∀ i : B, P i.1) :
    primeAsymmetricValue P V shared A B Q h keptA keptB ζ Θ c a b =
      ∑ d : ∀ i : A, P i.1, ∑ e : ∀ i : B, P i.1,
        ((finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1)
          (fun i => V i.1)) d : ℂ) *
          primeProductIdealKernel (fun i : A => P i.1) (fun i => V i.1) Q h keptA d a) *
        ((finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1)
          (fun i => V i.1)) e : ℂ) *
          primeProductIdealKernel (fun i : B => P i.1) (fun i => V i.1) Q h keptB e b) *
        primeTuplePhase ζ Θ
          ((∏ i : shared, (c i).val) * (∏ i : A, (d i).val) * (∏ i : B, (e i).val)) := rfl
end Bounty
end
section
open scoped Classical
namespace Bounty
section Fixed
variable {N : ℕ} {P : Fin N → Type*} (n : (g : Fin N) → P g → ℕ)
  {M : Fin N → ℕ} (B : ℕ) (active : (g : Fin N) → Fin (M g) → P g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fixedActiveRawExtension
    (F : FullMixedLedgerState n (M := M) B → ℂ)
    (s : GlobalBirthJointState (fun g p => ZMod (n g p))) : ℂ :=
  if h : ∀ g, (s g).2.1 ≤ B then
    F (fun g => (s g).1,
      fun g => (active g, ⟨⟨(s g).2.1, Nat.lt_succ_of_le (h g)⟩, (s g).2.2⟩))
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_active_raw_extension_decode
    (F : FullMixedLedgerState n (M := M) B → ℂ)
    (s : FullMixedLedgerState n (M := M) B) :
    fixedActiveRawExtension n B active F (fullMixedLedgerDecode n B s) =
      F (s.1, fun g => (active g, (s.2 g).2)) := by
  unfold fixedActiveRawExtension fullMixedLedgerDecode
  rw [dif_pos (fun g => boundedOrderedTupleToFinite_length_le (s.2 g).2)]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_active_raw_extension_self
    (F : FullMixedLedgerState n (M := M) B → ℂ)
    (s : FullMixedLedgerState n (M := M) B)
    (hactive : ∀ g, (s.2 g).1 = active g) :
    fixedActiveRawExtension n B active F (fullMixedLedgerDecode n B s) = F s := by
  rw [fixed_active_raw_extension_decode]
  congr 1
  apply Prod.ext
  · rfl
  · funext g
    exact Prod.ext (hactive g).symm rfl
end Fixed
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ)
  (H : (g : Fin N) → Finset ↥(P g))
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullGlobalEdgePhase (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullEdgeEvent C k x) : ℂ :=
  if hx : FullActiveInjective x then
    physicalFullEndpointPhase C k (physicalFullStateLabels C x hx) H (fun g => (x g).2)
      ω μ ρ V (Eq.mpr (congrArg (PhysicalFullEdgeEvent C k)
        (physical_full_state_encode_labels C x hx)) e)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_global_edge_phase_norm_le (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullEdgeEvent C k x) :
    ‖physicalFullGlobalEdgePhase C k H ω μ ρ V x e‖ ≤ 1 := by
  unfold physicalFullGlobalEdgePhase
  split_ifs
  · exact physical_full_endpoint_phase_norm_le _ _ _ _ _ _ _ _ _ _
  · simp only [norm_zero, zero_le_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_global_edge_phase_encode (L : PhysicalMarkLists P J ell)
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q)) :
    physicalFullGlobalEdgePhase C k H ω μ ρ V (physicalFullMemoryState C L q) e =
      physicalFullEndpointPhase C k L H q ω μ ρ V e := by
  unfold physicalFullGlobalEdgePhase
  rw [dif_pos (physical_full_state_injective C L q)]
  have ht (L' : PhysicalMarkLists P J ell) (hL : L' = L)
      (he : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L' q) =
        PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q)) :
      physicalFullEndpointPhase C k L' H q ω μ ρ V (Eq.mpr he e) =
        physicalFullEndpointPhase C k L H q ω μ ρ V e := by
    subst L'
    rfl
  exact ht _ (physical_full_state_labels_encode C L q) _
end Physical
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalTransitionPermutationEquiv {G : Type*} {J ell : ℕ}
    (C D : G → Finset (Fin J)) :
    PhysicalPermutations G J ell ≃ FullActiveSlotPermutations (fun _ : G => J + ell) where
  toFun σ g := ((physicalFullSlotIndex (D g)).trans (σ g)).trans (physicalFullSlotIndex (C g)).symm
  invFun τ g := ((physicalFullSlotIndex (D g)).symm.trans (τ g)).trans (physicalFullSlotIndex (C g))
  left_inv σ := by
    funext g
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  right_inv τ := by
    funext g
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_memory_transition_permute {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C D : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B)
    (σ : PhysicalPermutations G J ell) :
    physicalFullMemoryState D (physicalPermuteLabels σ L) q =
      fullActivePermutation (physicalTransitionPermutationEquiv C D σ) (physicalFullMemoryState C L q) := by
  funext g
  apply Prod.ext
  · funext i
    change L g (σ g (physicalFullSlotIndex (D g) i)) =
      L g (physicalFullSlotIndex (C g) ((physicalFullSlotIndex (C g)).symm
        (σ g (physicalFullSlotIndex (D g) i))))
    rw [Equiv.apply_symm_apply]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_transition_permutation_weight {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (C D : G → Finset (Fin J)) (σ : PhysicalPermutations G J ell) :
    (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ =
      fullActivePermutationWeight (fun _ : G => J + ell) (physicalTransitionPermutationEquiv C D σ) := by
  unfold fullActivePermutationWeight
  rw [Fintype.card_congr (physicalTransitionPermutationEquiv C D)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_transition_phase_reindex {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C D : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell)
    (q : ∀ g, BoundedOrderedTuple (Z g) B)
    (F : PhysicalPermutations G J ell →
      ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ : G => J + ell) B → ℂ) :
    (∑ σ : PhysicalPermutations G J ell,
      ((Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ : ℂ) *
        F σ (physicalFullMemoryState D (physicalPermuteLabels σ L) q)) =
    ∑ τ : FullActiveSlotPermutations (fun _ : G => J + ell),
      (fullActivePermutationWeight (fun _ : G => J + ell) τ : ℂ) *
        F ((physicalTransitionPermutationEquiv C D).symm τ)
          (fullActivePermutation τ (physicalFullMemoryState C L q)) := by
  calc
    _ = ∑ σ : PhysicalPermutations G J ell,
        (fullActivePermutationWeight (fun _ : G => J + ell) (physicalTransitionPermutationEquiv C D σ) : ℂ) *
          F σ (fullActivePermutation (physicalTransitionPermutationEquiv C D σ) (physicalFullMemoryState C L q)) := by
      apply sum_congr rfl
      intro σ _
      rw [physical_full_memory_transition_permute C D L q σ]
      have hw := congrArg Complex.ofReal (physical_full_transition_permutation_weight C D σ)
      simpa only [Complex.ofReal_inv] using congrArg
        (fun z : ℂ => z * F σ (fullActivePermutation (physicalTransitionPermutationEquiv C D σ)
          (physicalFullMemoryState C L q))) hw
    _ = _ := by
      simpa only [Equiv.symm_apply_apply] using
        (physicalTransitionPermutationEquiv C D).sum_comp
          (fun τ => (fullActivePermutationWeight (fun _ : G => J + ell) τ : ℂ) *
            F ((physicalTransitionPermutationEquiv C D).symm τ)
              (fullActivePermutation τ (physicalFullMemoryState C L q)))
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
  (C : G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_sum_real
    (F : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℝ) :
    (∑ L : PhysicalMarkLists P J ell, ∑ q : (g : G) → BoundedOrderedTuple (Z g) B,
      F (physicalFullMemoryState C L q)) =
    ∑ x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B,
      if FullActiveInjective x then F x else 0 := by
  rw [← Fintype.sum_prod_type (f := fun s : PhysicalMarkLists P J ell ×
    ((g : G) → BoundedOrderedTuple (Z g) B) => F (physicalFullMemoryState C s.1 s.2))]
  refine (Equiv.sum_comp (physicalFullStateEquiv (Z := Z) (B := B) C)
    (fun x => F x.val)).trans ?_
  rw [← Finset.sum_subtype (univ.filter FullActiveInjective) (by simp) F]
  exact sum_filter _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkMemoryEnergy
    (μ : (g : G) → ↥(P g) → ℝ) (ν : (g : G) → Z g → ℝ)
    (F : PhysicalMarkLists P J ell → ((g : G) → BoundedOrderedTuple (Z g) B) → ℂ) : ℝ :=
  ∑ L, ∑ q, (∏ g, (∏ i : PhysicalSlots J ell, μ g (L g i)) *
    boundedOrderedMemoryWeight (ν g) (q g)) * ‖F L q‖ ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_energy_eq
    (μ : (g : G) → ↥(P g) → ℝ) (ν : (g : G) → Z g → ℝ)
    (F : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ) :
    physicalMarkMemoryEnergy μ ν (fun L q => F (physicalFullMemoryState C L q)) =
    ∑ x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B,
      if FullActiveInjective x then productMemoryWeight μ ν x * ‖F x‖ ^ 2 else 0 := by
  have h := physical_full_state_sum_real C (fun x => productMemoryWeight μ ν x * ‖F x‖ ^ 2)
  simpa only [physicalMarkMemoryEnergy, physical_full_memory_state_weight] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_state_energy_le
    (μ : (g : G) → ↥(P g) → ℝ) (ν : (g : G) → Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (F : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ) :
    physicalMarkMemoryEnergy μ ν (fun L q => F (physicalFullMemoryState C L q)) ≤
      finiteWeightedEnergy (productMemoryWeight μ ν) F := by
  rw [physical_full_state_energy_eq C]
  unfold finiteWeightedEnergy
  apply sum_le_sum
  intro x _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (productMemoryWeight_nonneg μ ν hμ hν x) (sq_nonneg _)
end Physical
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem minor_arc_uniform_factor_le {L C D U V r κ t q B : ℝ}
    (hL : 512 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hparam : 2 * κ + t + 2 * B + 3 ≤ q)
    (hCb : C ≤ L ^ κ) (hDb : D ≤ L ^ κ)
    (hU : L ^ q ≤ U) (hV : L ^ q ≤ V) (hr : L ^ q ≤ r)
    (hrUV : r / (U * V) ≤ L ^ (-q)) (hlog : Real.log (U * V) ≤ L ^ t) :
    33 * Real.sqrt (6 * C * D * (1 + Real.log r) *
      (1 / r + 1 / U + 1 / V + r / (U * V))) ≤ L ^ (-B) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hp : 0 < L ^ q := Real.rpow_pos_of_pos hL0 q
  have hU0 := hp.trans_le hU
  have hV0 := hp.trans_le hV
  have hr0 := hp.trans_le hr
  have hsmall : L ^ (-q) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hrprod : r ≤ U * V := by
    have hb := (div_le_iff₀ (mul_pos hU0 hV0)).mp hrUV
    exact hb.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsmall (mul_pos hU0 hV0).le)
  have hlogr : Real.log r ≤ L ^ t := (Real.log_le_log hr0 hrprod).trans hlog
  apply minor_arc_factor_absorption (by linarith)
  have hb := minor_arc_dyad_coefficient_small (B := B + 1)
    (by linarith : 48 ≤ L) hC hD ht hq (by linarith)
    hCb hDb hU hV hr hrUV hlogr
  convert hb using 1
  congr 1
  ring
end Bounty
end
section
open Filter
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_product_lower {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (i : I) (hp : ∀ j p, p ∈ P j → 0 < p)
    {a b : ℝ} (hPi : P i = primeBand a b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : ∀ j, P j) : a < ((∏ j, (x j).val : ℕ) : ℝ) := by
  have hmem : (x i).val ∈ primeBand a b := hPi ▸ (x i).property
  have hband := (mem_primeBand_iff ha hb (x i).val).mp hmem
  have hle : (x i).val ≤ ∏ j, (x j).val :=
    Finset.single_le_prod' (f := fun j => (x j).val)
      (fun j _ => hp j (x j).val (x j).property) (Finset.mem_univ i)
  exact hband.2.1.trans_le (by exact_mod_cast hle)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_band_product_scale {c : ℝ} (hc : 0 < c) (q : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (P : I → Finset ℕ) (i : I), (∀ j p, p ∈ P j → 0 < p) →
      ∀ a b : ℝ, P i = primeBand a b → Real.exp (L ^ c) ≤ a → 0 ≤ b →
      ∀ x : (∀ j, P j), 2 * L ^ q ≤ ((∏ j, (x j).val : ℕ) : ℝ) := by
  filter_upwards [eventually_mul_rpow_le_exp_rpow q 2 hc] with L hL
  intro I _ _ P i hp a b hPi ha hb x
  exact hL.trans ((ha.trans_lt (prime_band_product_lower P i hp hPi
    ((Real.exp_pos _).le.trans ha) hb x)).le)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedMemoryCapEmbed {Z : Type*} {b B : ℕ} (h : b ≤ B)
    (q : BoundedOrderedTuple Z b) : BoundedOrderedTuple Z B :=
  ⟨⟨q.1.val, lt_of_lt_of_le q.1.isLt (Nat.add_le_add_right h 1)⟩, q.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedStateCapEmbed {P Z : Type*} {t b B : ℕ} (h : b ≤ B)
    (s : BoundedOrderedState P Z t b) : BoundedOrderedState P Z t B :=
  (s.1, boundedMemoryCapEmbed h s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def productStateCapEmbed {G : Type*} {P Z : G → Type*} {M : G → ℕ} {b B : ℕ}
    (h : b ≤ B) (x : ProductBoundedOrderedState P Z M b) :
    ProductBoundedOrderedState P Z M B :=
  fun g => boundedStateCapEmbed h (x g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedMemoryCapEmbed_injective {Z : Type*} {b B : ℕ} (h : b ≤ B) :
    Function.Injective (boundedMemoryCapEmbed (Z := Z) h) := by
  intro x y hxy
  rcases x with ⟨⟨k, hk⟩, x⟩
  rcases y with ⟨⟨l, hl⟩, y⟩
  have hkl : k = l := congrArg (fun q => q.1.val) hxy
  subst l
  have hvals : x = y := eq_of_heq (Sigma.mk.inj hxy).2
  subst y
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedStateCapEmbed_injective {P Z : Type*} {t b B : ℕ} (h : b ≤ B) :
    Function.Injective (boundedStateCapEmbed (P := P) (Z := Z) (t := t) h) := by
  intro x y hxy
  apply Prod.ext
  · exact congrArg (fun s : BoundedOrderedState P Z t B => s.1) hxy
  · apply boundedMemoryCapEmbed_injective h
    exact congrArg (fun s : BoundedOrderedState P Z t B => s.2) hxy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productStateCapEmbed_injective {G : Type*} {P Z : G → Type*} {M : G → ℕ}
    {b B : ℕ} (h : b ≤ B) :
    Function.Injective (productStateCapEmbed (P := P) (Z := Z) (M := M) h) := by
  intro x y hxy
  funext g
  exact boundedStateCapEmbed_injective h (congrFun hxy g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productStateCapEmbed_totalMemory {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {b B : ℕ} (h : b ≤ B)
    (x : ProductBoundedOrderedState P Z M b) :
    productTotalMemory (productStateCapEmbed h x) = productTotalMemory x := rfl
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventTarget_active {P Z : Type*} (t B : ℕ)
    (s : BoundedOrderedState P Z t B) (e : BoundedGhostEvent t B s) :
    (boundedGhostEventTarget t B s e).1 = s.1 := by
  unfold boundedGhostEventTarget
  dsimp only
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostJointEventTarget_active {G : Type*} {P Z : G → Type*}
    (M : G → ℕ) (B : ℕ) (s : ProductBoundedOrderedState P Z M B)
    (e : CoupledGhostEvent M B s) (g : G) :
    (coupledGhostJointEventTarget M B s e g).1 = (s g).1 :=
  boundedGhostEventTarget_active (M g) B (s g) (e g)
section
variable {J : Type uJ} {K : Type uK} {G : Type uG} {P : G → Type uP}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullMixedMemoryEventTarget_ghost_active (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullMixedMemoryEvent n S B A Δ D (.inl j) s) (g : G) :
    (fullMixedMemoryEventTarget n S B A Δ D (.inl j) s e g).1 = (s g).1 :=
  coupledGhostJointEventTarget_active M B s e.down g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullPermutationMixedEventTarget_ghost_active (j : J)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s) (g : G) :
    (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s e g).1 = (s g).1 :=
  fullMixedMemoryEventTarget_ghost_active n S B A Δ D j s e g
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathEquiv {K : Type uK} {X : Type uX} {Y : Type uY}
    (E : K → X → Type uE) (F : K → Y → Type uF)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (δ : ∀ k x, E k x ≃ F k (e x))
    (ht : ∀ k x a, e (t k x a) = u k (e x) (δ k x a)) :
    ∀ ks x, FiniteEventPath E t ks x ≃ FiniteEventPath F u ks (e x)
  | [], _ => Equiv.punitEquivPUnit
  | k :: ks, x => Equiv.sigmaCongr (δ k x) (fun a =>
      (finiteEventPathEquiv E F t u e δ ht ks (t k x a)).trans
        (Equiv.cast (congrArg (FiniteEventPath F u ks) (ht k x a))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_terminal_cast {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (ks : List K)
    {x y : X} (h : x = y) (p : FiniteEventPath E t ks x) :
    finiteEventPathTerminal E t ks y (cast (congrArg (FiniteEventPath E t ks) h) p) =
      finiteEventPathTerminal E t ks x p := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_weight_cast {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X)
    (w : ∀ k x, E k x → ℝ) (ks : List K)
    {x y : X} (h : x = y) (p : FiniteEventPath E t ks x) :
    finiteEventPathWeight E t w ks y (cast (congrArg (FiniteEventPath E t ks) h) p) =
      finiteEventPathWeight E t w ks x p := by
  cases h
  rfl
section
variable
  {K : Type uK}
  {X : Type uX}
  {Y : Type uY}
  (E : K → X → Type uE)
  (F : K → Y → Type uF)
  (t : ∀ k x, E k x → X)
  (u : ∀ k y, F k y → Y)
  (e : X → Y)
  (δ : ∀ k x, E k x ≃ F k (e x))
  (ht : ∀ k x a, e (t k x a) = u k (e x) (δ k x a))
include K X Y E F t u e δ ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_equiv_terminal
    (ks : List K) (x : X) (p : FiniteEventPath E t ks x) :
    finiteEventPathTerminal F u ks (e x) (finiteEventPathEquiv E F t u e δ ht ks x p) =
      e (finiteEventPathTerminal E t ks x p) := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change finiteEventPathTerminal F u ks _
      (cast (congrArg (FiniteEventPath F u ks) (ht k x a))
        (finiteEventPathEquiv E F t u e δ ht ks (t k x a) p)) = _
    rw [finite_event_path_terminal_cast F u ks (ht k x a)]
    exact ih _ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_equiv_weight
    (w : ∀ k x, E k x → ℝ) (v : ∀ k y, F k y → ℝ)
    (hw : ∀ k x a, v k (e x) (δ k x a) = w k x a)
    (ks : List K) (x : X) (p : FiniteEventPath E t ks x) :
    finiteEventPathWeight F u v ks (e x) (finiteEventPathEquiv E F t u e δ ht ks x p) =
      finiteEventPathWeight E t w ks x p := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    change v k (e x) (δ k x a) * finiteEventPathWeight F u v ks _
      (cast (congrArg (FiniteEventPath F u ks) (ht k x a))
        (finiteEventPathEquiv E F t u e δ ht ks (t k x a) p)) = _
    rw [hw, finite_event_path_weight_cast F u v ks (ht k x a), ih]
    rfl
end
end Bounty
end
section
open Finset
namespace Bounty
section
variable {K X O : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (observe : ∀ k x, E k x → O)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteObservationLedgerUpdate (k : K) (record : List O) (x : X) (e : E k x) : List O :=
  record ++ [observe k x e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathObservations : ∀ ks x, FiniteEventPath E target ks x → List O
  | [], _, _ => []
  | k :: ks, x, ⟨e, p⟩ =>
      observe k x e :: finiteEventPathObservations ks (target k x e) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_observations_length (ks : List K) (x : X)
    (p : FiniteEventPath E target ks x) :
    (finiteEventPathObservations E target observe ks x p).length = ks.length := by
  induction ks generalizing x with
  | nil => rfl
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    exact congrArg Nat.succ (ih (target k x e) p)
variable [∀ k x, Fintype (E k x)]
end
end Bounty
end
section
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_test_ne_zero {X : Type*} (π : X → ℕ) (f : X → ℂ)
    {j : ℕ} {x : X} (hx : finiteDyadicTest π j f x ≠ 0) : f x ≠ 0 := by
  unfold finiteDyadicTest at hx
  split_ifs at hx
  · exact hx
  · exact (hx rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_endpoint_scales {X : Type*} (π : X → ℕ) (f : X → ℂ)
    (hπ : ∀ x, 0 < π x) {M H : ℝ}
    (hmin : ∀ x, f x ≠ 0 → 2 * M ≤ (π x : ℝ))
    (hmax : ∀ x, Real.log (π x) ≤ H) {j : ℕ}
    (hj : ∃ x, finiteDyadicTest π j f x ≠ 0) :
    M ≤ (2 ^ j : ℕ) ∧ Real.log (2 ^ j : ℕ) ≤ H := by
  obtain ⟨x, hx⟩ := hj
  have hfx := finite_dyadic_test_ne_zero π f hx
  have hb := finite_dyadic_test_range π f (fun x _ => hπ x) j x hx
  constructor
  · have hu : (π x : ℝ) < 2 * (2 ^ j : ℕ) := by exact_mod_cast hb.2
    linarith [hmin x hfx]
  · exact (Real.log_le_log (by positivity) (by exact_mod_cast hb.1)).trans (hmax x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_dyadic_card_polynomial {X : Type*} [Fintype X]
    (π : X → ℕ) (hπ : ∀ x, 0 < π x) {L s : ℝ} (hL : 4 ≤ L) (hs : 0 ≤ s)
    (hmax : ∀ x, Real.log (π x) ≤ L ^ s) :
    ((finiteDyadicIndices π).card : ℝ) ≤ L ^ (s + 1) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hp1 : 1 ≤ L ^ s := Real.one_le_rpow hL1 hs
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbound := finite_dyadic_indices_card_le π hπ (Real.rpow_pos_of_pos hL0 s).le hmax
  have hdiv : L ^ s / Real.log 2 ≤ 2 * L ^ s := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    nlinarith [mul_nonneg (Real.rpow_pos_of_pos hL0 s).le (sub_nonneg.mpr hlog2)]
  calc
    _ ≤ L ^ s / Real.log 2 + 1 := hbound
    _ ≤ 3 * L ^ s := by linarith
    _ ≤ L * L ^ s := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = L ^ (s + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_log_product_polynomial {U V L s : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 2 ≤ L)
    (hlogU : Real.log U ≤ L ^ s) (hlogV : Real.log V ≤ L ^ s) :
    Real.log (U * V) ≤ L ^ (s + 1) := by
  have hL0 : 0 < L := by linarith
  rw [Real.log_mul hU.ne' hV.ne', Real.rpow_add hL0, Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_right hL (Real.rpow_pos_of_pos hL0 s).le
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polynomial_width_le_log_two {L w : ℝ} (hL : 4 ≤ L) (hw : 1 ≤ w) :
    L ^ (-w) ≤ Real.log 2 := by
  have hL0 : 0 < L := by linarith
  calc
    _ ≤ L ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / L := by rw [Real.rpow_neg_one, one_div]
    _ ≤ (1 : ℝ) / 4 := one_div_le_one_div_of_le (by norm_num) hL
    _ ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_upper_log_cell_cards_polynomial
    {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (q : Y → ℝ)
    {L s w : ℝ} (hL : 4 ≤ L) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ L ^ s) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ L ^ s) :
    (((finiteOccupiedCells (fun x => upperLogCell (L ^ (-w)) (p x))).card +
      (finiteOccupiedCells (fun y => upperLogCell (L ^ (-w)) (q y))).card : ℕ) : ℝ) ≤
      L ^ (s + w + 2) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hh : 0 < L ^ (-w) := Real.rpow_pos_of_pos hL0 _
  have hP := upper_log_occupied_cells_card_real_le p hh (by positivity : 0 ≤ L ^ s) hp
  have hQ := upper_log_occupied_cells_card_real_le q hh (by positivity : 0 ≤ L ^ s) hq
  have he : (L ^ s - 0) / L ^ (-w) = L ^ (s + w) := by
    rw [sub_zero, ← Real.rpow_sub hL0]
    congr 1
    ring
  rw [he] at hP hQ
  have hp1 : 1 ≤ L ^ (s + w) := Real.one_le_rpow hL1 (by linarith)
  have hsq : (6 : ℝ) ≤ L ^ (2 : ℕ) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hsq (Real.rpow_pos_of_pos hL0 (s + w)).le
  push_cast
  calc
    _ ≤ 2 * L ^ (s + w) + 4 := by linarith
    _ ≤ 6 * L ^ (s + w) := by linarith
    _ ≤ L ^ (2 : ℕ) * L ^ (s + w) := hm
    _ = L ^ (s + w) * L ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    _ = L ^ (s + w + 2) := (Real.rpow_add hL0 _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_pairing_reorder {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → ℂ) (g : Y → ℂ) (K : X → Y → ℂ) :
    (∑ x, ∑ y, ((μ x * ν y : ℝ) : ℂ) * (K x y * f x * g y)) =
      ∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K x y := by
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  push_cast
  ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dyadicNatBucket (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  S.filter (fun n => n.log2 = k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dyadicNatIndices (S : Finset ℕ) : Finset ℕ := S.image Nat.log2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_dyadicNatBucket (S : Finset ℕ) (k n : ℕ) :
    n ∈ dyadicNatBucket S k ↔ n ∈ S ∧ n.log2 = k := by
  exact mem_filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_subset (S : Finset ℕ) (k : ℕ) :
    dyadicNatBucket S k ⊆ S := filter_subset _ _
section
variable
  (S : Finset ℕ)
  (hS : ∀ n ∈ S, 0 < n)
  {k n : ℕ}
  (hn : n ∈ dyadicNatBucket S k)
include S hS k n hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_bounds  :
    2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  obtain ⟨hnS, hnk⟩ := (mem_dyadicNatBucket S k n).mp hn
  exact (Nat.log2_eq_iff (hS n hnS).ne').mp hnk
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_upper_scale  :
    n ≤ 2 ^ (k + 1) ∧ 2 ^ (k + 1) ≤ 2 * n := by
  obtain ⟨hlow, hupp⟩ := dyadicNatBucket_bounds S hS hn
  constructor
  · exact hupp.le
  · rw [pow_succ]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_upper_scale_real  :
    (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * (n : ℝ) := by
  exact_mod_cast dyadicNatBucket_upper_scale S hS hn
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_eq_filter_interval (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (k : ℕ) :
    dyadicNatBucket S k = S.filter (fun n => 2 ^ k ≤ n ∧ n < 2 ^ (k + 1)) := by
  ext n
  simp only [mem_dyadicNatBucket, mem_filter]
  exact and_congr_right (fun hn => Nat.log2_eq_iff (hS n hn).ne')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatBucket_nonempty_iff (S : Finset ℕ) (k : ℕ) :
    (dyadicNatBucket S k).Nonempty ↔ k ∈ dyadicNatIndices S := by
  simp only [Finset.Nonempty, mem_dyadicNatBucket, dyadicNatIndices, mem_image]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_dyadicNatBuckets {E : Type*} [AddCommMonoid E]
    (S : Finset ℕ) (w : ℕ → E) :
    (∑ k ∈ dyadicNatIndices S, ∑ n ∈ dyadicNatBucket S k, w n) = ∑ n ∈ S, w n := by
  exact sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem Nat.log2 hn) w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatIndices_subset_range (S : Finset ℕ) (N : ℕ)
    (hN : ∀ n ∈ S, n ≤ N) :
    dyadicNatIndices S ⊆ range (N.log2 + 1) := by
  intro k hk
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
  apply mem_range.mpr
  have h := Nat.log_mono_right (b := 2) (hN n hn)
  simpa only [← Nat.log2_eq_log_two] using Nat.lt_succ_of_le h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatIndices_card_le (S : Finset ℕ) (N : ℕ)
    (hN : ∀ n ∈ S, n ≤ N) : (dyadicNatIndices S).card ≤ N.log2 + 1 := by
  simpa only [card_range] using card_le_card (dyadicNatIndices_subset_range S N hN)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_log_count_le_log (N : ℕ) :
    (N.log2 + 1 : ℝ) ≤ Real.log N / Real.log 2 + 1 := by
  have h := Real.log2_le_logb N
  simp only [Real.logb] at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadicNatIndices_card_le_log (S : Finset ℕ) (N : ℕ)
    (hN : ∀ n ∈ S, n ≤ N) :
    ((dyadicNatIndices S).card : ℝ) ≤ Real.log N / Real.log 2 + 1 := by
  have h : ((dyadicNatIndices S).card : ℝ) ≤ N.log2 + 1 := by
    exact_mod_cast dyadicNatIndices_card_le S N hN
  exact h.trans (dyadic_log_count_le_log N)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_dyadicNatBuckets_bilinear {E : Type*} [AddCommMonoid E]
    (S T : Finset ℕ) (w : ℕ → ℕ → E) :
    (∑ i ∈ dyadicNatIndices S, ∑ j ∈ dyadicNatIndices T,
      ∑ m ∈ dyadicNatBucket S i, ∑ n ∈ dyadicNatBucket T j, w m n) =
      ∑ m ∈ S, ∑ n ∈ T, w m n := by
  rw [← sum_dyadicNatBuckets S (fun m => ∑ n ∈ T, w m n)]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  exact sum_dyadicNatBuckets T (w m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_log_count_le_linear_of_le_exp {L : ℝ}
    (hL : 1 ≤ L) (h16 : Real.log 16 ≤ L) (N : ℕ)
    (hN : (N : ℝ) ≤ 16 * Real.exp L) :
    (N.log2 + 1 : ℝ) ≤ (2 / Real.log 2 + 1) * L := by
  have hlog : Real.log N ≤ 2 * L := by
    by_cases hn : N = 0
    · simp only [hn, Nat.cast_zero, Real.log_zero]
      linarith
    · have h := Real.log_le_log
        (show (0 : ℝ) < N from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hN
      rw [Real.log_mul (by norm_num) (Real.exp_pos L).ne', Real.log_exp] at h
      linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    (N.log2 + 1 : ℝ) ≤ Real.log N / Real.log 2 + 1 := dyadic_log_count_le_log N
    _ ≤ 2 * L / Real.log 2 + 1 :=
      (add_le_add) (div_le_div_of_nonneg_right hlog htwo.le) le_rfl
    _ ≤ 2 * L / Real.log 2 + L := add_le_add le_rfl hL
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadic_log_count_le_linear :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℕ, (N : ℝ) ≤ 16 * Real.exp L →
      (N.log2 + 1 : ℝ) ≤ (2 / Real.log 2 + 1) * L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 16)] with L hL h16
  exact dyadic_log_count_le_linear_of_le_exp hL h16
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_dyadicNatIndices_card_le_linear :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (S : Finset ℕ),
      (N : ℝ) ≤ 16 * Real.exp L → (∀ n ∈ S, n ≤ N) →
      ((dyadicNatIndices S).card : ℝ) ≤ (2 / Real.log 2 + 1) * L := by
  filter_upwards [eventually_dyadic_log_count_le_linear] with L hL
  intro N S hN hS
  have hcard : ((dyadicNatIndices S).card : ℝ) ≤ N.log2 + 1 := by
    exact_mod_cast dyadicNatIndices_card_le S N hS
  exact hcard.trans (hL N hN)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_not_dvd_primePoolPart {P : Finset ℕ} {p u : ℕ}
    (hp : p.Prime) (hpP : p ∉ P) : ¬ p ∣ primePoolPart P u := by
  intro h
  exact hpP (Nat.primeFactors_subset_of_mem_factoredNumbers
    (primePoolPart_mem_factoredNumbers P u)
    (hp.mem_primeFactors h (primePoolPart_ne_zero P u)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_dvd_primePoolFreePart_iff {P : Finset ℕ} {p u : ℕ}
    (hp : p.Prime) (hpP : p ∉ P) :
    p ∣ primePoolFreePart P u ↔ p ∣ u := by
  conv_rhs => rw [← primePoolPart_mul_primePoolFreePart P u]
  rw [hp.dvd_mul]
  exact (or_iff_right (prime_not_dvd_primePoolPart hp hpP)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_prime_of_not_mem {P : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∉ P) : primePoolPart P p = 1 := by
  apply primePoolPart_eq_one_of_disjoint (Q := {p})
  · simpa using hpP
  · apply Nat.mem_factoredNumbers_of_primeFactors_subset hp.ne_zero
    rw [hp.primeFactors]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primePoolPart_div_prime_of_not_mem {P : Finset ℕ} {p u : ℕ}
    (hp : p.Prime) (hpP : p ∉ P) (hu : u ≠ 0) (hpu : p ∣ u) :
    primePoolPart P (u / p) = primePoolPart P u := by
  have hmul : p * (u / p) = u := Nat.mul_div_cancel' hpu
  have hquot : u / p ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hu hmul.symm
  calc
    primePoolPart P (u / p) = primePoolPart P p * primePoolPart P (u / p) := by
      rw [primePoolPart_prime_of_not_mem hp hpP, one_mul]
    _ = primePoolPart P (p * (u / p)) := (primePoolPart_mul P hp.ne_zero hquot).symm
    _ = primePoolPart P u := congrArg (primePoolPart P) hmul
end Bounty
end
end
