import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.IncompleteKloosterman
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.SmoothPoisson
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanTypeI
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanCombine

open Finset BigOperators MeasureTheory
open scoped FourierTransform

namespace SwitchSqrt

/-- Integrability of a finite sum of complex-valued functions on R. -/
private lemma integrable_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : Integrable (fun ξ => ∑ i ∈ s, f i ξ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun ξ => ∑ i ∈ insert a t, f i ξ) = fun ξ => f a ξ + ∑ i ∈ t, f i ξ := by
      ext ξ; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- Integral of a finite sum of integrable complex-valued functions on R. -/
private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ ξ : ℝ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ : ℝ, f i ξ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := integrable_finset_sum_c t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h3 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, h3]

/-- Additive character at half-integers: e(n / 2) = (-1)^n. -/
private lemma eC_half_nat (n : ℕ) : eC ((n : ℝ) / 2) = (-1 : ℂ) ^ n := by
  induction n with
  | zero => simp [eC_zero]
  | succ n ih =>
    have hadd : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
    have hhalf : eC (1 / 2 : ℝ) = -1 := by
      unfold eC
      have harg : (((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    rw [hadd, eC_add, ih, hhalf, pow_succ]

/-- Exact separation of the parity indicator Odd(|q1 - q2| / kabs) for q1 = q2 = b0 (mod kabs). -/
private lemma odd_indicator_split {kabs b₀ q₁ q₂ : ℕ} (hk : 1 ≤ kabs)
    (hq₁ : q₁ % kabs = b₀) (hq₂ : q₂ % kabs = b₀) :
    (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / kabs) then (1 : ℂ) else 0) =
      (1 / 2 : ℂ) * (1 - eC (-(b₀ : ℝ) / (2 * (kabs : ℝ))) *
        eC ((1 / (2 * (kabs : ℝ))) * (q₁ : ℝ)) * (-1 : ℂ) ^ (q₂ / kabs)) := by
  set r₁ := q₁ / kabs
  set r₂ := q₂ / kabs
  have hq1_eq : q₁ = kabs * r₁ + b₀ := by rw [← hq₁]; exact (Nat.div_add_mod q₁ kabs).symm
  have hq2_eq : q₂ = kabs * r₂ + b₀ := by rw [← hq₂]; exact (Nat.div_add_mod q₂ kabs).symm
  have hdiff_eq : (q₁ : ℤ) - (q₂ : ℤ) = (kabs : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) := by
    have h1 : (q₁ : ℤ) = (kabs : ℤ) * (r₁ : ℤ) + (b₀ : ℤ) := by exact_mod_cast hq1_eq
    have h2 : (q₂ : ℤ) = (kabs : ℤ) * (r₂ : ℤ) + (b₀ : ℤ) := by exact_mod_cast hq2_eq
    linarith
  have hdiv_eq : Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / kabs = Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ)) := by
    rw [hdiff_eq, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ (by omega)]
  have hodd_iff : Odd (Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ))) ↔ Odd (r₁ + r₂) := by
    rw [Nat.odd_iff, Nat.odd_iff]
    by_cases hle : r₂ ≤ r₁
    · have habs : Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ)) = r₁ - r₂ := by omega
      rw [habs]; omega
    · have habs : Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ)) = r₂ - r₁ := by omega
      rw [habs]; omega
  have heC_r1 : eC (-(b₀ : ℝ) / (2 * (kabs : ℝ))) * eC ((1 / (2 * (kabs : ℝ))) * (q₁ : ℝ)) =
      (-1 : ℂ) ^ r₁ := by
    rw [← eC_add]
    have hk_ne : (kabs : ℝ) ≠ 0 := by exact_mod_cast (show kabs ≠ 0 by omega)
    have hq1R : (q₁ : ℝ) = (kabs : ℝ) * (r₁ : ℝ) + (b₀ : ℝ) := by exact_mod_cast hq1_eq
    have harg : -(b₀ : ℝ) / (2 * (kabs : ℝ)) + 1 / (2 * (kabs : ℝ)) * (q₁ : ℝ) = (r₁ : ℝ) / 2 := by
      rw [hq1R]; field_simp [hk_ne]; ring
    rw [harg, eC_half_nat]
  rw [hdiv_eq, heC_r1, ← pow_add]
  by_cases ho : Odd (r₁ + r₂)
  · have h1 : Odd (Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ))) := hodd_iff.mpr ho
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), Odd.neg_one_pow ho]
    ring
  · have h1 : ¬ Odd (Int.natAbs ((r₁ : ℤ) - (r₂ : ℤ))) := fun h => ho (hodd_iff.mp h)
    have hev : Even (r₁ + r₂) := Nat.not_odd_iff_even.mp ho
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), Even.neg_one_pow hev]
    ring

/-- Monotonicity of vaughanMainTerms in both B1 and B2. -/
private lemma vaughanMainTerms_mono {B₁ B₁' B₂ B₂' D H U : ℕ}
    (h1 : B₁ ≤ B₁') (h2 : B₂ ≤ B₂') :
    vaughanMainTerms B₁ B₂ D H U ≤ vaughanMainTerms B₁' B₂' D H U := by
  refine (vaughanMainTerms_mono_B1 h1).trans ?_
  unfold vaughanMainTerms
  dsimp only
  have hB2 : (B₂ : ℝ) ≤ (B₂' : ℝ) := by exact_mod_cast h2
  gcongr

/-- Single block-pair (A1, B1] x (A2, B2] bound via uniform Fourier separation and Vaughan. -/
private lemma offdiag_single_block_bound
    {C_F C_V : ℝ} (hCF : 0 < C_F) (hCV : 0 < C_V)
    (hFsep : ∀ α β : ℝ,
      Integrable (𝓕 (weightKernel α β)) ∧
      (∫ ξ : ℝ, ‖𝓕 (weightKernel α β) ξ‖) ≤ C_F * (1 + |α| + |β|) ^ 2 ∧
      (∀ ξ : ℝ, ‖𝓕 (weightKernel α β) ξ‖ ≤ C_F * (1 + |α| + |β|) ^ 2 * fourierMajorant ξ) ∧
      (∀ u : ℝ, weightKernel α β u = ∫ ξ : ℝ, 𝓕 (weightKernel α β) ξ * eC (ξ * u)))
    (hVbd : ∀ (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H U : ℕ) (θ₁ : ℝ) (γ : ℤ → ℂ) (c : ℕ → ℂ),
      1 ≤ k.natAbs → b₀ < k.natAbs → Nat.Coprime b₀ k.natAbs →
      A₁ < B₁ → A₂ < B₂ → B₁ < 2 * A₂ →
      Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂) →
      B₁ - A₁ ≤ k.natAbs * D → B₂ - A₂ ≤ k.natAbs * D →
      1 ≤ D → 1 ≤ H → 2 ≤ U → U * U < A₁ → U * U < A₂ →
      k.natAbs < A₂ → 2 * H * k.natAbs < A₂ →
      4 ≤ A₁ → 4 ≤ A₂ → D ≤ A₁ → D ≤ A₂ → H ≤ A₁ →
      (H : ℝ) * (k.natAbs : ℝ) ^ 2 * (D : ℝ) ≤ (A₁ : ℝ) ^ 2 * (A₂ : ℝ) →
      (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ q₂ : ℕ, ‖c q₂‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        γ h *
        ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % k.natAbs = b₀),
          eC (θ₁ * (q₁ : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ q₁‖ ≤
        C_V * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms B₁ B₂ D H U)
    {k : ℤ} {b₀ A₁ B₁ A₂ B₂ D L H U : ℕ} {R₀ : ℝ}
    (hk : 1 ≤ k.natAbs) (hb₀ : b₀ < k.natAbs) (hcop_b₀ : Nat.Coprime b₀ k.natAbs)
    (hAB₁ : A₁ < B₁) (hAB₂ : A₂ < B₂) (hB1_lt : B₁ < 2 * A₂)
    (hdisj : Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂))
    (hlen₁ : B₁ - A₁ ≤ k.natAbs * D) (hlen₂ : B₂ - A₂ ≤ k.natAbs * D)
    (hD : 1 ≤ D) (hL : 1 ≤ L) (hH : 1 ≤ H) (hU : 2 ≤ U)
    (hU2_1 : U * U < A₁) (hU2_2 : U * U < A₂)
    (hk_lt : k.natAbs < A₂) (h2Hk_lt : 2 * H * k.natAbs < A₂)
    (hA1_ge : 4 ≤ A₁) (hA2_ge : 4 ≤ A₂)
    (hD_le_A1 : D ≤ A₁) (hD_le_A2 : D ≤ A₂) (hH_le_A1 : H ≤ A₁)
    (hR₀ : 0 ≤ R₀)
    (hvar_small : (H : ℝ) * (k.natAbs : ℝ) ^ 2 * (D : ℝ) ≤ (A₁ : ℝ) ^ 2 * (A₂ : ℝ)) :
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let Q1set := (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % k.natAbs = b₀)
    let Q2set := (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀)
    ‖∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set,
      (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
      weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
        (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
      kloosPhase (2 * h * k) q₂ q₁‖ ≤
      4 * C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
        C_V * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms B₁ B₂ D H U := by
  intro Hset Q1set Q2set
  let α (h : ℤ) : ℝ := (h : ℝ) * (L : ℝ) / (D : ℝ)
  let β (h : ℤ) : ℝ := (h : ℝ) * R₀ / (D : ℝ)
  let P (q₁ q₂ : ℕ) : ℂ := if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0
  let u (q₁ q₂ : ℕ) : ℝ := ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))
  let term (h : ℤ) (q₁ q₂ : ℕ) (ξ : ℝ) : ℂ :=
    𝓕 (weightKernel (α h) (β h)) ξ * (P q₁ q₂ * eC (ξ * u q₁ q₂) * kloosPhase (2 * h * k) q₂ q₁)
  -- Integrability of every summand in xi.
  have hterm_int : ∀ (h : ℤ) (q₁ q₂ : ℕ), Integrable (term h q₁ q₂) := by
    intro h q₁ q₂
    have hFint := (hFsep (α h) (β h)).1
    have hcont : Continuous (fun ξ : ℝ => P q₁ q₂ * eC (ξ * u q₁ q₂) * kloosPhase (2 * h * k) q₂ q₁) := by
      unfold eC; fun_prop
    refine hFint.norm.mono' (hFint.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
    filter_upwards with ξ
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_mul, norm_eC, mul_one]
    have hP : ‖P q₁ q₂‖ ≤ 1 := by dsimp only [P]; split_ifs <;> simp
    have hkl : ‖kloosPhase (2 * h * k) q₂ q₁‖ ≤ 1 := norm_kloosPhase_le _ _ _
    have hprod : ‖P q₁ q₂‖ * ‖kloosPhase (2 * h * k) q₂ q₁‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) hP).trans hkl
    exact mul_le_of_le_one_right (norm_nonneg _) hprod
  -- Rewrite the triple sum as a single integral over xi.
  have hsum_eq_int :
      (∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set,
        P q₁ q₂ * weightKernel (α h) (β h) (u q₁ q₂) * kloosPhase (2 * h * k) q₂ q₁) =
      ∫ ξ : ℝ, ∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ := by
    have hpt : ∀ (h : ℤ) (q₁ q₂ : ℕ),
        P q₁ q₂ * weightKernel (α h) (β h) (u q₁ q₂) * kloosPhase (2 * h * k) q₂ q₁ =
        ∫ ξ : ℝ, term h q₁ q₂ ξ := by
      intro h q₁ q₂
      rw [(hFsep (α h) (β h)).2.2.2 (u q₁ q₂)]
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae; filter_upwards with ξ
      dsimp only [term]; ring
    simp_rw [hpt]
    rw [integral_finset_sum_c Hset (fun h ξ => ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) (fun h _ =>
      integrable_finset_sum_c Q1set (fun q₁ ξ => ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) (fun q₁ _ =>
        integrable_finset_sum_c Q2set (fun q₂ => term h q₁ q₂) (fun q₂ _ => hterm_int h q₁ q₂)))]
    apply Finset.sum_congr rfl; intro h _
    rw [integral_finset_sum_c Q1set (fun q₁ ξ => ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) (fun q₁ _ =>
      integrable_finset_sum_c Q2set (fun q₂ => term h q₁ q₂) (fun q₂ _ => hterm_int h q₁ q₂))]
    apply Finset.sum_congr rfl; intro q₁ _
    exact (integral_finset_sum_c Q2set (fun q₂ => term h q₁ q₂) (fun q₂ _ => hterm_int h q₁ q₂)).symm
  -- Pointwise bound at each xi using vaughan_trilinear_prime_bound (twice: parity split).
  let M_H : ℝ := C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2
  have hMH_pos : 0 < M_H := by dsimp only [M_H]; positivity
  let B_V : ℝ := C_V * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
    vaughanMainTerms B₁ B₂ D H U
  have hBV_nn : 0 ≤ B_V := by
    have h1 : 0 ≤ Real.log (B₁ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₁ by omega))
    have h2 : 0 ≤ Real.log (B₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B₂ by omega))
    have h3 := vaughanMainTerms_nonneg B₁ B₂ D H U
    dsimp only [B_V]; positivity
  have hpt_xi : ∀ ξ : ℝ,
      ‖∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ‖ ≤
        (M_H * B_V) * fourierMajorant ξ := by
    intro ξ
    let den : ℝ := M_H * fourierMajorant ξ
    have hden_pos : 0 < den := mul_pos hMH_pos (fourierMajorant_pos ξ)
    let γ (h : ℤ) : ℂ := if h ∈ Hset then 𝓕 (weightKernel (α h) (β h)) ξ / (den : ℂ) else 0
    have hγ_le : ∀ h : ℤ, ‖γ h‖ ≤ 1 := by
      intro h
      dsimp only [γ]
      split_ifs with hh
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos, div_le_one hden_pos]
        have hh_abs : h.natAbs ≤ H := by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1; omega
        have hhR : |(h : ℝ)| ≤ (H : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hh_abs
        have hS_le : 1 + |α h| + |β h| ≤ 1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by
          have hα : |α h| ≤ (H : ℝ) * (L : ℝ) / (D : ℝ) := by
            dsimp only [α]; rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ)),
              abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhR (Nat.cast_nonneg L)) (Nat.cast_nonneg D)
          have hβ : |β h| ≤ (H : ℝ) * R₀ / (D : ℝ) := by
            dsimp only [β]; rw [abs_div, abs_mul, abs_of_nonneg hR₀,
              abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhR hR₀) (Nat.cast_nonneg D)
          have heq : (H : ℝ) * (L : ℝ) / (D : ℝ) + (H : ℝ) * R₀ / (D : ℝ) =
              (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ) := by ring
          linarith
        have hsq : (1 + |α h| + |β h|) ^ 2 ≤ (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith [abs_nonneg (α h), abs_nonneg (β h)]) hS_le 2
        refine ((hFsep (α h) (β h)).2.2.1 ξ).trans ?_
        dsimp only [den, M_H]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hCF.le) (fourierMajorant_pos ξ).le
      · simp
    let θ₁ : ℝ := ξ / ((k : ℝ) * (D : ℝ))
    let c₁ (q₂ : ℕ) : ℂ := eC (-θ₁ * (q₂ : ℝ))
    let c₂ (q₂ : ℕ) : ℂ := eC (-(b₀ : ℝ) / (2 * (k.natAbs : ℝ))) * (-1 : ℂ) ^ (q₂ / k.natAbs) * eC (-θ₁ * (q₂ : ℝ))
    have hc₁ : ∀ q₂, ‖c₁ q₂‖ ≤ 1 := fun q₂ => by dsimp only [c₁]; rw [norm_eC]
    have hc₂ : ∀ q₂, ‖c₂ q₂‖ ≤ 1 := fun q₂ => by
      dsimp only [c₂]; rw [norm_mul, norm_mul, norm_eC, norm_eC, norm_pow, norm_neg, norm_one]; simp
    let S₁ : ℂ := ∑ h ∈ Hset, γ h * ∑ q₁ ∈ Q1set, eC (θ₁ * (q₁ : ℝ)) *
      ∑ q₂ ∈ Q2set, c₁ q₂ * kloosPhase (2 * h * k) q₂ q₁
    let S₂ : ℂ := ∑ h ∈ Hset, γ h * ∑ q₁ ∈ Q1set, eC ((θ₁ + 1 / (2 * (k.natAbs : ℝ))) * (q₁ : ℝ)) *
      ∑ q₂ ∈ Q2set, c₂ q₂ * kloosPhase (2 * h * k) q₂ q₁
    have hsplit_xi :
        (∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) =
        (den : ℂ) * ((1 / 2 : ℂ) * S₁ - (1 / 2 : ℂ) * S₂) := by
      have hdenC : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hS12 : (1 / 2 : ℂ) * S₁ - (1 / 2 : ℂ) * S₂ =
          ∑ h ∈ Hset, γ h * ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set,
            P q₁ q₂ * eC (ξ * u q₁ q₂) * kloosPhase (2 * h * k) q₂ q₁ := by
        dsimp only [S₁, S₂]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro h _
        rw [mul_left_comm (1 / 2 : ℂ) (γ h), mul_left_comm (1 / 2 : ℂ) (γ h), ← mul_sub]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro q₁ hq₁
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro q₂ hq₂
        have hPeq := odd_indicator_split hk (Finset.mem_filter.mp hq₁).2.2 (Finset.mem_filter.mp hq₂).2.2
        have heu : eC (ξ * u q₁ q₂) = eC (θ₁ * (q₁ : ℝ)) * eC (-θ₁ * (q₂ : ℝ)) := by
          rw [← eC_add]; congr 1; dsimp only [u, θ₁]; ring
        have hadd1 : eC ((θ₁ + 1 / (2 * (k.natAbs : ℝ))) * (q₁ : ℝ)) =
            eC (θ₁ * (q₁ : ℝ)) * eC ((1 / (2 * (k.natAbs : ℝ))) * (q₁ : ℝ)) := by
          rw [add_mul, eC_add]
        dsimp only [P, c₁, c₂]
        rw [hPeq, heu, hadd1]; ring
      rw [hS12, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro h hh
      rw [← mul_assoc]
      have hγh : (den : ℂ) * γ h = 𝓕 (weightKernel (α h) (β h)) ξ := by
        dsimp only [γ]; rw [ite_eq_left_of_eq_true _ _ (eq_true hh), mul_div_cancel₀ _ hdenC]
      rw [hγh, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q₁ _
      rw [Finset.mul_sum]
    have hS1_bd : ‖S₁‖ ≤ B_V :=
      hVbd k b₀ A₁ B₁ A₂ B₂ D H U θ₁ γ c₁ hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂
        hD hH hU hU2_1 hU2_2 hk_lt h2Hk_lt hA1_ge hA2_ge hD_le_A1 hD_le_A2 hH_le_A1 hvar_small hγ_le hc₁
    have hS2_bd : ‖S₂‖ ≤ B_V :=
      hVbd k b₀ A₁ B₁ A₂ B₂ D H U (θ₁ + 1 / (2 * (k.natAbs : ℝ))) γ c₂
        hk hb₀ hcop_b₀ hAB₁ hAB₂ hB1_lt hdisj hlen₁ hlen₂
        hD hH hU hU2_1 hU2_2 hk_lt h2Hk_lt hA1_ge hA2_ge hD_le_A1 hD_le_A2 hH_le_A1 hvar_small hγ_le hc₂
    rw [hsplit_xi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    have hhalf_bd : ‖(1 / 2 : ℂ) * S₁ - (1 / 2 : ℂ) * S₂‖ ≤ B_V := by
      have hn12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      calc ‖(1 / 2 : ℂ) * S₁ - (1 / 2 : ℂ) * S₂‖
          ≤ ‖(1 / 2 : ℂ) * S₁‖ + ‖(1 / 2 : ℂ) * S₂‖ := norm_sub_le _ _
        _ = (1 / 2) * ‖S₁‖ + (1 / 2) * ‖S₂‖ := by rw [norm_mul, norm_mul, hn12]
        _ ≤ (1 / 2) * B_V + (1 / 2) * B_V := by linarith
        _ = B_V := by ring
    calc den * ‖(1 / 2 : ℂ) * S₁ - (1 / 2 : ℂ) * S₂‖
        ≤ den * B_V := mul_le_mul_of_nonneg_left hhalf_bd hden_pos.le
      _ = (M_H * B_V) * fourierMajorant ξ := by dsimp only [den]; ring
  -- Integrate the pointwise bound over xi using fourierMajorant_integrable_and_integral.
  obtain ⟨hfM_int, hfM_val⟩ := fourierMajorant_integrable_and_integral
  have hint_tot : Integrable (fun ξ : ℝ => ∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) :=
    integrable_finset_sum_c Hset (fun h ξ => ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) fun h _ =>
      integrable_finset_sum_c Q1set (fun q₁ ξ => ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ) fun q₁ _ =>
        integrable_finset_sum_c Q2set (fun q₂ => term h q₁ q₂) fun q₂ _ => hterm_int h q₁ q₂
  change ‖∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set,
    P q₁ q₂ * weightKernel (α h) (β h) (u q₁ q₂) * kloosPhase (2 * h * k) q₂ q₁‖ ≤ _
  rw [hsum_eq_int]
  calc ‖∫ ξ : ℝ, ∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ‖
      ≤ ∫ ξ : ℝ, ‖∑ h ∈ Hset, ∑ q₁ ∈ Q1set, ∑ q₂ ∈ Q2set, term h q₁ q₂ ξ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : ℝ, (M_H * B_V) * fourierMajorant ξ :=
        integral_mono hint_tot.norm (hfM_int.const_mul (M_H * B_V)) hpt_xi
    _ = (M_H * B_V) * ∫ ξ : ℝ, fourierMajorant ξ := integral_const_mul _ _
    _ = 4 * C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
          C_V * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
            vaughanMainTerms B₁ B₂ D H U := by
        rw [hfM_val]; dsimp only [M_H, B_V]; ring

/-- Error from stripping e(2*h / (d * q1)) - 1 after diff_reciprocity_eC on the off-diagonal sum. -/
private lemma offdiag_phase_strip_bound
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hwk_bd : ∀ α β u : ℝ, ‖weightKernel α β u‖ ≤ C₀)
    {R₁ R₂ Q₁ Q₂ D H : ℕ} {R₀ : ℝ}
    (hD : 4 ≤ D) (_hR : R₁ < R₂) (_hQ : Q₁ < Q₂) (hH : 1 ≤ H) (hQ_gt : 3 * D < Q₁) :
    let L := R₂ - R₁
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖(∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
        ∑ h ∈ Hset,
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
            kloosPhase (2 * h) q₁ d) -
     (∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
        ∑ h ∈ Hset,
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
            kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁)‖ ≤
      288 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) := by
  intro L Jp Dsupp Hset
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hper_d : ∀ d ∈ Dsupp,
      ‖(∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
          ∑ h ∈ Hset,
            weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
              kloosPhase (2 * h) q₁ d) -
       (∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
          ∑ h ∈ Hset,
            weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
              kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁)‖ ≤
        96 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ)) := by
    intro d hd
    have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_le3 : d ≤ 3 * D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    by_cases hlt : d < D / 2
    · have hw0 : ∀ h : ℤ, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) = 0 := by
        intro h; apply weightKernel_eq_zero_of_le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show d * 2 ≤ 1 * D by omega)
      simp [hw0]; positivity
    have hd_ge : D / 2 ≤ d := by omega
    have hd_geD3 : (D : ℝ) / 3 ≤ (d : ℝ) := by
      have : D ≤ 3 * d := by omega
      have : (D : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast this
      linarith
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hJp_card : (Jp.card : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.Ioc Q₁ Q₂) Nat.Prime
      rw [Nat.card_Ioc] at h1; exact_mod_cast h1
    have hH_card : (Hset.card : ℝ) ≤ 2 * (H : ℝ) := by
      have hsub : Hset ⊆ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0 := fun h hh =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
      have h0 : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc : Hset.card ≤ 2 * H := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
      exact_mod_cast hc
    have hper_q1 : ∀ q₁ ∈ Jp,
        ‖(∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
            ∑ h ∈ Hset,
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d) -
         (∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
            ∑ h ∈ Hset,
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁)‖ ≤
          96 * C₀ * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ)) := by
      intro q₁ hq₁
      have hq1_pr : q₁.Prime := (Finset.mem_filter.mp hq₁).2
      have hq1_gt : Q₁ < q₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
      have hq1_pos : 1 ≤ q₁ := by omega
      have hQ2_card : ((Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d)).card : ℝ) ≤
          3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1 := by
        have hsub : Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d) ⊆
            (Finset.Ioc Q₁ Q₂).filter (fun q₂ => q₂ % d = q₁ % d) := fun q₂ hq₂ =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).1,
            (Finset.mem_filter.mp hq₂).2.2⟩
        have h1 : ((Finset.Ioc Q₁ Q₂).filter (fun q₂ => q₂ % d = q₁ % d)).card ≤
            apLen Q₁ Q₂ d (q₁ % d) := by
          rw [filter_Ioc_mod_eq_image_range Q₁ Q₂ d (q₁ % d) hd_pos (Nat.mod_lt q₁ (by omega))]
          exact Finset.card_image_le.trans (by rw [Finset.card_range])
        have h2 : apLen Q₁ Q₂ d (q₁ % d) ≤ (Q₂ - Q₁) / d + 1 := apLen_le Q₁ Q₂ d (q₁ % d) hd_pos
        have h3 : ((apLen Q₁ Q₂ d (q₁ % d) : ℕ) : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) / (d : ℝ) + 1 := by
          have hdiv : (((Q₂ - Q₁) / d : ℕ) : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self (Q₂ - Q₁) d
          have h2R : ((apLen Q₁ Q₂ d (q₁ % d) : ℕ) : ℝ) ≤ (((Q₂ - Q₁) / d : ℕ) : ℝ) + 1 := by exact_mod_cast h2
          linarith
        have h4 : ((Q₂ - Q₁ : ℕ) : ℝ) / (d : ℝ) ≤ 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) := by
          have hd_inv : 1 / (d : ℝ) ≤ 3 / (D : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          calc ((Q₂ - Q₁ : ℕ) : ℝ) / (d : ℝ) = ((Q₂ - Q₁ : ℕ) : ℝ) * (1 / (d : ℝ)) := by ring
            _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (3 / (D : ℝ)) := mul_le_mul_of_nonneg_left hd_inv (Nat.cast_nonneg _)
            _ = 3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) := by ring
        have hle := (Finset.card_le_card hsub).trans h1
        have hleR : ((Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d)).card : ℝ) ≤
            ((apLen Q₁ Q₂ d (q₁ % d) : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hper_q2 : ∀ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
          ‖(∑ h ∈ Hset,
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d) -
           (∑ h ∈ Hset,
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁)‖ ≤
            96 * C₀ * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ)) := by
        intro q₂ hq₂
        obtain ⟨hq2_Jp, hne, hmod⟩ := Finset.mem_filter.mp hq₂
        have hq2_pr : q₂.Prime := (Finset.mem_filter.mp hq2_Jp).2
        have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1_pr hq2_pr).mpr (Ne.symm hne)
        have hdvd : (d : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          have := (ZMod.natCast_eq_natCast_iff' q₂ q₁ d).mpr hmod
          rw [this, sub_self]
        set k : ℤ := ((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ)
        have hdiff : (q₁ : ℤ) - (q₂ : ℤ) = (d : ℤ) * k := (Int.mul_ediv_cancel' hdvd).symm
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hper_h : ∀ h ∈ Hset,
            ‖weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d -
             weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h * k) q₂ q₁‖ ≤
              48 * C₀ * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ)) := by
          intro h hh
          have hh_abs : h.natAbs ≤ H := by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1; omega
          have hrec : kloosPhase (2 * h) q₁ d =
              kloosPhase (2 * h * k) q₂ q₁ * eC (((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ))) := by
            let : NeZero d := ⟨by omega⟩
            let : NeZero q₁ := ⟨by omega⟩
            rw [kloosPhase_eq_eC, kloosPhase_eq_eC]
            exact diff_reciprocity_eC hq1_pos hd_pos hcop12 hdiff
          have hfac : weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d -
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h * k) q₂ q₁ =
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h * k) q₂ q₁ * (eC (((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ))) - 1) := by
            rw [hrec]; ring
          rw [hfac, norm_mul, norm_mul]
          have hsub_eC : ‖eC (((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ))) - 1‖ ≤
              48 * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ)) := by
            have h1 := norm_eC_sub_le 0 (((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ)))
            rw [eC_zero, sub_zero] at h1
            have habs2h : |((2 * h : ℤ) : ℝ)| ≤ 2 * (H : ℝ) := by
              push_cast; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hhR : |(h : ℝ)| ≤ (H : ℝ) := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hh_abs
              linarith
            have hden : (D : ℝ) * (Q₁ : ℝ) / 3 ≤ (d : ℝ) * (q₁ : ℝ) := by
              have hqR : (Q₁ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq1_gt.le
              calc (D : ℝ) * (Q₁ : ℝ) / 3 = ((D : ℝ) / 3) * (Q₁ : ℝ) := by ring
                _ ≤ (d : ℝ) * (q₁ : ℝ) := mul_le_mul hd_geD3 hqR (Nat.cast_nonneg _) (by positivity)
            have hQ1_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (show 0 < Q₁ by omega)
            have harg : |((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ))| ≤ 6 * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ)) := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) * (q₁ : ℝ))]
              calc |((2 * h : ℤ) : ℝ)| / ((d : ℝ) * (q₁ : ℝ))
                  ≤ (2 * (H : ℝ)) / ((D : ℝ) * (Q₁ : ℝ) / 3) :=
                    div_le_div₀ (by positivity) habs2h (by positivity) hden
                _ = 6 * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ)) := by ring
            have hpi : Real.pi ≤ 4 := Real.pi_le_four
            calc ‖eC (((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ))) - 1‖
                ≤ 2 * Real.pi * |((2 * h : ℤ) : ℝ) / ((d : ℝ) * (q₁ : ℝ))| := h1
              _ ≤ 2 * 4 * (6 * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ))) :=
                  mul_le_mul (by linarith) harg (abs_nonneg _) (by norm_num)
              _ = 48 * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ)) := by ring
          have hwk := hwk_bd ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ))
          have hkl := norm_kloosPhase_le (2 * h * k) q₂ q₁
          calc ‖weightKernel _ _ _‖ * ‖kloosPhase _ _ _‖ * ‖eC _ - 1‖
              ≤ (C₀ * 1) * (48 * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ))) :=
                mul_le_mul (mul_le_mul hwk hkl (norm_nonneg _) hC₀.le) hsub_eC (norm_nonneg _) (by positivity)
            _ = 48 * C₀ * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ)) := by ring
        calc ∑ h ∈ Hset, _ ≤ ∑ _h ∈ Hset, (48 * C₀ * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ))) :=
              Finset.sum_le_sum hper_h
          _ = (Hset.card : ℝ) * (48 * C₀ * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (H : ℝ)) * (48 * C₀ * (H : ℝ) / ((D : ℝ) * (Q₁ : ℝ))) :=
              mul_le_mul_of_nonneg_right hH_card (by positivity)
          _ = 96 * C₀ * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ)) := by ring
      calc ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), _
          ≤ ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
              (96 * C₀ * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) := Finset.sum_le_sum hper_q2
        _ = ((Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d)).card : ℝ) *
              (96 * C₀ * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
              (96 * C₀ * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) :=
            mul_le_mul_of_nonneg_right hQ2_card (by positivity)
        _ = 96 * C₀ * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ)) := by ring
    calc ∑ q₁ ∈ Jp, _
        ≤ ∑ _q₁ ∈ Jp, (96 * C₀ * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) := Finset.sum_le_sum hper_q1
      _ = (Jp.card : ℝ) * (96 * C₀ * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (96 * C₀ * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) :=
          mul_le_mul_of_nonneg_right hJp_card (by positivity)
      _ = 96 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
            (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ)) := by ring
  have hDsupp_card : (Dsupp.card : ℝ) ≤ 3 * (D : ℝ) := by
    have h1 : Dsupp.card ≤ (Finset.Icc 1 (3 * D)).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at h1
    exact_mod_cast (show Dsupp.card ≤ 3 * D by omega)
  have hDne : (D : ℝ) ≠ 0 := by positivity
  calc ∑ d ∈ Dsupp, _
      ≤ ∑ _d ∈ Dsupp, (96 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) := Finset.sum_le_sum hper_d
    _ = (Dsupp.card : ℝ) * (96 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (D : ℝ)) * (96 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (H : ℝ) ^ 2 / ((D : ℝ) * (Q₁ : ℝ))) :=
        mul_le_mul_of_nonneg_right hDsupp_card (by positivity)
    _ = 288 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (H : ℝ) ^ 2 / (Q₁ : ℝ) := by field_simp [hDne]; ring

/-- Exact re-indexing of the post-reciprocity off-diagonal sum by k = (q1 - q2) / d. -/
private lemma offdiag_k_regroup
    {R₁ R₂ Q₁ Q₂ D H : ℕ} {R₀ : ℝ} (hD : 4 ≤ D) :
    let L := R₂ - R₁
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    let Kmax := 3 * (Q₂ - Q₁) / D + 1
    let Kset : Finset ℤ := (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).filter (fun k : ℤ => k ≠ 0)
    (∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
        ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
          kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁) =
      ∑ k ∈ Kset,
        ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
          (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
            (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
          kloosPhase (2 * h * k) q₂ q₁ := by
  intro L Jp Dsupp Hset Kmax Kset
  let T_d (d q₁ q₂ : ℕ) : ℂ :=
    ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
      kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁
  let T_k (k : ℤ) (q₁ q₂ : ℕ) : ℂ :=
    ∑ h ∈ Hset,
      (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
      weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
        (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
      kloosPhase (2 * h * k) q₂ q₁
  have hLHS :
      (∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), T_d d q₁ q₂) =
      ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp,
        ∑ d ∈ Dsupp.filter (fun d => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), T_d d q₁ q₂ := by
    have h1 : ∀ d ∈ Dsupp,
        (∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), T_d d q₁ q₂) =
        ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp, if q₂ ≠ q₁ ∧ q₂ % d = q₁ % d then T_d d q₁ q₂ else 0 := by
      intro d _; apply Finset.sum_congr rfl; intro q₁ _; exact Finset.sum_filter (s := Jp) _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₂ _
    exact (Finset.sum_filter (s := Dsupp) _ _).symm
  have hRHS :
      (∑ k ∈ Kset,
        ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
          (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
            (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
          kloosPhase (2 * h * k) q₂ q₁) =
      ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp,
        ∑ k ∈ Kset.filter (fun k : ℤ => q₂ % k.natAbs = q₁ % k.natAbs), T_k k q₁ q₂ := by
    have h1 : ∀ k ∈ Kset,
        (∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
          (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
            (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
          kloosPhase (2 * h * k) q₂ q₁) =
        ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp, if q₂ % k.natAbs = q₁ % k.natAbs then T_k k q₁ q₂ else 0 := by
      intro k _
      dsimp only [T_k]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q₁ _
      rw [Finset.sum_comm, Finset.sum_filter (s := Jp)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₂ _
    exact (Finset.sum_filter (s := Kset) _ _).symm
  change (∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), T_d d q₁ q₂) = _
  rw [hLHS, hRHS]
  apply Finset.sum_congr rfl; intro q₁ hq₁
  apply Finset.sum_congr rfl; intro q₂ hq₂
  have hq1_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1
  have hq2_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1
  let Ad := (Dsupp.filter (fun d => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d)).filter
    (fun d => D < 2 * d ∧ 2 * d < 5 * D)
  let Ak : Finset ℤ := (Kset.filter (fun k : ℤ => q₂ % k.natAbs = q₁ % k.natAbs)).filter
    (fun k : ℤ => q₂ ≠ q₁ ∧ Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) ∧
      (1 / 2 : ℝ) < ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) ∧
      ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) < 5 / 2)
  have hcut_d : ∑ d ∈ Dsupp.filter (fun d => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d), T_d d q₁ q₂ =
      ∑ d ∈ Ad, T_d d q₁ q₂ := by
    dsimp only [Ad]
    rw [Finset.sum_filter (s := Dsupp.filter (fun d => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d))]
    apply Finset.sum_congr rfl; intro d _
    by_cases hact : D < 2 * d ∧ 2 * d < 5 * D
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hact)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hact)]
      apply Finset.sum_eq_zero; intro h _
      rw [not_and_or, not_lt, not_lt] at hact
      rcases hact with hle | hge
      · have hu : (d : ℝ) / (D : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; exact_mod_cast (show d * 2 ≤ 1 * D by omega)
        rw [weightKernel_eq_zero_of_le hu, zero_mul]
      · have hu : 5 / 2 ≤ (d : ℝ) / (D : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; exact_mod_cast (show 5 * D ≤ d * 2 by omega)
        rw [weightKernel_eq_zero_of_ge hu, zero_mul]
  have hcut_k : ∑ k ∈ Kset.filter (fun k : ℤ => q₂ % k.natAbs = q₁ % k.natAbs), T_k k q₁ q₂ =
      ∑ k ∈ Ak, T_k k q₁ q₂ := by
    dsimp only [Ak]
    rw [Finset.sum_filter (s := Kset.filter (fun k : ℤ => q₂ % k.natAbs = q₁ % k.natAbs))]
    apply Finset.sum_congr rfl; intro k _
    by_cases hact : q₂ ≠ q₁ ∧ Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) ∧
        (1 / 2 : ℝ) < ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) ∧
        ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) < 5 / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hact)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hact)]
      apply Finset.sum_eq_zero; intro h _
      by_cases hne : q₂ = q₁
      · subst hne; simp [weightKernel_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      by_cases hodd : Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs)
      · have hnot : ¬ ((1 / 2 : ℝ) < ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) ∧
            ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) < 5 / 2) := fun h => hact ⟨hne, hodd, h⟩
        rw [not_and_or, not_lt, not_lt] at hnot
        rcases hnot with hle | hge
        · rw [weightKernel_eq_zero_of_le hle, mul_zero, zero_mul]
        · rw [weightKernel_eq_zero_of_ge hge, mul_zero, zero_mul]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hodd), zero_mul, zero_mul]
  rw [hcut_d, hcut_k]
  refine Finset.sum_bij (fun d _ => ((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ)) ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨hd1, hlo, hhi⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd_supp, hne, hmod⟩ := Finset.mem_filter.mp hd1
    have hd_odd : Odd d := (Finset.mem_filter.mp hd_supp).2
    have hd_pos : 1 ≤ d := by omega
    have hdvd : (d : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [(ZMod.natCast_eq_natCast_iff' q₂ q₁ d).mpr hmod, sub_self]
    set k := ((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ)
    have hdk : (d : ℤ) * k = (q₁ : ℤ) - (q₂ : ℤ) := Int.mul_ediv_cancel' hdvd
    have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hdk; omega
    have hprod_abs : d * k.natAbs = Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) := by
      have := congrArg Int.natAbs hdk; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
    have hdiff_le : Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) ≤ Q₂ - Q₁ := by omega
    have hk_le : k.natAbs ≤ Kmax := by
      have h1 : D * k.natAbs ≤ 2 * (d * k.natAbs) := by
        calc D * k.natAbs ≤ (2 * d) * k.natAbs := Nat.mul_le_mul_right _ (by omega)
          _ = 2 * (d * k.natAbs) := by ring
      have h2 : k.natAbs * D ≤ 3 * (Q₂ - Q₁) := by
        rw [mul_comm]; omega
      have h3 : k.natAbs ≤ (3 * (Q₂ - Q₁)) / D := (Nat.le_div_iff_mul_le (by omega)).mpr h2
      dsimp only [Kmax]; omega
    have hk_mem : k ∈ Kset :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk_ne⟩
    have hk_mod : q₂ % k.natAbs = q₁ % k.natAbs := by
      have hk_dvd : ((k.natAbs : ℕ) : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
        have : (k : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := ⟨(d : ℤ), by linarith⟩
        exact Int.natAbs_dvd.mpr this
      have hz : (((q₁ : ℤ) - (q₂ : ℤ) : ℤ) : ZMod k.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hk_dvd
      push_cast at hz
      exact (ZMod.natCast_eq_natCast_iff' q₂ q₁ k.natAbs).mp (sub_eq_zero.mp hz).symm
    have hd_eq_div : Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs = d := by
      rw [← hprod_abs, Nat.mul_div_cancel _ (Int.natAbs_pos.mpr hk_ne)]
    have hu_eq : ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) = (d : ℝ) / (D : ℝ) := by
      have hdkR : (q₁ : ℝ) - (q₂ : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hdk.symm
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
      have hDR : (D : ℝ) ≠ 0 := by positivity
      rw [hdkR]; field_simp [hkR, hDR]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hk_mem, hk_mod⟩, hne, by rwa [hd_eq_div], ?_, ?_⟩
    · rw [hu_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]; exact_mod_cast (show 1 * D < d * 2 by omega)
    · rw [hu_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]; exact_mod_cast (show d * 2 < 5 * D by omega)
  · intro d₁ hd₁ d₂ hd₂ heq
    have hmod1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2.2
    have hmod2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2.2
    have hne := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2.1
    have hd1_pos : 0 < d₁ := by have := (Finset.mem_filter.mp hd₁).2.1; omega
    have hd2_pos : 0 < d₂ := by have := (Finset.mem_filter.mp hd₂).2.1; omega
    have hdvd1 : (d₁ : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [(ZMod.natCast_eq_natCast_iff' q₂ q₁ d₁).mpr hmod1, sub_self]
    have hdvd2 : (d₂ : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [(ZMod.natCast_eq_natCast_iff' q₂ q₁ d₂).mpr hmod2, sub_self]
    have h1 := Int.mul_ediv_cancel' hdvd1
    have h2 := Int.mul_ediv_cancel' hdvd2
    rw [heq] at h1
    have hk_ne : ((q₁ : ℤ) - (q₂ : ℤ)) / (d₂ : ℤ) ≠ 0 := by
      intro hk0; rw [hk0, mul_zero] at h2; omega
    have hdZ : (d₁ : ℤ) = (d₂ : ℤ) := mul_right_cancel₀ hk_ne (h1.trans h2.symm)
    exact_mod_cast hdZ
  · intro k hk_mem
    obtain ⟨hk1, hne, hodd, hlo, hhi⟩ := Finset.mem_filter.mp hk_mem
    obtain ⟨hk_set, hmod_k⟩ := Finset.mem_filter.mp hk1
    have hk_ne : k ≠ 0 := (Finset.mem_filter.mp hk_set).2
    have hk_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
    have hk_dvd : (k : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
      have h1 : ((k.natAbs : ℕ) : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [(ZMod.natCast_eq_natCast_iff' q₂ q₁ k.natAbs).mpr hmod_k, sub_self]
      exact Int.natAbs_dvd.mp h1
    set d : ℕ := Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs
    have hpos_u : (0 : ℝ) < ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) := by linarith
    have hsign : ((q₁ : ℤ) - (q₂ : ℤ)) / k = (d : ℤ) := by
      have hq : k * (((q₁ : ℤ) - (q₂ : ℤ)) / k) = (q₁ : ℤ) - (q₂ : ℤ) := Int.mul_ediv_cancel' hk_dvd
      have hqR : ((((q₁ : ℤ) - (q₂ : ℤ)) / k : ℤ) : ℝ) / (D : ℝ) =
          ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) := by
        have h1 : (k : ℝ) * ((((q₁ : ℤ) - (q₂ : ℤ)) / k : ℤ) : ℝ) = (q₁ : ℝ) - (q₂ : ℝ) := by
          exact_mod_cast hq
        have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
        have hDR : (D : ℝ) ≠ 0 := by positivity
        rw [← h1]; field_simp [hkR, hDR]
      have hpos_q : 0 < ((q₁ : ℤ) - (q₂ : ℤ)) / k := by
        have hposR : (0 : ℝ) < ((((q₁ : ℤ) - (q₂ : ℤ)) / k : ℤ) : ℝ) := by
          have : (0 : ℝ) < ((((q₁ : ℤ) - (q₂ : ℤ)) / k : ℤ) : ℝ) / (D : ℝ) := by rwa [hqR]
          exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (D : ℝ))).mp this
        exact_mod_cast hposR
      have habs_q : (((q₁ : ℤ) - (q₂ : ℤ)) / k).natAbs = d := by
        have := congrArg Int.natAbs hq
        rw [Int.natAbs_mul] at this
        dsimp only [d]; rw [← this, Nat.mul_div_cancel_left _ (by omega)]
      omega
    have hdk : (d : ℤ) * k = (q₁ : ℤ) - (q₂ : ℤ) := by
      rw [← hsign, mul_comm]; exact Int.mul_ediv_cancel' hk_dvd
    have hu_eq : ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) = (d : ℝ) / (D : ℝ) := by
      have hdkR : (q₁ : ℝ) - (q₂ : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hdk.symm
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
      have hDR : (D : ℝ) ≠ 0 := by positivity
      rw [hdkR]; field_simp [hkR, hDR]
    have hd_lo : D < 2 * d := by
      rw [hu_eq, div_lt_div_iff₀ (by norm_num) (by positivity)] at hlo
      exact_mod_cast (by linarith : (D : ℝ) < 2 * (d : ℝ))
    have hd_hi : 2 * d < 5 * D := by
      rw [hu_eq, div_lt_div_iff₀ (by positivity) (by norm_num)] at hhi
      exact_mod_cast (by linarith : 2 * (d : ℝ) < 5 * (D : ℝ))
    have hd_mod : q₂ % d = q₁ % d := by
      have hd_dvd : ((d : ℕ) : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := ⟨k, hdk.symm⟩
      have hz : (((q₁ : ℤ) - (q₂ : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd_dvd
      push_cast at hz
      exact (ZMod.natCast_eq_natCast_iff' q₂ q₁ d).mp (sub_eq_zero.mp hz).symm
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hodd⟩, hne, hd_mod⟩, hd_lo, hd_hi⟩, ?_⟩
    rw [← hdk, Int.mul_ediv_cancel_left k (by exact_mod_cast (show d ≠ 0 by omega))]
  · intro d hd
    obtain ⟨hd1, _, _⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd_supp, hne, hmod⟩ := Finset.mem_filter.mp hd1
    have hd_odd : Odd d := (Finset.mem_filter.mp hd_supp).2
    have hdvd : (d : ℤ) ∣ ((q₁ : ℤ) - (q₂ : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [(ZMod.natCast_eq_natCast_iff' q₂ q₁ d).mpr hmod, sub_self]
    set k := ((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ)
    have hdk : (d : ℤ) * k = (q₁ : ℤ) - (q₂ : ℤ) := Int.mul_ediv_cancel' hdvd
    have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hdk; omega
    have hd_eq_div : Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs = d := by
      have := congrArg Int.natAbs hdk
      rw [Int.natAbs_mul, Int.natAbs_natCast] at this
      rw [← this, Nat.mul_div_cancel _ (Int.natAbs_pos.mpr hk_ne)]
    have hu_eq : ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) = (d : ℝ) / (D : ℝ) := by
      have hdkR : (q₁ : ℝ) - (q₂ : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hdk.symm
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk_ne
      have hDR : (D : ℝ) ≠ 0 := by positivity
      rw [hdkR]; field_simp [hkR, hDR]
    dsimp only [T_d, T_k]
    apply Finset.sum_congr rfl; intro h _
    rw [hd_eq_div, ite_eq_left_of_eq_true _ _ (eq_true hd_odd), one_mul, hu_eq]

/-- Single nonzero k bound for the off-diagonal sum via disjoint Δ-block partitioning,
coprime residue-class splitting, and offdiag_single_block_bound. -/
private lemma offdiag_single_k_bound
    {C_F C_V : ℝ} (hCF : 0 < C_F) (hCV : 0 < C_V)
    (hFsep : ∀ α β : ℝ,
      Integrable (𝓕 (weightKernel α β)) ∧
      (∫ ξ : ℝ, ‖𝓕 (weightKernel α β) ξ‖) ≤ C_F * (1 + |α| + |β|) ^ 2 ∧
      (∀ ξ : ℝ, ‖𝓕 (weightKernel α β) ξ‖ ≤ C_F * (1 + |α| + |β|) ^ 2 * fourierMajorant ξ) ∧
      (∀ u : ℝ, weightKernel α β u = ∫ ξ : ℝ, 𝓕 (weightKernel α β) ξ * eC (ξ * u)))
    (hVbd : ∀ (k : ℤ) (b₀ A₁ B₁ A₂ B₂ D H U : ℕ) (θ₁ : ℝ) (γ : ℤ → ℂ) (c : ℕ → ℂ),
      1 ≤ k.natAbs → b₀ < k.natAbs → Nat.Coprime b₀ k.natAbs →
      A₁ < B₁ → A₂ < B₂ → B₁ < 2 * A₂ →
      Disjoint (Finset.Ioc A₁ B₁) (Finset.Ioc A₂ B₂) →
      B₁ - A₁ ≤ k.natAbs * D → B₂ - A₂ ≤ k.natAbs * D →
      1 ≤ D → 1 ≤ H → 2 ≤ U → U * U < A₁ → U * U < A₂ →
      k.natAbs < A₂ → 2 * H * k.natAbs < A₂ →
      4 ≤ A₁ → 4 ≤ A₂ → D ≤ A₁ → D ≤ A₂ → H ≤ A₁ →
      (H : ℝ) * (k.natAbs : ℝ) ^ 2 * (D : ℝ) ≤ (A₁ : ℝ) ^ 2 * (A₂ : ℝ) →
      (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ q₂ : ℕ, ‖c q₂‖ ≤ 1) →
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        γ h *
        ∑ q₁ ∈ (Finset.Ioc A₁ B₁).filter (fun q₁ => q₁.Prime ∧ q₁ % k.natAbs = b₀),
          eC (θ₁ * (q₁ : ℝ)) *
          ∑ q₂ ∈ (Finset.Ioc A₂ B₂).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            c q₂ * kloosPhase (2 * h * k) q₂ q₁‖ ≤
        C_V * (B₁ : ℝ) ^ (1 / 1000 : ℝ) * (Real.log (B₁ : ℝ) + Real.log (B₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms B₁ B₂ D H U)
    {R₁ R₂ Q₁ Q₂ D H U : ℕ} {R₀ : ℝ} {k : ℤ}
    (hD : 4 ≤ D) (hR : R₁ < R₂) (hQ : Q₁ < Q₂) (hQ2lt : Q₂ < 2 * Q₁) (hR₀ : 0 ≤ R₀)
    (hH : 1 ≤ H) (hU : 2 ≤ U) (hU2 : U * U < Q₁) (hQ_gt : 3 * D < Q₁)
    (hKmax_lt : 3 * (Q₂ - Q₁) / D + 1 < Q₁)
    (h2HK_lt : 2 * H * (3 * (Q₂ - Q₁) / D + 1) < Q₁)
    (hvar_Q1 : (H : ℝ) * ((3 * (Q₂ - Q₁) / D + 1 : ℕ) : ℝ) ^ 2 * (D : ℝ) ≤ (Q₁ : ℝ) ^ 3)
    (hH_le : H ≤ Q₁)
    (hk_ne : k ≠ 0) (hk_le : k.natAbs ≤ 3 * (Q₂ - Q₁) / D + 1) :
    let Kmax := 3 * (Q₂ - Q₁) / D + 1
    let L := R₂ - R₁
    let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
    let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
    ‖∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
        (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
        weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
          (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
        kloosPhase (2 * h * k) q₂ q₁‖ ≤
      37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ)) *
        (4 * C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
          C_V * (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms Q₂ Q₂ D H U) := by
  intro Kmax L Jp Hset
  let B_uni : ℝ := 4 * C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
    C_V * (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
    vaughanMainTerms Q₂ Q₂ D H U
  have hBuni_nn : 0 ≤ B_uni := by
    have : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
    have := vaughanMainTerms_nonneg Q₂ Q₂ D H U
    dsimp only [B_uni]; positivity
  have hk_pos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
  set kabs := k.natAbs
  set Δ : ℕ := kabs * D / 4
  have hΔ_pos : 1 ≤ Δ := by
    have : 4 ≤ kabs * D := by simpa using Nat.mul_le_mul hk_pos hD
    dsimp only [Δ]; omega
  have hΔ_le : Δ ≤ kabs * D := Nat.div_le_self _ _
  have h4Δ_le : 4 * Δ ≤ kabs * D := Nat.mul_div_le _ _
  have h7Δ_ge : kabs * D ≤ 7 * Δ := by dsimp only [Δ]; omega
  set Nblk : ℕ := (Q₂ - Q₁) / Δ + 1
  let A (j : ℕ) : ℕ := Q₁ + j * Δ
  let B (j : ℕ) : ℕ := min Q₂ (Q₁ + (j + 1) * Δ)
  let Blk (j : ℕ) : Finset ℕ := Finset.Ioc (A j) (B j)
  have hcov : Finset.Ioc Q₁ Q₂ = (Finset.range Nblk).biUnion Blk := by
    ext q
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Blk, A, B, le_min_iff]
    constructor
    · rintro ⟨hlo, hhi⟩
      set j := (q - Q₁ - 1) / Δ
      have hj_lt : j < Nblk := by
        have : j ≤ (Q₂ - Q₁) / Δ := Nat.div_le_div_right (by omega)
        dsimp only [Nblk]; omega
      refine ⟨j, hj_lt, ?_, hhi, ?_⟩
      · have : j * Δ ≤ q - Q₁ - 1 := Nat.div_mul_le_self _ _
        omega
      · have hdm := Nat.div_add_mod (q - Q₁ - 1) Δ
        have hlt := Nat.mod_lt (q - Q₁ - 1) (by omega : 0 < Δ)
        have : q - Q₁ - 1 < (j + 1) * Δ := by
          have h1 : Δ * j + (q - Q₁ - 1) % Δ = q - Q₁ - 1 := hdm
          have h2 : (j + 1) * Δ = Δ * j + Δ := by ring
          omega
        omega
    · rintro ⟨j, _, h1, h2, _⟩; exact ⟨by omega, h2⟩
  have hpd : ((Finset.range Nblk : Set ℕ)).PairwiseDisjoint Blk := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Blk j₁) (Blk j₂)
    rw [Finset.disjoint_left]; intro q h1 h2
    have ha1 := Finset.mem_Ioc.mp h1
    have ha2 := Finset.mem_Ioc.mp h2
    dsimp only [A, B] at ha1 ha2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * Δ ≤ j₂ * Δ := Nat.mul_le_mul_right Δ hlt
      omega
    · have : (j₂ + 1) * Δ ≤ j₁ * Δ := Nat.mul_le_mul_right Δ hgt
      omega
  let Act := ((Finset.range Nblk) ×ˢ (Finset.range Nblk)).filter
    (fun p => p.1 ≠ p.2 ∧ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 18)
  let Cops := (Finset.range kabs).filter (fun b₀ => Nat.Coprime b₀ kabs)
  let BlkSum (j₁ j₂ b₀ : ℕ) : ℂ :=
    ∑ h ∈ Hset,
      ∑ q₁ ∈ (Blk j₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀),
        ∑ q₂ ∈ (Blk j₂).filter (fun q₂ => q₂.Prime ∧ q₂ % kabs = b₀),
          (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / kabs) then (1 : ℂ) else 0) *
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
            (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
          kloosPhase (2 * h * k) q₂ q₁
  have hSk_split :
      (∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
        (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
        weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
          (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
        kloosPhase (2 * h * k) q₂ q₁) =
      ∑ p ∈ Act, ∑ b₀ ∈ Cops, BlkSum p.1 p.2 b₀ := by
    let f_pair (q₁ q₂ : ℕ) : ℂ :=
      ∑ h ∈ Hset,
        (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / kabs) then (1 : ℂ) else 0) *
        weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
          (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
        kloosPhase (2 * h * k) q₂ q₁
    have hSk_f :
        (∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
          (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
          weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
            (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
          kloosPhase (2 * h * k) q₂ q₁) =
        ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % kabs = q₁ % kabs), f_pair q₁ q₂ := by
      dsimp only [f_pair]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q₁ _
      rw [Finset.sum_comm]
    have hJp_eq : Jp = (Finset.range Nblk).biUnion (fun j => (Blk j).filter Nat.Prime) := by
      dsimp only [Jp]; rw [hcov, Finset.filter_biUnion]
    have hpd_p : ((Finset.range Nblk : Set ℕ)).PairwiseDisjoint (fun j => (Blk j).filter Nat.Prime) :=
      fun j₁ hj₁ j₂ hj₂ hne => (hpd hj₁ hj₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hblk_zero : ∀ j₁ ∈ Finset.range Nblk, ∀ j₂ ∈ Finset.range Nblk,
        ¬ (j₁ ≠ j₂ ∧ Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ≤ 18) →
        ∀ q₁ ∈ (Blk j₁).filter Nat.Prime, ∀ q₂ ∈ (Blk j₂).filter Nat.Prime, f_pair q₁ q₂ = 0 := by
      intro j₁ _ j₂ _ hnot q₁ hq₁ q₂ hq₂
      have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1
      dsimp only [A, B] at h1 h2
      apply Finset.sum_eq_zero; intro h _
      rw [not_and_or, not_ne_iff, not_le] at hnot
      rcases hnot with rfl | hfar
      · have h1hi : q₁ ≤ Q₁ + (j₁ + 1) * Δ := h1.2.trans (min_le_right _ _)
        have h2hi : q₂ ≤ Q₁ + (j₁ + 1) * Δ := h2.2.trans (min_le_right _ _)
        have hstep_eq : (j₁ + 1) * Δ = j₁ * Δ + Δ := by ring
        have h12 : (q₁ : ℤ) - (q₂ : ℤ) ≤ (Δ : ℤ) := by omega
        have h21 : -(Δ : ℤ) ≤ (q₁ : ℤ) - (q₂ : ℤ) := by omega
        have habs : |((q₁ : ℝ) - (q₂ : ℝ))| ≤ (Δ : ℝ) := by
          rw [abs_le]; constructor
          · exact_mod_cast h21
          · exact_mod_cast h12
        have hu_le : ((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ)) ≤ 1 / 2 := by
          have h1 : |((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ)),
              ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have h4R : 4 * (Δ : ℝ) ≤ (kabs : ℝ) * (D : ℝ) := by exact_mod_cast h4Δ_le
            calc |((q₁ : ℝ) - (q₂ : ℝ))| / ((kabs : ℝ) * (D : ℝ))
                ≤ (Δ : ℝ) / (4 * (Δ : ℝ)) := div_le_div₀ (Nat.cast_nonneg _) habs (by positivity) h4R
              _ = 1 / 4 := by field_simp [show (Δ : ℝ) ≠ 0 by positivity]
              _ ≤ 1 / 2 := by norm_num
          exact (le_abs_self _).trans h1
        rw [weightKernel_eq_zero_of_le hu_le, mul_zero, zero_mul]
      · have hfar_abs : 18 * (Δ : ℝ) ≤ |((q₁ : ℝ) - (q₂ : ℝ))| := by
          rcases lt_or_gt_of_ne (show j₁ ≠ j₂ by omega) with hlt | hgt
          · have hgap : 19 ≤ j₂ - j₁ := by omega
            have h18 : (j₁ + 1) * Δ + 18 * Δ ≤ j₂ * Δ := by
              rw [← add_mul]; exact Nat.mul_le_mul_right Δ (by omega)
            have hq1_hi : q₁ ≤ Q₁ + (j₁ + 1) * Δ := h1.2.trans (min_le_right _ _)
            have : (18 * (Δ : ℝ)) ≤ (q₂ : ℝ) - (q₁ : ℝ) := by
              have hq : q₁ + 18 * Δ ≤ q₂ := by omega
              have : (q₁ : ℝ) + 18 * (Δ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hq
              linarith
            rw [abs_sub_comm]; exact this.trans (le_abs_self _)
          · have hgap : 19 ≤ j₁ - j₂ := by omega
            have h18 : (j₂ + 1) * Δ + 18 * Δ ≤ j₁ * Δ := by
              rw [← add_mul]; exact Nat.mul_le_mul_right Δ (by omega)
            have hq2_hi : q₂ ≤ Q₁ + (j₂ + 1) * Δ := h2.2.trans (min_le_right _ _)
            have hq : q₂ + 18 * Δ ≤ q₁ := by omega
            have : (18 * (Δ : ℝ)) ≤ (q₁ : ℝ) - (q₂ : ℝ) := by
              have : (q₂ : ℝ) + 18 * (Δ : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq
              linarith
            exact this.trans (le_abs_self _)
        have hu_abs : 5 / 2 ≤ |((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))| := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ)),
            ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h7R : (kabs : ℝ) * (D : ℝ) ≤ 7 * (Δ : ℝ) := by exact_mod_cast h7Δ_ge
          calc (5 / 2 : ℝ) ≤ (18 * (Δ : ℝ)) / (7 * (Δ : ℝ)) := by
                rw [le_div_iff₀ (by positivity)]; linarith
            _ ≤ |((q₁ : ℝ) - (q₂ : ℝ))| / ((kabs : ℝ) * (D : ℝ)) :=
                div_le_div₀ (by positivity) hfar_abs (by positivity) h7R
        rcases le_or_gt 0 (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hu_abs
          rw [weightKernel_eq_zero_of_ge hu_abs, mul_zero, zero_mul]
        · rw [weightKernel_eq_zero_of_le (by linarith), mul_zero, zero_mul]
    have hpair_eq : ∀ j₁ ∈ Finset.range Nblk, ∀ j₂ ∈ Finset.range Nblk,
        (∑ q₁ ∈ (Blk j₁).filter Nat.Prime,
          ∑ q₂ ∈ ((Blk j₂).filter Nat.Prime).filter (fun q₂ => q₂ % kabs = q₁ % kabs), f_pair q₁ q₂) =
        ∑ b₀ ∈ Cops, BlkSum j₁ j₂ b₀ := by
      intro j₁ _ j₂ _
      have hmaps : ∀ q₁ ∈ (Blk j₁).filter Nat.Prime, q₁ % kabs ∈ Cops := by
        intro q₁ hq₁
        have hpr : q₁.Prime := (Finset.mem_filter.mp hq₁).2
        have hgt : Q₁ < q₁ := by
          have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; dsimp only [A] at this; omega
        have hcop : Nat.Coprime q₁ kabs :=
          hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt q₁ (by omega)), ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop.gcd_eq_one
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl; intro b₀ _
      have hinner_eq : ∀ q₁ ∈ ((Blk j₁).filter Nat.Prime).filter (fun q₁ => q₁ % kabs = b₀),
          ∑ q₂ ∈ ((Blk j₂).filter Nat.Prime).filter (fun q₂ => q₂ % kabs = q₁ % kabs), f_pair q₁ q₂ =
          ∑ q₂ ∈ (Blk j₂).filter (fun q₂ => q₂.Prime ∧ q₂ % kabs = b₀), f_pair q₁ q₂ := by
        intro q₁ hq₁
        have hb : q₁ % kabs = b₀ := (Finset.mem_filter.mp hq₁).2
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext q₂; simp only [Finset.mem_filter, hb]; tauto
      rw [Finset.sum_congr rfl hinner_eq]
      have hfilt1 : ((Blk j₁).filter Nat.Prime).filter (fun q₁ => q₁ % kabs = b₀) =
          (Blk j₁).filter (fun q₁ => q₁.Prime ∧ q₁ % kabs = b₀) := by
        ext q₁; simp only [Finset.mem_filter]; tauto
      rw [hfilt1]
      dsimp only [BlkSum, f_pair]
      rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
    rw [hSk_f, hJp_eq, Finset.sum_biUnion hpd_p]
    have hstep : ∀ j₁ ∈ Finset.range Nblk,
        (∑ q₁ ∈ (Blk j₁).filter Nat.Prime,
          ∑ q₂ ∈ ((Finset.range Nblk).biUnion (fun j => (Blk j).filter Nat.Prime)).filter
              (fun q₂ => q₂ % kabs = q₁ % kabs), f_pair q₁ q₂) =
        ∑ j₂ ∈ Finset.range Nblk,
          if j₁ ≠ j₂ ∧ Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ≤ 18 then ∑ b₀ ∈ Cops, BlkSum j₁ j₂ b₀ else 0 := by
      intro j₁ hj₁
      have h1 : ∀ q₁ ∈ (Blk j₁).filter Nat.Prime,
          ∑ q₂ ∈ ((Finset.range Nblk).biUnion (fun j => (Blk j).filter Nat.Prime)).filter
              (fun q₂ => q₂ % kabs = q₁ % kabs), f_pair q₁ q₂ =
          ∑ j₂ ∈ Finset.range Nblk,
            ∑ q₂ ∈ ((Blk j₂).filter Nat.Prime).filter (fun q₂ => q₂ % kabs = q₁ % kabs), f_pair q₁ q₂ := by
        intro q₁ _
        rw [Finset.filter_biUnion, Finset.sum_biUnion (fun a ha b hb hab =>
          (hpd_p ha hb hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j₂ hj₂
      by_cases hact : j₁ ≠ j₂ ∧ Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ≤ 18
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hact)]
        exact hpair_eq j₁ hj₁ j₂ hj₂
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hact)]
        apply Finset.sum_eq_zero; intro q₁ hq₁
        apply Finset.sum_eq_zero; intro q₂ hq₂
        exact hblk_zero j₁ hj₁ j₂ hj₂ hact q₁ hq₁ q₂ (Finset.mem_filter.mp hq₂).1
    rw [Finset.sum_congr rfl hstep]
    dsimp only [Act]
    rw [Finset.sum_filter, Finset.sum_product]
  have hBlk_bd : ∀ p ∈ Act, ∀ b₀ ∈ Cops, ‖BlkSum p.1 p.2 b₀‖ ≤ B_uni := by
    intro p hp b₀ hb₀
    obtain ⟨hp_prod, hne_j, _⟩ := Finset.mem_filter.mp hp
    have hj1_mem := (Finset.mem_product.mp hp_prod).1
    have hj2_mem := (Finset.mem_product.mp hp_prod).2
    have hb0_lt : b₀ < kabs := Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1
    have hcop_b0 : Nat.Coprime b₀ kabs := (Finset.mem_filter.mp hb₀).2
    by_cases hAB1 : A p.1 < B p.1
    swap
    · have hempty : Blk p.1 = ∅ := Finset.Ioc_eq_empty hAB1
      dsimp only [BlkSum]; rw [hempty]; simp [hBuni_nn]
    by_cases hAB2 : A p.2 < B p.2
    swap
    · have hempty : Blk p.2 = ∅ := Finset.Ioc_eq_empty hAB2
      dsimp only [BlkSum]; rw [hempty]; simp [hBuni_nn]
    have hA1_geQ : Q₁ ≤ A p.1 := by dsimp only [A]; omega
    have hA2_geQ : Q₁ ≤ A p.2 := by dsimp only [A]; omega
    have hB1_leQ : B p.1 ≤ Q₂ := Nat.min_le_left _ _
    have hB2_leQ : B p.2 ≤ Q₂ := Nat.min_le_left _ _
    have hlen1 : B p.1 - A p.1 ≤ kabs * D := by
      have h1 : B p.1 ≤ Q₁ + (p.1 + 1) * Δ := Nat.min_le_right _ _
      have h2 : B p.1 - A p.1 ≤ Δ := by dsimp only [A]; rw [add_mul, one_mul] at h1; omega
      exact h2.trans hΔ_le
    have hlen2 : B p.2 - A p.2 ≤ kabs * D := by
      have h1 : B p.2 ≤ Q₁ + (p.2 + 1) * Δ := Nat.min_le_right _ _
      have h2 : B p.2 - A p.2 ≤ Δ := by dsimp only [A]; rw [add_mul, one_mul] at h1; omega
      exact h2.trans hΔ_le
    have hvar_p : (H : ℝ) * (kabs : ℝ) ^ 2 * (D : ℝ) ≤ (A p.1 : ℝ) ^ 2 * (A p.2 : ℝ) := by
      have hkR : (kabs : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hk_le
      have hA1R : (Q₁ : ℝ) ≤ (A p.1 : ℝ) := by exact_mod_cast hA1_geQ
      have hA2R : (Q₁ : ℝ) ≤ (A p.2 : ℝ) := by exact_mod_cast hA2_geQ
      calc (H : ℝ) * (kabs : ℝ) ^ 2 * (D : ℝ)
          ≤ (H : ℝ) * (Kmax : ℝ) ^ 2 * (D : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hkR 2) (Nat.cast_nonneg _))
              (Nat.cast_nonneg _)
        _ ≤ (Q₁ : ℝ) ^ 3 := hvar_Q1
        _ = (Q₁ : ℝ) ^ 2 * (Q₁ : ℝ) := by ring
        _ ≤ (A p.1 : ℝ) ^ 2 * (A p.2 : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hA1R 2) hA2R (Nat.cast_nonneg _) (by positivity)
    have h2Hk_p : 2 * H * kabs < A p.2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left (2 * H) hk_le) (lt_of_lt_of_le h2HK_lt hA2_geQ)
    have hbd := offdiag_single_block_bound (L := L) hCF hCV hFsep hVbd hk_pos hb0_lt hcop_b0
      hAB1 hAB2 (by omega) (hpd hj1_mem hj2_mem hne_j) hlen1 hlen2
      (by omega) (by dsimp only [L]; omega) hH hU (by omega) (by omega)
      (by omega) h2Hk_p (by omega) (by omega) (by omega) (by omega) (by omega) hR₀ hvar_p
    dsimp only at hbd
    change ‖∑ h ∈ Hset,
        ∑ q₁ ∈ (Finset.Ioc (A p.1) (B p.1)).filter (fun q₁ => q₁.Prime ∧ q₁ % k.natAbs = b₀),
          ∑ q₂ ∈ (Finset.Ioc (A p.2) (B p.2)).filter (fun q₂ => q₂.Prime ∧ q₂ % k.natAbs = b₀),
            (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
            weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
              (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
            kloosPhase (2 * h * k) q₂ q₁‖ ≤ B_uni
    refine hbd.trans ?_
    have hB1R : (B p.1 : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hB1_leQ
    have hB2R : (B p.2 : ℝ) ≤ (Q₂ : ℝ) := by exact_mod_cast hB2_leQ
    have hB1_pos : (0 : ℝ) < (B p.1 : ℝ) := by exact_mod_cast (show 0 < B p.1 by omega)
    have hB2_pos : (0 : ℝ) < (B p.2 : ℝ) := by exact_mod_cast (show 0 < B p.2 by omega)
    have hlog1 : Real.log (B p.1 : ℝ) ≤ Real.log (Q₂ : ℝ) := Real.log_le_log hB1_pos hB1R
    have hlog2 : Real.log (B p.2 : ℝ) ≤ Real.log (Q₂ : ℝ) := Real.log_le_log hB2_pos hB2R
    have hlog1_nn : 0 ≤ Real.log (B p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B p.1 by omega))
    have hlog2_nn : 0 ≤ Real.log (B p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ B p.2 by omega))
    have hL4 : (Real.log (B p.1 : ℝ) + Real.log (B p.2 : ℝ) + 4) ^ 4 ≤ (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hpow : (B p.1 : ℝ) ^ (1 / 1000 : ℝ) ≤ (Q₂ : ℝ) ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hB1R (by norm_num)
    have hvm : vaughanMainTerms (B p.1) (B p.2) D H U ≤ vaughanMainTerms Q₂ Q₂ D H U :=
      vaughanMainTerms_mono hB1_leQ hB2_leQ
    have hvm_nn := vaughanMainTerms_nonneg (B p.1) (B p.2) D H U
    dsimp only [B_uni]
    apply mul_le_mul _ hvm hvm_nn (by positivity)
    apply mul_le_mul _ hL4 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hAct_card : (Act.card : ℝ) ≤ 37 * (Nblk : ℝ) := by
    have hnat : Act.card ≤ 37 * Nblk := by
      calc Act.card = ∑ p ∈ (Finset.range Nblk) ×ˢ (Finset.range Nblk),
              if p.1 ≠ p.2 ∧ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 18 then 1 else 0 := by
            dsimp only [Act]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ j₁ ∈ Finset.range Nblk, ∑ j₂ ∈ Finset.range Nblk,
              if j₁ ≠ j₂ ∧ Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ≤ 18 then 1 else 0 := Finset.sum_product _ _ _
        _ ≤ ∑ _j₁ ∈ Finset.range Nblk, 37 := by
            apply Finset.sum_le_sum; intro j₁ _
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
            have hsub : (Finset.range Nblk).filter (fun j₂ => j₁ ≠ j₂ ∧ Int.natAbs ((j₁ : ℤ) - (j₂ : ℤ)) ≤ 18) ⊆
                Finset.Icc (j₁ - 18) (j₁ + 18) := by
              intro j₂ hj₂
              have h18 := (Finset.mem_filter.mp hj₂).2.2
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
        _ = 37 * Nblk := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    exact_mod_cast hnat
  have hCops_card : (Cops.card : ℝ) ≤ (kabs : ℝ) := by
    have h1 : Cops.card ≤ kabs :=
      (Finset.card_filter_le (Finset.range kabs) (fun b₀ => Nat.Coprime b₀ kabs)).trans
        (by rw [Finset.card_range])
    exact_mod_cast h1
  have hNk_le : (Nblk : ℝ) * (kabs : ℝ) ≤ 8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ) := by
    have hN_le : (Nblk : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) / (Δ : ℝ) + 1 := by
      dsimp only [Nblk]; push_cast
      have : (((Q₂ - Q₁) / Δ : ℕ) : ℝ) ≤ ((Q₂ - Q₁ : ℕ) : ℝ) / (Δ : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (Q₂ - Q₁) Δ
      linarith
    have h7R : (kabs : ℝ) * (D : ℝ) ≤ 7 * (Δ : ℝ) := by exact_mod_cast h7Δ_ge
    have hΔ_inv : (kabs : ℝ) / (Δ : ℝ) ≤ 8 / (D : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hkR : (kabs : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hk_le
    calc (Nblk : ℝ) * (kabs : ℝ)
        ≤ (((Q₂ - Q₁ : ℕ) : ℝ) / (Δ : ℝ) + 1) * (kabs : ℝ) := mul_le_mul_of_nonneg_right hN_le (Nat.cast_nonneg _)
      _ = ((Q₂ - Q₁ : ℕ) : ℝ) * ((kabs : ℝ) / (Δ : ℝ)) + (kabs : ℝ) := by ring
      _ ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * (8 / (D : ℝ)) + (Kmax : ℝ) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hΔ_inv (Nat.cast_nonneg _)) hkR
      _ = 8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ) := by ring
  rw [hSk_split]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)).trans ?_
  calc ∑ p ∈ Act, ∑ b₀ ∈ Cops, ‖BlkSum p.1 p.2 b₀‖
      ≤ ∑ _p ∈ Act, ∑ _b₀ ∈ Cops, B_uni :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun b₀ hb₀ => hBlk_bd p hp b₀ hb₀
    _ = (Act.card : ℝ) * (Cops.card : ℝ) * B_uni := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (37 * (Nblk : ℝ)) * (kabs : ℝ) * B_uni := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul hAct_card hCops_card (Nat.cast_nonneg _) (by positivity)) hBuni_nn
    _ = 37 * ((Nblk : ℝ) * (kabs : ℝ)) * B_uni := by ring
    _ ≤ 37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ)) * B_uni :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNk_le (by norm_num)) hBuni_nn

/-- Full off-diagonal W^{Err1, off} bound combining diff_reciprocity_eC, k-grouping,
disjoint block partitioning of (Q1, Q2], parity separation, uniform Fourier separation,
and Vaughan Type I/II trilinear Kloosterman bounds. -/
theorem dispersion_W_off_err1_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R₁ R₂ Q₁ Q₂ D H U : ℕ) (R₀ : ℝ),
      4 ≤ D → R₁ < R₂ → Q₁ < Q₂ → Q₂ < 2 * Q₁ → 0 ≤ R₀ →
      1 ≤ H → 2 ≤ U → U * U < Q₁ → 3 * D < Q₁ →
      let Kmax := 3 * (Q₂ - Q₁) / D + 1
      Kmax < Q₁ → 2 * H * Kmax < Q₁ →
      (H : ℝ) * (Kmax : ℝ) ^ 2 * (D : ℝ) ≤ (Q₁ : ℝ) ^ 3 → H ≤ Q₁ →
      let L := R₂ - R₁
      let Jp := (Finset.Ioc Q₁ Q₂).filter Nat.Prime
      let Dsupp := (Finset.Icc 1 (3 * D)).filter Odd
      let Hset := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0)
      ‖(((L : ℝ) / (D : ℝ) : ℝ) : ℂ) *
        ∑ d ∈ Dsupp,
          ∑ q₁ ∈ Jp, ∑ _q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
            ∑ h ∈ Hset,
              weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
                kloosPhase (2 * h) q₁ d‖ ≤
        C * ((L : ℝ) / (D : ℝ)) *
          (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
           (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
             (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
             (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
             vaughanMainTerms Q₂ Q₂ D H U) := by
  obtain ⟨C₀, _, _, hC₀, _, _, hwk_bd⟩ := weightKernel_deriv_bounds
  obtain ⟨C_F, hCF, hFsep⟩ := weightKernel_fourier_separation
  obtain ⟨C_V, hCV, hVbd⟩ := vaughan_trilinear_prime_bound
  let C_tot : ℝ := max (288 * C₀) (100000 * C_F * C_V)
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, ?_⟩
  intro R₁ R₂ Q₁ Q₂ D H U R₀ hD hR hQ hQ2lt hR₀ hH hU hU2 hQ_gt Kmax
    hKmax_lt h2HK_lt hvar_Q1 hH_le L Jp Dsupp Hset
  -- Factor out the positive real prefactor L / D.
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
    have : 0 < L := by dsimp only [L]; omega
    positivity)]
  let S_orig : ℂ := ∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
    ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
      kloosPhase (2 * h) q₁ d
  let S_rec : ℂ := ∑ d ∈ Dsupp, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ ≠ q₁ ∧ q₂ % d = q₁ % d),
    ∑ h ∈ Hset, weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ)) ((d : ℝ) / (D : ℝ)) *
      kloosPhase (2 * h * (((q₁ : ℤ) - (q₂ : ℤ)) / (d : ℤ))) q₂ q₁
  have hstrip : ‖S_orig - S_rec‖ ≤
      288 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) :=
    offdiag_phase_strip_bound hC₀ (fun α β u => (hwk_bd α β u).1) hD hR hQ hH hQ_gt
  -- Group S_rec by k in Kset = (Icc (-Kmax) Kmax).filter (. != 0).
  let Kset : Finset ℤ := (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).filter (fun k : ℤ => k ≠ 0)
  let S_k (k : ℤ) : ℂ :=
    ∑ h ∈ Hset, ∑ q₁ ∈ Jp, ∑ q₂ ∈ Jp.filter (fun q₂ => q₂ % k.natAbs = q₁ % k.natAbs),
      (if Odd (Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) / k.natAbs) then (1 : ℂ) else 0) *
      weightKernel ((h : ℝ) * (L : ℝ) / (D : ℝ)) ((h : ℝ) * R₀ / (D : ℝ))
        (((q₁ : ℝ) - (q₂ : ℝ)) / ((k : ℝ) * (D : ℝ))) *
      kloosPhase (2 * h * k) q₂ q₁
  have hSrec_eq : S_rec = ∑ k ∈ Kset, S_k k := offdiag_k_regroup hD
  -- Bound each S_k k via block partition + residue class b0 + offdiag_single_block_bound.
  let B_uni : ℝ := 4 * C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
    C_V * (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
    vaughanMainTerms Q₂ Q₂ D H U
  have hBuni_nn : 0 ≤ B_uni := by
    have : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
    have := vaughanMainTerms_nonneg Q₂ Q₂ D H U
    dsimp only [B_uni]; positivity
  have hper_k : ∀ k ∈ Kset,
      ‖S_k k‖ ≤ 37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ)) * B_uni := by
    intro k hk_mem
    have hk_ne : k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hk_le : k.natAbs ≤ Kmax := by have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1; omega
    exact offdiag_single_k_bound hCF hCV hFsep hVbd hD hR hQ hQ2lt hR₀ hH hU hU2 hQ_gt
      hKmax_lt h2HK_lt hvar_Q1 hH_le hk_ne hk_le
  -- Sum over k in Kset (card <= 2 * Kmax) and combine with hstrip.
  have hKset_card : (Kset.card : ℝ) ≤ 2 * (Kmax : ℝ) := by
    have hsub : Kset ⊆ (Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ)).erase 0 := fun k hk =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hk).1⟩
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(Kmax : ℤ)) (Kmax : ℤ) :=
      Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg Kmax), Nat.cast_nonneg Kmax⟩
    have hc : Kset.card ≤ 2 * Kmax := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, Int.card_Icc] at h1; omega
    exact_mod_cast hc
  have hKmax_le : (Kmax : ℝ) ≤ 3 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) := by
    dsimp only [Kmax]; push_cast
    have hdiv : ((3 * (Q₂ - Q₁) / D : ℕ) : ℝ) ≤ 3 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.div_mul_le_self (3 * (Q₂ - Q₁)) D)
    linarith
  have hSrec_bd : ‖S_rec‖ ≤ 100000 * C_F * C_V *
      (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
      (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
      (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
      vaughanMainTerms Q₂ Q₂ D H U := by
    rw [hSrec_eq]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hper_k)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    set Xq := ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1
    have hXq_nn : 0 ≤ Xq := by dsimp only [Xq]; positivity
    have hfac1 : (Kset.card : ℝ) ≤ 6 * Xq := by linarith
    have hfac2 : 8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ) ≤ 11 * Xq := by
      have h8 : 8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) = 8 * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ)) := mul_div_assoc _ _ _
      dsimp only [Xq]; linarith
    have hprod : (Kset.card : ℝ) * (37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ))) ≤ 2500 * Xq ^ 2 := by
      calc (Kset.card : ℝ) * (37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ)))
          ≤ (6 * Xq) * (37 * (11 * Xq)) :=
            mul_le_mul hfac1 (mul_le_mul_of_nonneg_left hfac2 (by norm_num)) (by positivity) (by positivity)
        _ = 2442 * Xq ^ 2 := by ring
        _ ≤ 2500 * Xq ^ 2 := by linarith [sq_nonneg Xq]
    calc (Kset.card : ℝ) * (37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ)) * B_uni)
        = ((Kset.card : ℝ) * (37 * (8 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + (Kmax : ℝ)))) * B_uni := by ring
      _ ≤ (2500 * Xq ^ 2) * B_uni := mul_le_mul_of_nonneg_right hprod hBuni_nn
      _ ≤ 100000 * C_F * C_V * Xq ^ 2 * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
            (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
            vaughanMainTerms Q₂ Q₂ D H U := by
          dsimp only [B_uni]
          set Mrest := C_F * C_V * Xq ^ 2 * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
            (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
            vaughanMainTerms Q₂ Q₂ D H U
          have hMrest_nn : 0 ≤ Mrest := by
            have : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
            have := vaughanMainTerms_nonneg Q₂ Q₂ D H U
            dsimp only [Mrest]; positivity
          have hL : (2500 * Xq ^ 2) * (4 * C_F * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
              C_V * (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
              vaughanMainTerms Q₂ Q₂ D H U) = 10000 * Mrest := by dsimp only [Mrest]; ring
          have hR : 100000 * C_F * C_V * Xq ^ 2 * (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
              (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
              vaughanMainTerms Q₂ Q₂ D H U = 100000 * Mrest := by dsimp only [Mrest]; ring
          rw [hL, hR]; linarith
  have hSorig_bd : ‖S_orig‖ ≤ C_tot *
      (((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ) +
       (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
         (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
         (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
         vaughanMainTerms Q₂ Q₂ D H U) := by
    have htri : ‖S_orig‖ ≤ ‖S_orig - S_rec‖ + ‖S_rec‖ := by
      simpa [sub_add_cancel] using norm_add_le (S_orig - S_rec) S_rec
    have hC1 : 288 * C₀ ≤ C_tot := le_max_left _ _
    have hC2 : 100000 * C_F * C_V ≤ C_tot := le_max_right _ _
    set T1 := ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) * (H : ℝ) ^ 2 / (Q₁ : ℝ)
    set T2 := (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
      (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
      (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
      vaughanMainTerms Q₂ Q₂ D H U
    have hT1_nn : 0 ≤ T1 := by dsimp only [T1]; positivity
    have hT2_nn : 0 ≤ T2 := by
      have : 0 ≤ Real.log (Q₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂ by omega))
      have := vaughanMainTerms_nonneg Q₂ Q₂ D H U
      dsimp only [T2]; positivity
    have h1 : ‖S_orig - S_rec‖ ≤ C_tot * T1 := by
      refine hstrip.trans ?_
      have heq : 288 * C₀ * ((Q₂ - Q₁ : ℕ) : ℝ) * (3 * ((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) *
          (H : ℝ) ^ 2 / (Q₁ : ℝ) = (288 * C₀) * T1 := by dsimp only [T1]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hC1 hT1_nn
    have h2 : ‖S_rec‖ ≤ C_tot * T2 := by
      refine hSrec_bd.trans ?_
      have heq : 100000 * C_F * C_V * (((Q₂ - Q₁ : ℕ) : ℝ) / (D : ℝ) + 1) ^ 2 *
          (1 + (H : ℝ) * ((L : ℝ) + R₀) / (D : ℝ)) ^ 2 *
          (Q₂ : ℝ) ^ (1 / 1000 : ℝ) * (2 * Real.log (Q₂ : ℝ) + 4) ^ 4 *
          vaughanMainTerms Q₂ Q₂ D H U = (100000 * C_F * C_V) * T2 := by dsimp only [T2]; ring
      rw [heq]; exact mul_le_mul_of_nonneg_right hC2 hT2_nn
    linarith
  change ((L : ℝ) / (D : ℝ)) * ‖S_orig‖ ≤ _
  calc ((L : ℝ) / (D : ℝ)) * ‖S_orig‖
      ≤ ((L : ℝ) / (D : ℝ)) * (C_tot * _) := mul_le_mul_of_nonneg_left hSorig_bd (by positivity)
    _ = C_tot * ((L : ℝ) / (D : ℝ)) * _ := by ring

end SwitchSqrt
