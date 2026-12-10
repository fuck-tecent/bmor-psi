import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationProgressionThreshold.MomentAndThreshold

namespace KcDevProgSqrt

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle AddCircle KcDeviation
open scoped BigOperators Classical

noncomputable section

/-- Additive energy of order `2j` over `ℤ`. -/
def energy (j : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B),
      if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0

/-- Additive energy of order `2j` over `ℕ`. -/
def energyNat (j : ℕ) (B' : Finset ℕ) : ℝ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin j => B'),
    ∑ g ∈ Fintype.piFinset (fun _ : Fin j => B'),
      if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0

lemma energyNat_eq_energy_of_nonneg (j : ℕ) (B : Finset ℤ) (hB : ∀ z ∈ B, 0 ≤ z) :
    (B.image Int.toNat).card = B.card ∧ energyNat j (B.image Int.toNat) = energy j B := by
  have hinj : Set.InjOn Int.toNat (B : Set ℤ) := by
    intro x hx y hy hxy
    have hx0 := hB x hx
    have hy0 := hB y hy
    omega
  have hcard : (B.image Int.toNat).card = B.card := Finset.card_image_of_injOn hinj
  refine ⟨hcard, ?_⟩
  let B' := B.image Int.toNat
  let T := Fintype.piFinset (fun _ : Fin j => B)
  let T' := Fintype.piFinset (fun _ : Fin j => B')
  let φ : (Fin j → ℤ) → (Fin j → ℕ) := fun f i => (f i).toNat
  have hφ_mem : ∀ f ∈ T, φ f ∈ T' := by
    intro f hf
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_image_of_mem Int.toNat (Fintype.mem_piFinset.mp hf i)
  have hφ_inj : ∀ f₁ ∈ T, ∀ f₂ ∈ T, φ f₁ = φ f₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    funext i
    have h1 := Fintype.mem_piFinset.mp hf₁ i
    have h2 := Fintype.mem_piFinset.mp hf₂ i
    exact hinj h1 h2 (congrFun heq i)
  have hφ_surj : ∀ f' ∈ T', ∃ f ∈ T, φ f = f' := by
    intro f' hf'
    refine ⟨fun i => (f' i : ℤ), Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
    · obtain ⟨z, hz, hz_eq⟩ := Finset.mem_image.mp (Fintype.mem_piFinset.mp hf' i)
      have hz0 := hB z hz
      have hcast : (f' i : ℤ) = z := by rw [← hz_eq]; exact Int.toNat_of_nonneg hz0
      rwa [hcast]
    · funext i
      exact Int.toNat_natCast (f' i)
  have hsum_iff : ∀ f ∈ T, ∀ g ∈ T,
      (∑ i : Fin j, φ f i) = (∑ i : Fin j, φ g i) ↔ (∑ i : Fin j, f i) = (∑ i : Fin j, g i) := by
    intro f hf g hg
    have hf_cast : ((∑ i : Fin j, φ f i : ℕ) : ℤ) = ∑ i : Fin j, f i := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Int.toNat_of_nonneg (hB (f i) (Fintype.mem_piFinset.mp hf i))
    have hg_cast : ((∑ i : Fin j, φ g i : ℕ) : ℤ) = ∑ i : Fin j, g i := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Int.toNat_of_nonneg (hB (g i) (Fintype.mem_piFinset.mp hg i))
    rw [← hf_cast, ← hg_cast]
    exact ⟨fun h => by rw [h], fun h => Nat.cast_injective h⟩
  unfold energyNat energy
  symm
  refine Finset.sum_bij (fun f _ => φ f) hφ_mem hφ_inj (fun f' hf' => let ⟨f, hf, he⟩ := hφ_surj f' hf'; ⟨f, hf, he⟩) fun f hf => ?_
  refine Finset.sum_bij (fun g _ => φ g) hφ_mem hφ_inj (fun g' hg' => let ⟨g, hg, he⟩ := hφ_surj g' hg'; ⟨g, hg, he⟩) fun g hg => ?_
  simp only [hsum_iff f hf g hg]

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (u : Finset ℕ) (f : ℕ → α → β) (hf : ∀ i ∈ u, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ u, f i x) := by
  induction u using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_sum_finset {a b : ℝ} (u : Finset ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ i ∈ u, Continuous (f i)) :
    ∫ t in a..b, (∑ i ∈ u, f i t) = ∑ i ∈ u, ∫ t in a..b, f i t := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := (hf i (Finset.mem_insert_self i s)).intervalIntegrable (μ := volume) a b
    have h2 := (continuous_sum_finset s f fun j hj => hf j (Finset.mem_insert_of_mem hj)).intervalIntegrable (μ := volume) a b
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integrable_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Finset ℕ) (f : ℕ → α → ℂ) (hf : ∀ i ∈ u, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ u, f i x) μ := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Finset ℕ) (f : ℕ → α → ℂ) (hf : ∀ i ∈ u, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ u, f i x) ∂μ = ∑ i ∈ u, ∫ x, f i x ∂μ := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := integrable_sum_finset s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [MeasureTheory.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Parseval on `[0, 1 / k]` for a `1 / k`-periodic trigonometric polynomial `∑ s ∈ S, c s * exp (-2πi s t)`. -/
private lemma trig_poly_parseval_period_gen (S : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hdvd : ∀ s ∈ S, k ∣ s) (c : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
      ‖∑ s ∈ S, c s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ))‖ ^ 2 =
    ((k : ℝ))⁻¹ * ∑ s ∈ S, ‖c s‖ ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hterm_cont (n m : ℕ) : Continuous (fun t : ℝ =>
      (c n * starRingEnd ℂ (c m)) *
      Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  have horth (n m : ℕ) (hn : n ∈ S) (hm : m ∈ S) :
      ∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
      if n = m then ((1 / (k : ℝ) : ℝ) : ℂ) else 0 := by
    by_cases hnm : n = m
    · subst hnm
      simp [intervalIntegral.integral_const]
    · rw [ite_eq_right hnm]
      set dZ : ℤ := (m : ℤ) - (n : ℤ)
      have hdZ_ne : dZ ≠ 0 := by
        intro h0
        exact hnm (by omega)
      obtain ⟨qn, hqn⟩ := hdvd n hn
      obtain ⟨qm, hqm⟩ := hdvd m hm
      have hdZ_div : dZ = ((qm : ℤ) - (qn : ℤ)) * (k : ℤ) := by
        dsimp only [dZ]
        rw [hqm, hqn]
        push_cast; ring
      set α : ℂ := 2 * Real.pi * Complex.I * (dZ : ℂ)
      have hα_ne : α ≠ 0 := by
        dsimp only [α]
        have h1 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
        have h2 : (dZ : ℂ) ≠ 0 := by exact_mod_cast hdZ_ne
        exact mul_ne_zero (mul_ne_zero h1 Complex.I_ne_zero) h2
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / (k : ℝ)),
          HasDerivAt (fun x : ℝ => Complex.exp (α * (x : ℂ)) / α) (Complex.exp (α * (t : ℂ))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
        have h2 := h1.cexp.div_const α
        simpa [mul_div_cancel_right₀ _ hα_ne] using h2
      have hcont : Continuous (fun t : ℝ => Complex.exp (α * (t : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (μ := volume) 0 (1 / (k : ℝ)))
      change ∫ t in (0 : ℝ)..(1 / (k : ℝ)), Complex.exp (α * (t : ℂ)) = 0
      rw [hftc]
      have hexp1 : Complex.exp (α * ((1 / (k : ℝ) : ℝ) : ℂ)) = 1 := by
        have harg : α * ((1 / (k : ℝ) : ℝ) : ℂ) = (((qm : ℤ) - (qn : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [α]
          have hdZ_c : (dZ : ℂ) = (((qm : ℤ) - (qn : ℤ) : ℤ) : ℂ) * (k : ℂ) := by exact_mod_cast hdZ_div
          have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
          rw [hdZ_c]
          push_cast
          field_simp [hk_ne]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
  have hnorm_expand (t : ℝ) :
      ((‖∑ n ∈ S, c n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S,
        (c n * starRingEnd ℂ (c m)) *
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (-2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)) =
        2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    calc c n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (c m) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))
        = (c n * starRingEnd ℂ (c m)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
           Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) := by ring
      _ = (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast; ring
  have hC_int :
      ((∫ t in (0 : ℝ)..(1 / (k : ℝ)),
        ‖∑ n ∈ S, c n * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((((k : ℝ))⁻¹ * ∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hnorm_expand]
    have hsum_int : ∀ (u : Finset ℕ) (f : ℕ → ℝ → ℂ),
        (∀ i ∈ u, Continuous (f i)) →
        ∫ t in (0 : ℝ)..(1 / (k : ℝ)), (∑ i ∈ u, f i t) =
        ∑ i ∈ u, ∫ t in (0 : ℝ)..(1 / (k : ℝ)), f i t :=
      fun u f hf => intervalIntegral_sum_finset u f hf
    have hcont_inner (n : ℕ) : Continuous (fun t : ℝ => ∑ m ∈ S,
        (c n * starRingEnd ℂ (c m)) *
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))) :=
      continuous_sum_finset S _ fun m _ => hterm_cont n m
    rw [hsum_int S _ (fun n _ => hcont_inner n)]
    have hinner_eq (n : ℕ) (hn : n ∈ S) :
        (∫ t in (0 : ℝ)..(1 / (k : ℝ)), ∑ m ∈ S,
          (c n * starRingEnd ℂ (c m)) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
        ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsum_int S _ (fun m _ => hterm_cont n m)]
      have hterm_int (m : ℕ) (hm : m ∈ S) :
          (∫ t in (0 : ℝ)..(1 / (k : ℝ)),
            (c n * starRingEnd ℂ (c m)) *
            Complex.exp (2 * Real.pi * Complex.I * (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
          if n = m then ((1 / (k : ℝ) : ℝ) : ℂ) * ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
        rw [intervalIntegral.integral_const_mul, horth n m hn hm]
        split_ifs with hnm
        · subst hnm
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
        · simp
      rw [Finset.sum_congr rfl hterm_int]
      simp [hn]
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum]
    push_cast
    simp_rw [← Complex.ofReal_pow]
    ring
  exact Complex.ofReal_injective hC_int

/-- Elementary Cauchy-Schwarz for nonnegative integrable functions on a measure space. -/
private lemma integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
  have hC : 0 ≤ C := MeasureTheory.integral_nonneg (fun x => mul_nonneg (hf0 x) (hg0 x))
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have hpt : ∀ x, 0 ≤ t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 := fun x => by
      have : t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2 = (t * f x - g x) ^ 2 := by ring
      rw [this]; exact sq_nonneg _
    have hge : 0 ≤ ∫ x, (t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2) ∂μ :=
      MeasureTheory.integral_nonneg (μ := μ) hpt
    have h1 := MeasureTheory.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2
    have h2 := MeasureTheory.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t))
    have h3 := MeasureTheory.integral_const_mul (μ := μ) (t ^ 2) (fun x => (f x) ^ 2)
    have h4 := MeasureTheory.integral_const_mul (μ := μ) (2 * t) (fun x => f x * g x)
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    linarith
  by_cases hA0 : A = 0
  · have hC0 : C = 0 := by
      by_contra hne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
      have h1 := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
      linarith
    rw [hC0, hA0]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have h1 := hquad (C / A)
    have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [h2] at h1
    have h3 : C ^ 2 / A ≤ B := by linarith
    have := (div_le_iff₀ hApos).mp h3
    linarith

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, (f x) ^ 2) * (∫ x in a..b, (g x) ^ 2) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_mul_sq_le hf0 hg0
    ((hf.pow 2).integrableOn_Ioc) ((hg.pow 2).integrableOn_Ioc) ((hf.mul hg).integrableOn_Ioc)

/-- Weighted Hölder inequality via Young's inequality: `(∫ w u)^j ≤ (∫ w u^j) (∫ w)^(j-1)`. -/
private lemma integral_weighted_holder_pow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w u : α → ℝ} (j : ℕ) (hj : 1 ≤ j)
    (hw0 : ∀ x, 0 ≤ w x) (hu0 : ∀ x, 0 ≤ u x)
    (hw : Integrable w μ) (hwu : Integrable (fun x => w x * u x) μ)
    (hwuj : Integrable (fun x => w x * (u x) ^ j) μ) :
    (∫ x, w x * u x ∂μ) ^ j ≤ (∫ x, w x * (u x) ^ j ∂μ) * (∫ x, w x ∂μ) ^ (j - 1) := by
  rcases eq_or_lt_of_le hj with rfl | hj2
  · simp
  set A := ∫ x, w x * (u x) ^ j ∂μ
  set B := ∫ x, w x ∂μ
  set C := ∫ x, w x * u x ∂μ
  have hA0 : 0 ≤ A := MeasureTheory.integral_nonneg fun x => mul_nonneg (hw0 x) (pow_nonneg (hu0 x) j)
  have hB0 : 0 ≤ B := MeasureTheory.integral_nonneg hw0
  have hC0 : 0 ≤ C := MeasureTheory.integral_nonneg fun x => mul_nonneg (hw0 x) (hu0 x)
  by_cases hA_eq : A = 0
  · have hae : (fun x => w x * (u x) ^ j) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hw0 x) (pow_nonneg (hu0 x) j)) hwuj).mp hA_eq
    have hae_wu : (fun x => w x * u x) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      rcases mul_eq_zero.mp hx with hwx | hux
      · simp [hwx]
      · have hux0 : u x = 0 := by
          by_contra hne
          exact pow_ne_zero j hne hux
        simp [hux0]
    have hC_eq : C = 0 := by
      change ∫ x, w x * u x ∂μ = 0
      simpa using MeasureTheory.integral_congr_ae hae_wu
    rw [hC_eq, zero_pow (by omega), hA_eq, zero_mul]
  by_cases hB_eq : B = 0
  · have hae : w =ᵐ[μ] 0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg hw0 hw).mp hB_eq
    have hae_wu : (fun x => w x * u x) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      simp [hx]
    have hC_eq : C = 0 := by
      change ∫ x, w x * u x ∂μ = 0
      simpa using MeasureTheory.integral_congr_ae hae_wu
    rw [hC_eq, zero_pow (by omega), hB_eq, zero_pow (by omega), mul_zero]
  have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_eq)
  have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB_eq)
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hp : 0 ≤ (1 : ℝ) / (j : ℝ) := by positivity
  have hq : 0 ≤ ((j - 1 : ℕ) : ℝ) / (j : ℝ) := by positivity
  have hpq : (1 : ℝ) / (j : ℝ) + ((j - 1 : ℕ) : ℝ) / (j : ℝ) = 1 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
    field_simp [hjR.ne']
    ring
  set D : ℝ := A ^ ((1 : ℝ) / (j : ℝ)) * B ^ (((j - 1 : ℕ) : ℝ) / (j : ℝ))
  have hDpos : 0 < D := mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
  have hpt : ∀ x, w x * u x / D ≤
      ((1 : ℝ) / (j : ℝ)) * (w x * (u x) ^ j / A) + (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (w x / B) := by
    intro x
    have hy := Real.geom_mean_le_arith_mean2_weighted hp hq
      (div_nonneg (pow_nonneg (hu0 x) j) hApos.le) (inv_nonneg.mpr hBpos.le) hpq
    have hL : ((u x) ^ j / A) ^ ((1 : ℝ) / (j : ℝ)) * (B⁻¹) ^ (((j - 1 : ℕ) : ℝ) / (j : ℝ)) = u x / D := by
      rw [Real.div_rpow (pow_nonneg (hu0 x) j) hApos.le,
        ← Real.rpow_natCast (u x) j, ← Real.rpow_mul (hu0 x),
        mul_one_div_cancel hjR.ne', Real.rpow_one, Real.inv_rpow hBpos.le]
      dsimp only [D]
      field_simp [hApos.ne', hBpos.ne', (Real.rpow_pos_of_pos hApos _).ne', (Real.rpow_pos_of_pos hBpos _).ne']
    rw [hL] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (hw0 x)
    calc w x * u x / D = w x * (u x / D) := by ring
      _ ≤ w x * (1 / (j : ℝ) * ((u x) ^ j / A) + ((j - 1 : ℕ) : ℝ) / (j : ℝ) * B⁻¹) := hmul
      _ = ((1 : ℝ) / (j : ℝ)) * (w x * (u x) ^ j / A) + (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (w x / B) := by
          rw [div_eq_mul_inv (w x) B]; ring
  have hintL : Integrable (fun x => w x * u x / D) μ := hwu.div_const D
  have hintR1 : Integrable (fun x => ((1 : ℝ) / (j : ℝ)) * (w x * (u x) ^ j / A)) μ :=
    (hwuj.div_const A).const_mul _
  have hintR2 : Integrable (fun x => (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (w x / B)) μ :=
    (hw.div_const B).const_mul _
  have hmono := MeasureTheory.integral_mono hintL (hintR1.add hintR2) hpt
  have hadd_int := MeasureTheory.integral_add hintR1 hintR2
  rw [MeasureTheory.integral_div] at hmono
  change C / D ≤ ∫ x, ((1 : ℝ) / (j : ℝ) * (w x * (u x) ^ j / A) + ((j - 1 : ℕ) : ℝ) / (j : ℝ) * (w x / B)) ∂μ at hmono
  rw [hadd_int, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_div, MeasureTheory.integral_div] at hmono
  change C / D ≤ ((1 : ℝ) / (j : ℝ)) * (A / A) + (((j - 1 : ℕ) : ℝ) / (j : ℝ)) * (B / B) at hmono
  rw [div_self hApos.ne', div_self hBpos.ne', mul_one, mul_one, hpq] at hmono
  have hCD : C ≤ D := (div_le_one hDpos).mp hmono
  have hpow := pow_le_pow_left₀ hC0 hCD j
  have hDj : D ^ j = A * B ^ (j - 1) := by
    dsimp only [D]
    rw [mul_pow, ← Real.rpow_natCast (A ^ _), ← Real.rpow_mul hApos.le,
      one_div_mul_cancel hjR.ne', Real.rpow_one,
      ← Real.rpow_natCast (B ^ _), ← Real.rpow_mul hBpos.le,
      div_mul_cancel₀ _ hjR.ne', Real.rpow_natCast]
  rwa [hDj] at hpow

/-- Pointwise upper bound on `‖circleDiscrepancy N x‖^2`. -/
private lemma circleDiscrepancy_norm_sq_bounded {N : ℝ} (hN : 3 ≤ N) :
    ∃ MD : ℝ, ∀ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ≤ MD := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let MF : ℝ := ∑' n : ℕ, ‖mangoldtWeight N n‖
  refine ⟨(MF + N) ^ 2, fun x => ?_⟩
  have hF : ‖positiveFrequencySeries (mangoldtWeight N) x‖ ≤ MF := by
    unfold positiveFrequencySeries
    have hs : Summable (fun n : ℕ => ‖mangoldtWeight N n * fourier (n : ℤ) x‖) := by
      simpa [norm_mul] using mangoldtWeight_summable hN1
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    refine hs.tsum_le_tsum (fun n => by simp) (mangoldtWeight_summable hN1)
  have hJ : ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ≤ N := by
    have hQ0 : (0 : ℝ) ≤ (arcQ N : ℝ) := Nat.cast_nonneg _
    have hsmall := two_mul_arcQ_sq_lt hN
    by_cases hmem : ∃ i ∈ majorArcIndices (arcQ N), |arcCoordinate i x| ≤ arcWidth N (arcQ N) i.1
    · obtain ⟨i, hi, hm⟩ := hmem
      rw [arcModel_eq_of_mem (majorProfile N) hN0 hQ0 hsmall x hi hm]
      unfold majorProfile
      rw [norm_div, norm_div]
      have hμ : ‖((moebius i.1 : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := i.1)
      have hi1 : 1 ≤ i.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1).1
      have hφ : (1 : ℝ) ≤ (i.1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hi1
      have hφn : ‖(i.1.totient : ℂ)‖ = (i.1.totient : ℝ) := by simp
      have hden : N⁻¹ ≤ ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ := by
        have hre : (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re = N⁻¹ := by
          simp [Complex.mul_re]
        calc N⁻¹ = |(((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re| := by
              rw [hre, abs_of_pos (inv_pos.mpr hN0)]
          _ ≤ _ := Complex.abs_re_le_norm _
      rw [hφn]
      calc ‖((moebius i.1 : ℤ) : ℂ)‖ / (i.1.totient : ℝ) /
            ‖((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖
          ≤ 1 / N⁻¹ := div_le_div₀ zero_le_one ((div_le_one (by linarith)).mpr (by linarith))
            (inv_pos.mpr hN0) hden
        _ = N := by simp
    · push Not at hmem
      rw [arcModel_eq_zero_of_not_mem (majorProfile N) x hmem, norm_zero]
      linarith
  have hsub : ‖circleDiscrepancy N x‖ ≤ MF + N := (norm_sub_le _ _).trans (by linarith)
  exact pow_le_pow_left₀ (norm_nonneg _) hsub 2

set_option maxHeartbeats 1200000 in
/-- Higher-power Sobolev + TranslatedGrid bound on `∫ ‖D‖^2 * ‖TB‖^(2j)`. -/
private lemma sobolev_grid_energy_pow
    {N h C7 : ℝ} {B' : Finset ℕ} {n0 n1 k_step m' j : ℕ}
    (hN : 3 ≤ N) (hj : 1 ≤ j) (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m')
    (hh_def : h = ((n1 - n0 : ℕ) : ℝ)) (hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h) (_hh_le_N : h ≤ N) (hC7 : 0 < C7)
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hlem7 : ∀ β : ℝ, ∑ r ∈ Finset.range k_step,
      ∫ t in -(1 / h)..(1 / h),
        ‖circleDiscrepancy N ((β + (r : ℝ) / (k_step : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
      C7 * N * Real.sqrt ((k_step : ℝ) / h) * (Real.log (3 * N)) ^ 2) :
    ∫ x : AddCircle (1 : ℝ),
      ‖circleDiscrepancy N x‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle ≤
      20 * (j : ℝ) * C7 * N * (Real.log (3 * N)) ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B' := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hh_pos : 0 < h := lt_of_lt_of_le (by exact_mod_cast hk_step_pos) hk_le_h
  set L := Real.log (3 * N)
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  let T := Fintype.piFinset (fun _ : Fin j => B')
  let val : (Fin j → ℕ) → ℕ := fun f => ∑ i : Fin j, (f i - n0)
  let Sj : Finset ℕ := T.image val
  let cj : ℕ → ℂ := fun s => (((T.filter (fun f => val f = s)).card : ℕ) : ℂ)
  let g : ℝ → ℂ := fun t =>
    ∑ s ∈ Sj, cj s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ))
  let g' : ℝ → ℂ := fun t =>
    ∑ s ∈ Sj, ((-2 * Real.pi * Complex.I * (s : ℂ)) * cj s) *
      Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ))
  have hval_dvd : ∀ s ∈ Sj, k_step ∣ s := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.dvd_sum fun i _ => hdvd_step (f i) (Fintype.mem_piFinset.mp hf i)
  have hval_le : ∀ s ∈ Sj, (s : ℝ) ≤ (j : ℝ) * h := by
    intro s hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    have hnat : (∑ i : Fin j, (f i - n0)) ≤ j * (n1 - n0) := by
      calc ∑ i : Fin j, (f i - n0)
          ≤ ∑ _i : Fin j, (n1 - n0) := Finset.sum_le_sum fun i _ =>
            Nat.sub_le_sub_right (hle_n1 (f i) (Fintype.mem_piFinset.mp hf i)) n0
        _ = j * (n1 - n0) := by simp
    rw [hh_def]
    exact_mod_cast hnat
  have hcj_sq_sum : ∑ s ∈ Sj, ‖cj s‖ ^ 2 = energyNat j B' := by
    have h1 : ∑ s ∈ Sj, ‖cj s‖ ^ 2 = ∑ s ∈ Sj, ((T.filter (fun f => val f = s)).card : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [cj]
      rw [Complex.norm_natCast]
    rw [h1]
    have hcard_sum (s : ℕ) : ((T.filter (fun f => val f = s)).card : ℝ) =
        ∑ f ∈ T, if val f = s then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    simp_rw [sq, hcard_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ f ∈ T,
        (∑ s ∈ Sj, ∑ g ∈ T, (if val f = s then (1 : ℝ) else 0) * (if val g = s then (1 : ℝ) else 0)) =
        ∑ g ∈ T, if (∑ i : Fin j, f i) = (∑ i : Fin j, g i) then (1 : ℝ) else 0 := by
      intro f hf
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hmem : val f ∈ Sj := Finset.mem_image_of_mem val hf
      rw [Finset.sum_eq_single (val f)]
      · simp only [↓reduceIte, one_mul]
        have hiff : val g = val f ↔ (∑ i : Fin j, f i) = (∑ i : Fin j, g i) := by
          have hadd_f : val f + j * n0 = ∑ i : Fin j, f i := by
            have hsum : ∑ i : Fin j, ((f i - n0) + n0) = ∑ i : Fin j, f i :=
              Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hge_n0 (f i) (Fintype.mem_piFinset.mp hf i))
            rw [Finset.sum_add_distrib] at hsum
            simpa [val] using hsum
          have hadd_g : val g + j * n0 = ∑ i : Fin j, g i := by
            have hsum : ∑ i : Fin j, ((g i - n0) + n0) = ∑ i : Fin j, g i :=
              Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hge_n0 (g i) (Fintype.mem_piFinset.mp hg i))
            rw [Finset.sum_add_distrib] at hsum
            simpa [val] using hsum
          omega
        simp only [hiff]
      · intro s _ hne
        simp [Ne.symm hne]
      · intro hnot; exact absurd hmem hnot
    exact Finset.sum_congr rfl hswap
  have hg_eq_pow (t : ℝ) :
      g t = (∑ n ∈ B', Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) ^ j := by
    rw [Finset.sum_pow']
    have hprod_exp (f : Fin j → ℕ) :
        (∏ i : Fin j, Complex.exp (-2 * Real.pi * Complex.I * (((f i - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-2 * Real.pi * Complex.I * ((val f : ℕ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_sum]
      congr 1
      dsimp only [val]
      simp_rw [Complex.ofReal_natCast]
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hprod_exp]
    symm
    calc ∑ f ∈ T, Complex.exp (-2 * Real.pi * Complex.I * ((val f : ℕ) : ℂ) * (t : ℂ))
        = ∑ s ∈ Sj, ∑ f ∈ T.filter (fun f => val f = s),
            Complex.exp (-2 * Real.pi * Complex.I * ((val f : ℕ) : ℂ) * (t : ℂ)) :=
          (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem val hf) _).symm
      _ = ∑ s ∈ Sj, cj s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hcongr : ∑ f ∈ T.filter (fun f => val f = s),
              Complex.exp (-2 * Real.pi * Complex.I * ((val f : ℕ) : ℂ) * (t : ℂ)) =
              ∑ _f ∈ T.filter (fun f => val f = s),
                Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ)) :=
            Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hg_norm (t : ℝ) : ‖g t‖ = ‖TB (t : AddCircle (1 : ℝ))‖ ^ j := by
    have h1 : ‖∑ n ∈ B', Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ))‖ =
        ‖TB (t : AddCircle (1 : ℝ))‖ := by
      have hfac : TB (t : AddCircle (1 : ℝ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ)) *
          ∑ n ∈ B', Complex.exp (-2 * Real.pi * Complex.I * (((n - n0 : ℕ) : ℝ) : ℂ) * (t : ℂ)) := by
        dsimp only [TB]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [fourier_coe_apply, ← Complex.exp_add]
        congr 1
        have hsub : (((n - n0 : ℕ) : ℝ) : ℂ) = (n : ℂ) - (n0 : ℂ) := by
          rw [Nat.cast_sub (hge_n0 n hn)]; push_cast; rfl
        rw [hsub]; push_cast; ring
      rw [hfac, norm_mul]
      have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-2 * Real.pi * Complex.I * (n0 : ℂ) * (t : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero]
      rw [hexp1, one_mul]
    rw [hg_eq_pow, norm_pow, h1]
  have hg_per (t : ℝ) (r : ℕ) : g (t + (r : ℝ) / (k_step : ℝ)) = g t := by
    dsimp only [g]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨qs, hqs⟩ := hval_dvd s hs
    have harg : -2 * Real.pi * Complex.I * (s : ℂ) * ((t + (r : ℝ) / (k_step : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ) +
        ((-(qs * r : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hk_ne : (k_step : ℂ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      have hqsC : (s : ℂ) = (k_step : ℂ) * (qs : ℂ) := by exact_mod_cast hqs
      rw [hqsC]; push_cast; field_simp [hk_ne]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hg_deriv (t : ℝ) : HasDerivAt g (g' t) t := by
    dsimp only [g, g']
    have hterm (s : ℕ) :
        HasDerivAt (fun x : ℝ => cj s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (x : ℂ)))
          (((-2 * Real.pi * Complex.I * (s : ℂ)) * cj s) *
            Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ))) t := by
      have h1 : HasDerivAt (fun x : ℝ => (-2 * Real.pi * Complex.I * (s : ℂ)) * (x : ℂ))
          (-2 * Real.pi * Complex.I * (s : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-2 * Real.pi * Complex.I * (s : ℂ))
      have h2 := h1.cexp.const_mul (cj s)
      convert h2 using 1
      ring
    exact HasDerivAt.fun_sum fun s _ => hterm s
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
  have hg'_cont : Continuous g' := by
    dsimp only [g']
    exact continuous_sum_finset Sj _ fun s _ =>
      continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_pars : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2 = energyNat j B' / (k_step : ℝ) := by
    have hp := trig_poly_parseval_period_gen Sj k_step hk_step_pos hval_dvd cj
    rw [hcj_sq_sum] at hp
    simpa [g, div_eq_inv_mul] using hp
  have hg'_pars : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2 ≤
      (2 * Real.pi * (j : ℝ) * h) ^ 2 * (energyNat j B' / (k_step : ℝ)) := by
    have hp := trig_poly_parseval_period_gen Sj k_step hk_step_pos hval_dvd
      (fun s => (-2 * Real.pi * Complex.I * (s : ℂ)) * cj s)
    rw [show (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2) =
        ((k_step : ℝ))⁻¹ * ∑ s ∈ Sj, ‖(-2 * Real.pi * Complex.I * (s : ℂ)) * cj s‖ ^ 2 from hp]
    have hterm_le (s : ℕ) (hs : s ∈ Sj) :
        ‖(-2 * Real.pi * Complex.I * (s : ℂ)) * cj s‖ ^ 2 ≤ (2 * Real.pi * (j : ℝ) * h) ^ 2 * ‖cj s‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have hnorm : ‖-2 * Real.pi * Complex.I * (s : ℂ)‖ = 2 * Real.pi * (s : ℝ) := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, mul_one, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [hnorm]
      have hsle : 2 * Real.pi * (s : ℝ) ≤ 2 * Real.pi * (j : ℝ) * h := by
        have := hval_le s hs
        nlinarith [Real.pi_pos]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsle 2) (sq_nonneg _)
    calc ((k_step : ℝ))⁻¹ * ∑ s ∈ Sj, ‖(-2 * Real.pi * Complex.I * (s : ℂ)) * cj s‖ ^ 2
        ≤ ((k_step : ℝ))⁻¹ * ∑ s ∈ Sj, (2 * Real.pi * (j : ℝ) * h) ^ 2 * ‖cj s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (2 * Real.pi * (j : ℝ) * h) ^ 2 * (((k_step : ℝ))⁻¹ * ∑ s ∈ Sj, ‖cj s‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ = (2 * Real.pi * (j : ℝ) * h) ^ 2 * (energyNat j B' / (k_step : ℝ)) := by
          rw [hcj_sq_sum, div_eq_inv_mul]
  let S : ℕ → ℝ := fun i =>
    h * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g t‖ ^ 2) +
    2 * (∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g' t‖ * ‖g t‖)
  have hS_bd (i : ℕ) (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h)) :
      ‖g t‖ ^ 2 ≤ S i := by
    have hab : (i : ℝ) / h < ((i + 1 : ℕ) : ℝ) / h :=
      div_lt_div_of_pos_right (by push_cast; linarith) hh_pos
    have hlen : (((i + 1 : ℕ) : ℝ) / h - (i : ℝ) / h)⁻¹ = h := by
      push_cast; field_simp [hh_pos.ne']; ring
    have hsob := sobolev_sup_sq_le hab (fun x _ => hg_deriv x) hg'_cont.continuousOn t ht
    rwa [hlen] at hsob
  have hE_nonneg : 0 ≤ energyNat j B' := by
    unfold energyNat
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hS_sum : ∑ i ∈ Finset.range (m' - 1), S i ≤ 14 * (j : ℝ) * (m' : ℝ) * energyNat j B' := by
    have hlen_end : (((m' - 1 : ℕ) : ℝ) / h) = 1 / (k_step : ℝ) := by
      rw [hh_eq]
      have hm1_ne : ((m' - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' - 1 ≠ 0)
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hm1_ne, hk_ne]
    have hcg2 : Continuous (fun t : ℝ => ‖g t‖ ^ 2) := (hg_cont.norm).pow 2
    have hcg'g : Continuous (fun t : ℝ => ‖g' t‖ * ‖g t‖) := hg'_cont.norm.mul hg_cont.norm
    have hsum1 : ∑ i ∈ Finset.range (m' - 1),
        ∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g t‖ ^ 2 =
        ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => (i : ℝ) / h)
        (fun i _ => hcg2.intervalIntegrable (μ := volume) _ _)]
      rw [Nat.cast_zero, zero_div, hlen_end]
    have hsum2 : ∑ i ∈ Finset.range (m' - 1),
        ∫ t in ((i : ℝ) / h)..(((i + 1 : ℕ) : ℝ) / h), ‖g' t‖ * ‖g t‖ =
        ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun i : ℕ => (i : ℝ) / h)
        (fun i _ => hcg'g.intervalIntegrable (μ := volume) _ _)]
      rw [Nat.cast_zero, zero_div, hlen_end]
    have hCS_g : ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ ≤
        2 * Real.pi * (j : ℝ) * h * (energyNat j B' / (k_step : ℝ)) := by
      have hsq := intervalIntegral_mul_sq_le (by positivity : (0 : ℝ) ≤ 1 / (k_step : ℝ))
        hg'_cont.norm hg_cont.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖ :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => by positivity)
      have hprod_le :
          (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ ^ 2) *
          (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) ≤
          (2 * Real.pi * (j : ℝ) * h * (energyNat j B' / (k_step : ℝ))) ^ 2 := by
        rw [hg_pars]
        have h1 := mul_le_mul_of_nonneg_right hg'_pars (by positivity : 0 ≤ energyNat j B' / (k_step : ℝ))
        linarith [show (2 * Real.pi * (j : ℝ) * h) ^ 2 * (energyNat j B' / (k_step : ℝ)) *
          (energyNat j B' / (k_step : ℝ)) =
          (2 * Real.pi * (j : ℝ) * h * (energyNat j B' / (k_step : ℝ))) ^ 2 by ring]
      have hsq2 : (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖) ^ 2 ≤
          (2 * Real.pi * (j : ℝ) * h * (energyNat j B' / (k_step : ℝ))) ^ 2 := le_trans hsq hprod_le
      nlinarith only [hsq2, hnn, show 0 ≤ 2 * Real.pi * (j : ℝ) * h * (energyNat j B' / (k_step : ℝ)) by positivity]
    have hsum_eq : ∑ i ∈ Finset.range (m' - 1), S i =
        h * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g t‖ ^ 2) +
        2 * (∫ t in (0 : ℝ)..(1 / (k_step : ℝ)), ‖g' t‖ * ‖g t‖) := by
      dsimp only [S]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2]
    rw [hsum_eq, hg_pars]
    have hhk : h * (energyNat j B' / (k_step : ℝ)) = ((m' - 1 : ℕ) : ℝ) * energyNat j B' := by
      rw [hh_eq]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hk_ne]
    have hm1_le : ((m' - 1 : ℕ) : ℝ) ≤ (m' : ℝ) := by exact_mod_cast Nat.sub_le m' 1
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hpi : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
    have h1 : h * (energyNat j B' / (k_step : ℝ)) +
        2 * (2 * Real.pi * (j : ℝ) * h * (energyNat j B' / (k_step : ℝ))) =
        (1 + 4 * Real.pi * (j : ℝ)) * (((m' - 1 : ℕ) : ℝ) * energyNat j B') := by
      rw [← hhk]; ring
    have hnn_mE : 0 ≤ ((m' - 1 : ℕ) : ℝ) * energyNat j B' := by positivity
    have h14j : 1 + 4 * Real.pi * (j : ℝ) ≤ 14 * (j : ℝ) := by nlinarith
    have h3 : ((m' - 1 : ℕ) : ℝ) * energyNat j B' ≤ (m' : ℝ) * energyNat j B' :=
      mul_le_mul_of_nonneg_right hm1_le hE_nonneg
    have h2 : (1 + 4 * Real.pi * (j : ℝ)) * (((m' - 1 : ℕ) : ℝ) * energyNat j B') ≤
        14 * (j : ℝ) * (m' : ℝ) * energyNat j B' := by
      calc (1 + 4 * Real.pi * (j : ℝ)) * (((m' - 1 : ℕ) : ℝ) * energyNat j B')
          ≤ (14 * (j : ℝ)) * (((m' - 1 : ℕ) : ℝ) * energyNat j B') :=
            mul_le_mul_of_nonneg_right h14j hnn_mE
        _ ≤ (14 * (j : ℝ)) * ((m' : ℝ) * energyNat j B') :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 14 * (j : ℝ) * (m' : ℝ) * energyNat j B' := by ring
    linarith only [hCS_g, h1, h2]
  have hD_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2) :=
    (((series_continuous (mangoldtWeight_summable hN1)).measurable.sub
      (measurable_arcModel_majorProfile hN0 (arcQ N) (arcQ N))).norm).pow_const 2
  obtain ⟨MD, hMD⟩ := circleDiscrepancy_norm_sq_bounded hN
  have hD_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ => ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2) :=
      hD_meas.comp (QuotientAddGroup.continuous_mk).measurable
    refine (intervalIntegrable_const (c := MD) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hMD _
  have hDTB_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ =>
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ =>
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) :=
      (hD_meas.comp (QuotientAddGroup.continuous_mk).measurable).mul ((hg_cont.norm).pow 2).measurable
    have hg_bd : ∀ t : ℝ, ‖g t‖ ^ 2 ≤ (B'.card : ℝ) ^ (2 * j) := fun t => by
      rw [hg_norm, ← pow_mul, mul_comm j 2]
      have h1 : ‖TB (t : AddCircle (1 : ℝ))‖ ≤ (B'.card : ℝ) := by
        dsimp only [TB]
        calc ‖∑ n ∈ B', fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖
            ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖ := norm_sum_le _ _
          _ = (B'.card : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) h1 (2 * j)
    refine (intervalIntegrable_const (c := MD * (B'.card : ℝ) ^ (2 * j)) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (hMD _) (hg_bd t) (sq_nonneg _) (le_trans (sq_nonneg _) (hMD (t : AddCircle (1 : ℝ))))
  have hcircle_to_grid :
      ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle =
      ∑ i ∈ Finset.range (m' - 1), ∑ r ∈ Finset.range k_step,
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in (0 : ℝ)..1,
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖TB (t : AddCircle (1 : ℝ))‖ ^ (2 * j) =
        ∫ t in (0 : ℝ)..1,
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hg_norm, ← pow_mul, mul_comm j 2]
    rw [hcongr]
    have houter : ∫ t in (0 : ℝ)..1,
        ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 =
        ∑ r ∈ Finset.range k_step,
          ∫ t in ((r : ℝ) / (k_step : ℝ))..(((r + 1 : ℕ) : ℝ) / (k_step : ℝ)),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals
        (a := fun r : ℕ => (r : ℝ) / (k_step : ℝ)) (fun r _ => hDTB_ii _ _)]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      simp [div_self hk_ne]
    rw [houter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (a := fun i : ℕ => (r : ℝ) / (k_step : ℝ) + (i : ℝ) / h) (fun i _ => hDTB_ii _ _)]
    congr 1
    · simp
    · rw [hh_eq]
      have hm1_ne : ((m' - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m' - 1 ≠ 0)
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      push_cast
      field_simp [hm1_ne, hk_ne]
  change ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle ≤
    20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B'
  rw [hcircle_to_grid]
  have hinner_i (i : ℕ) :
      ∑ r ∈ Finset.range k_step,
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
      S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) := by
    have hS0 : 0 ≤ S i := le_trans (sq_nonneg _) (hS_bd i ((i : ℝ) / h) ⟨le_rfl,
      div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le⟩)
    have hterm_r (r : ℕ) :
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
        S i * ∫ u in -(1 / h)..(1 / h),
          ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
      have hle_ab : (r : ℝ) / (k_step : ℝ) + (i : ℝ) / h ≤ (r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
        have : (i : ℝ) / h ≤ ((i + 1 : ℕ) : ℝ) / h :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
        linarith
      have hmono :
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            (S i * ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hle_ab (hDTB_ii _ _) ((hD_ii _ _).const_mul (S i))
          (fun t ht => ?_)
        have ht_shift : t - (r : ℝ) / (k_step : ℝ) ∈ Set.Icc ((i : ℝ) / h) (((i + 1 : ℕ) : ℝ) / h) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hg_eq : g t = g (t - (r : ℝ) / (k_step : ℝ)) := by
          have := hg_per (t - (r : ℝ) / (k_step : ℝ)) r
          simpa [sub_add_cancel] using this
        rw [hg_eq, mul_comm (S i)]
        exact mul_le_mul_of_nonneg_left (hS_bd i _ ht_shift) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at hmono
      have hshift :
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 =
          ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left
          (fun t : ℝ => ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2)
          ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)) (a := 0) (b := 1 / h)]
        congr 1
        · ring
        · push_cast; field_simp [hh_pos.ne']; ring
      have henlarge :
          ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
          ∫ u in -(1 / h)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        have hii_u (a b : ℝ) : IntervalIntegrable (fun u : ℝ =>
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
            volume a b := by
          simpa using (hD_ii (a + ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)))
            (b + ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)))).comp_add_left
            ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ))
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hii_u (-(1 / h)) 0) (hii_u 0 (1 / h))
        have hneg0 : 0 ≤ ∫ u in -(1 / h)..(0 : ℝ),
            ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith [show (0 : ℝ) < 1 / h by positivity])
            (fun _ _ => sq_nonneg _)
        linarith
      rw [hshift] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left henlarge hS0)
    calc ∑ r ∈ Finset.range k_step,
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
        ≤ ∑ r ∈ Finset.range k_step,
            (S i * ∫ u in -(1 / h)..(1 / h),
              ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
          Finset.sum_le_sum (fun r _ => hterm_r r)
      _ = S i * ∑ r ∈ Finset.range k_step,
            ∫ u in -(1 / h)..(1 / h),
              ‖circleDiscrepancy N ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) :=
          mul_le_mul_of_nonneg_left (hlem7 ((i : ℝ) / h)) hS0
  have hsqrt_kh : Real.sqrt ((k_step : ℝ) / h) * (m' : ℝ) ≤ Real.sqrt 2 * Real.sqrt (m' : ℝ) := by
    have hkh : (k_step : ℝ) / h = (((m' - 1 : ℕ) : ℝ))⁻¹ := by
      rw [hh_eq]
      have hk_ne : (k_step : ℝ) ≠ 0 := by exact_mod_cast (by omega : k_step ≠ 0)
      field_simp [hk_ne]
    rw [hkh, Real.sqrt_inv]
    have hm1_pos : (0 : ℝ) < ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m' - 1)
    have h2m : (m' : ℝ) ≤ 2 * ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (show m' ≤ 2 * (m' - 1) by omega)
    have hsq : (m' : ℝ) ^ 2 ≤ 2 * ((m' - 1 : ℕ) : ℝ) * (m' : ℝ) := by nlinarith
    rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hm1_pos)]
    calc (m' : ℝ) = Real.sqrt ((m' : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (2 * ((m' - 1 : ℕ) : ℝ) * (m' : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * Real.sqrt (m' : ℝ) * Real.sqrt ((m' - 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have h14rt2 : 14 * Real.sqrt 2 ≤ 20 := by
    have hrt2 : Real.sqrt 2 ≤ 10 / 7 := by
      calc Real.sqrt 2 ≤ Real.sqrt ((10 / 7 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 10 / 7 := Real.sqrt_sq (by norm_num)
    linarith
  calc ∑ i ∈ Finset.range (m' - 1), ∑ r ∈ Finset.range k_step,
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖circleDiscrepancy N (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
      ≤ ∑ i ∈ Finset.range (m' - 1), (S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2)) :=
        Finset.sum_le_sum (fun i _ => hinner_i i)
    _ = (∑ i ∈ Finset.range (m' - 1), S i) * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) := by
        rw [← Finset.sum_mul]
    _ ≤ (14 * (j : ℝ) * (m' : ℝ) * energyNat j B') * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) :=
        mul_le_mul_of_nonneg_right hS_sum (by positivity)
    _ = 14 * (j : ℝ) * C7 * N * L ^ 2 * (Real.sqrt ((k_step : ℝ) / h) * (m' : ℝ)) * energyNat j B' := by ring
    _ ≤ 14 * (j : ℝ) * C7 * N * L ^ 2 * (Real.sqrt 2 * Real.sqrt (m' : ℝ)) * energyNat j B' := by
        have h1 := mul_le_mul_of_nonneg_left hsqrt_kh (by positivity : 0 ≤ 14 * (j : ℝ) * C7 * N * L ^ 2)
        exact mul_le_mul_of_nonneg_right h1 hE_nonneg
    _ = (14 * Real.sqrt 2) * ((j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B') := by ring
    _ ≤ 20 * ((j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B') :=
        mul_le_mul_of_nonneg_right h14rt2 (by positivity)
    _ = 20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B' := by ring

/-- Lower bound on the summed Fourier coefficients over a same-sign deviation set. -/
private lemma fourier_sum_lower_bound
    {N ϑ Cdisc sgn : ℝ} {B' : Finset ℕ}
    (hN0' : 0 < N) (hϑ0 : 0 < ϑ) (hCdisc : 0 < Cdisc)
    (hN_ge : (2 * Real.exp 2 * Cdisc) ^ 16 + 1 ≤ N)
    (hϑsmall : N ^ (-(1 / 4 : ℝ)) < ϑ)
    (hsgn_abs : |sgn| = 1)
    (hB'_prop : ∀ n ∈ B', N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N)
    (hB'_sign : ∀ n ∈ B', ϑ * (n : ℝ) < sgn * (goldbachR n - (n : ℝ) * singularSeriesS n))
    (hdisc_n : ∀ n ∈ B',
      ‖fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight N) x ^ 2 -
          arcModel N (arcQ N) (arcQ N) (majorProfile N) x ^ 2) (n : ℤ) -
        (((goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N) : ℝ) : ℂ)‖ ≤
      Cdisc * N ^ (11 / 16 : ℝ)) :
    (1 / 2) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤
      ‖∑ n ∈ B', fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight N) x ^ 2 -
        arcModel N (arcQ N) (arcQ N) (majorProfile N) x ^ 2) (n : ℤ)‖ := by
  let F : AddCircle (1 : ℝ) → ℂ := positiveFrequencySeries (mangoldtWeight N)
  let J : AddCircle (1 : ℝ) → ℂ := arcModel N (arcQ N) (arcQ N) (majorProfile N)
  have hdisc_small : Cdisc * N ^ (11 / 16 : ℝ) ≤ (1 / 2) * Real.exp (-2) * ϑ * N := by
    have hpow_eq : N ^ (11 / 16 : ℝ) = (N ^ (1 / 16 : ℝ))⁻¹ * (N ^ (-(1 / 4 : ℝ)) * N) := by
      rw [← Real.rpow_neg hN0'.le, ← Real.rpow_add_one hN0'.ne', ← Real.rpow_add hN0']
      congr 1; norm_num
    have hN16 : 2 * Real.exp 2 * Cdisc ≤ N ^ (1 / 16 : ℝ) := by
      have hge : (2 * Real.exp 2 * Cdisc) ^ 16 ≤ N := by linarith
      have hnn : 0 ≤ 2 * Real.exp 2 * Cdisc := by positivity
      calc 2 * Real.exp 2 * Cdisc
          = ((2 * Real.exp 2 * Cdisc) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
        _ ≤ N ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have h1 : Cdisc * (N ^ (1 / 16 : ℝ))⁻¹ ≤ (1 / 2) * Real.exp (-2) := by
      rw [Real.exp_neg]
      have hpos16 : 0 < N ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hN0' _
      have hexp2 : 0 < Real.exp 2 := Real.exp_pos 2
      rw [← div_eq_mul_inv, div_le_iff₀ hpos16]
      have hmul := mul_le_mul_of_nonneg_left hN16 (by positivity : (0 : ℝ) ≤ (1 / 2) * (Real.exp 2)⁻¹)
      have hsimp : (1 / 2) * (Real.exp 2)⁻¹ * (2 * Real.exp 2 * Cdisc) = Cdisc := by
        field_simp [hexp2.ne']
      linarith
    have h2 : N ^ (-(1 / 4 : ℝ)) * N ≤ ϑ * N := mul_le_mul_of_nonneg_right hϑsmall.le hN0'.le
    rw [hpow_eq, ← mul_assoc, mul_assoc ((1 / 2) * Real.exp (-2))]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hcoeff_lower : ∀ n ∈ B',
      (1 / 2) * Real.exp (-2) * ϑ * N ≤
      sgn * (fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re := by
    intro n hn
    have hpn := hB'_prop n hn
    have hd_n := hdisc_n n hn
    have hre_diff :
        |(fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re -
          (goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N)| ≤
        Cdisc * N ^ (11 / 16 : ℝ) := by
      have h1 := Complex.abs_re_le_norm (fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ) -
        (((goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N) : ℝ) : ℂ))
      simpa only [Complex.sub_re, Complex.ofReal_re] using h1.trans hd_n
    have hre_sgn :
        |sgn * (fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re -
          sgn * ((goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N))| ≤
        Cdisc * N ^ (11 / 16 : ℝ) := by
      rw [← mul_sub, abs_mul, hsgn_abs, one_mul]
      exact hre_diff
    have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / N) := by
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ hN0']
      linarith [hpn.2]
    have hmain_ge : Real.exp (-2) * ϑ * N ≤
        sgn * ((goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N)) := by
      have h1 : ϑ * N ≤ sgn * (goldbachR n - (n : ℝ) * singularSeriesS n) := by
        have h2 := hB'_sign n hn
        have h3 : ϑ * N ≤ ϑ * (n : ℝ) := mul_le_mul_of_nonneg_left hpn.1 hϑ0.le
        linarith
      have hmul := mul_le_mul h1 hexp_ge (Real.exp_pos _).le (le_trans (by positivity) h1)
      linarith
    have hlow := (abs_le.mp hre_sgn).1
    linarith [hdisc_small]
  have h1 : (1 / 2) * Real.exp (-2) * ϑ * N * (B'.card : ℝ) ≤
      sgn * (∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re := by
    rw [Complex.re_sum, Finset.mul_sum]
    calc (1 / 2) * Real.exp (-2) * ϑ * N * (B'.card : ℝ)
        = ∑ _n ∈ B', ((1 / 2) * Real.exp (-2) * ϑ * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ B', sgn * (fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re :=
          Finset.sum_le_sum hcoeff_lower
  have h2 : sgn * (∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re ≤
      ‖∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)‖ := by
    calc sgn * (∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re
        ≤ |sgn * (∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re| := le_abs_self _
      _ = |(∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)).re| := by
          rw [abs_mul, hsgn_abs, one_mul]
      _ ≤ ‖∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ)‖ :=
          Complex.abs_re_le_norm _
  linarith

/-- Higher-moment Cauchy-Schwarz + Hölder bound for the Fourier sum over `B'`. -/
private lemma fourier_sum_holder_2j
    {N : ℝ} {B' : Finset ℕ} (hN1 : 1 ≤ N) (j : ℕ) (hj : 1 ≤ j) :
    ‖∑ n ∈ B', fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight N) x ^ 2 -
        arcModel N (arcQ N) (arcQ N) (majorProfile N) x ^ 2) (n : ℤ)‖ ^ (2 * j) ≤
      (∫ x : AddCircle (1 : ℝ),
        ‖positiveFrequencySeries (mangoldtWeight N) x +
          arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle) ^ j *
      ((∫ x : AddCircle (1 : ℝ),
        ‖circleDiscrepancy N x‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle) *
       (∫ x : AddCircle (1 : ℝ),
        ‖circleDiscrepancy N x‖ ^ 2 ∂haarAddCircle) ^ (j - 1)) := by
  have hN0' : 0 < N := by linarith
  let F : AddCircle (1 : ℝ) → ℂ := positiveFrequencySeries (mangoldtWeight N)
  let J : AddCircle (1 : ℝ) → ℂ := arcModel N (arcQ N) (arcQ N) (majorProfile N)
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  have hF_mem : MemLp F 2 haarAddCircle := by
    have hcont : Continuous F := series_continuous (mangoldtWeight_summable hN1)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ _))
  have hJ_mem : MemLp J 2 haarAddCircle :=
    arcModel_memLp N (arcQ N) (arcQ N) (majorProfile N) (majorProfile_continuous hN0') 2
  have hF2J2_int : Integrable (fun x => F x ^ 2 - J x ^ 2) haarAddCircle := by
    have hF2 : Integrable (fun x => F x * F x) haarAddCircle :=
      memLp_one_iff_integrable.mp (hF_mem.fun_mul hF_mem)
    have hJ2 : Integrable (fun x => J x * J x) haarAddCircle :=
      memLp_one_iff_integrable.mp (hJ_mem.fun_mul hJ_mem)
    exact (hF2.sub hJ2).congr (Filter.Eventually.of_forall fun x => by simp [sq])
  have hsum_fourier_eq :
      ∑ n ∈ B', fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ) =
      ∫ x : AddCircle (1 : ℝ), circleDiscrepancy N x * (F x + J x) * TB x ∂haarAddCircle := by
    have hterm (n : ℕ) :
        fourierCoeff (fun x => F x ^ 2 - J x ^ 2) (n : ℤ) =
        ∫ x : AddCircle (1 : ℝ), fourier (-(n : ℤ)) x * (F x ^ 2 - J x ^ 2) ∂haarAddCircle := by
      simp [fourierCoeff, smul_eq_mul]
    simp_rw [hterm]
    have hint_one (r : ℕ) : Integrable (fun x : AddCircle (1 : ℝ) =>
        fourier (-(r : ℤ)) x * (F x ^ 2 - J x ^ 2)) haarAddCircle := by
      refine hF2J2_int.norm.mono'
        ((fourier (-(r : ℤ))).continuous.aestronglyMeasurable.mul hF2J2_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      simp
    rw [← integral_sum_finset B' _ fun r _ => hint_one r]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [circleDiscrepancy, F, J, TB]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum_fourier_eq]
  have hnorm_le :
      ‖∫ x : AddCircle (1 : ℝ), circleDiscrepancy N x * (F x + J x) * TB x ∂haarAddCircle‖ ≤
      ∫ x : AddCircle (1 : ℝ), ‖F x + J x‖ * (‖circleDiscrepancy N x‖ * ‖TB x‖) ∂haarAddCircle := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_mul, norm_mul]; ring
  have hD_mem : MemLp (circleDiscrepancy N) 2 haarAddCircle := hF_mem.sub hJ_mem
  have hD2 : Integrable (fun x => ‖circleDiscrepancy N x‖ ^ 2) haarAddCircle :=
    hD_mem.norm.integrable_sq
  have hFJ_int : Integrable (fun x : AddCircle (1 : ℝ) => ‖F x + J x‖ ^ 2) haarAddCircle := by
    simpa only [Pi.add_apply] using (hF_mem.add hJ_mem).norm.integrable_sq
  have hTB_cont : Continuous TB := continuous_sum_finset B' _ fun n _ => (fourier (-(n : ℤ))).continuous
  have hTB_bd : ∀ x : AddCircle (1 : ℝ), ‖TB x‖ ≤ (B'.card : ℝ) := fun x => by
    dsimp only [TB]
    calc ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
      _ = (B'.card : ℝ) := by simp
  have hDTB_pow_int (k : ℕ) : Integrable (fun x : AddCircle (1 : ℝ) =>
      ‖circleDiscrepancy N x‖ ^ 2 * (‖TB x‖ ^ 2) ^ k) haarAddCircle := by
    refine (hD2.const_mul (((B'.card : ℝ) ^ 2) ^ k)).mono'
      ((hD_mem.norm.aestronglyMeasurable.pow 2).mul ((hTB_cont.norm.aestronglyMeasurable.pow 2).pow k))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (‖TB x‖ ^ 2) ^ k ≤ ((B'.card : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hTB_bd x) 2) k
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖circleDiscrepancy N x‖)
    linarith
  have hDTB_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      (‖circleDiscrepancy N x‖ * ‖TB x‖) ^ 2) haarAddCircle := by
    simpa [mul_pow] using hDTB_pow_int 1
  have hprod_int : Integrable (fun x : AddCircle (1 : ℝ) =>
      ‖F x + J x‖ * (‖circleDiscrepancy N x‖ * ‖TB x‖)) haarAddCircle := by
    have hFJ_mem : MemLp (fun x => F x + J x) 2 haarAddCircle := hF_mem.add hJ_mem
    have h1 : Integrable (fun x => ‖F x + J x‖ * ‖circleDiscrepancy N x‖) haarAddCircle :=
      memLp_one_iff_integrable.mp (hFJ_mem.norm.fun_mul hD_mem.norm)
    refine (h1.const_mul (B'.card : ℝ)).mono'
      (hFJ_mem.norm.aestronglyMeasurable.mul
        (hD_mem.norm.aestronglyMeasurable.mul hTB_cont.norm.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hTB_bd x)
      (mul_nonneg (norm_nonneg (F x + J x)) (norm_nonneg (circleDiscrepancy N x)))
    linarith
  have hcs := integral_mul_sq_le (fun _ => norm_nonneg _) (fun _ => by positivity)
    hFJ_int hDTB_int hprod_int
  have hcs2 : ‖∫ x : AddCircle (1 : ℝ), circleDiscrepancy N x * (F x + J x) * TB x ∂haarAddCircle‖ ^ 2 ≤
      (∫ x : AddCircle (1 : ℝ), ‖F x + J x‖ ^ 2 ∂haarAddCircle) *
      (∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle) := by
    have hmul_pow : (fun x : AddCircle (1 : ℝ) => (‖circleDiscrepancy N x‖ * ‖TB x‖) ^ 2) =
        (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ 2) := by
      ext x; ring
    rw [hmul_pow] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hcs2 j
  rw [← pow_mul, mul_pow] at hpow
  have hhold := integral_weighted_holder_pow j hj
    (fun x => sq_nonneg ‖circleDiscrepancy N x‖) (fun x => sq_nonneg ‖TB x‖)
    hD2 (by simpa [pow_one] using hDTB_pow_int 1) (hDTB_pow_int j)
  have hpow_eq : (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2 * (‖TB x‖ ^ 2) ^ j) =
      (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2 * ‖TB x‖ ^ (2 * j)) := by
    ext x; rw [← pow_mul]
  rw [hpow_eq] at hhold
  have hFJ_nn : 0 ≤ (∫ x : AddCircle (1 : ℝ), ‖F x + J x‖ ^ 2 ∂haarAddCircle) ^ j :=
    pow_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) j
  exact hpow.trans (mul_le_mul_of_nonneg_left hhold hFJ_nn)

/-- L2 energy of `F ± J` bounded by `2 * (400 + CJ) * N * log(3N)`. -/
private lemma pm_energy_bounds
    {N CJ : ℝ} (hN : 3 ≤ N)
    (hJe : ∫ x : AddCircle (1 : ℝ),
      ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * N * Real.log (3 * N)) :
    (∫ x : AddCircle (1 : ℝ),
      ‖positiveFrequencySeries (mangoldtWeight N) x +
        arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
      2 * (400 + CJ) * N * Real.log (3 * N)) ∧
    (∫ x : AddCircle (1 : ℝ),
      ‖circleDiscrepancy N x‖ ^ 2 ∂haarAddCircle ≤
      2 * (400 + CJ) * N * Real.log (3 * N)) := by
  have hN0' : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  let F : AddCircle (1 : ℝ) → ℂ := positiveFrequencySeries (mangoldtWeight N)
  let J : AddCircle (1 : ℝ) → ℂ := arcModel N (arcQ N) (arcQ N) (majorProfile N)
  have hF_mem : MemLp F 2 haarAddCircle := by
    have hcont : Continuous F := series_continuous (mangoldtWeight_summable hN1)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ _))
  have hJ_mem : MemLp J 2 haarAddCircle :=
    arcModel_memLp N (arcQ N) (arcQ N) (majorProfile N) (majorProfile_continuous hN0') 2
  have hF2 : Integrable (fun x => ‖F x‖ ^ 2) haarAddCircle := hF_mem.norm.integrable_sq
  have hJ2 : Integrable (fun x => ‖J x‖ ^ 2) haarAddCircle := hJ_mem.norm.integrable_sq
  have hFe := mangoldt_series_energy_sharp hN
  constructor
  · have hFJ2 : Integrable (fun x => ‖F x + J x‖ ^ 2) haarAddCircle := by
      simpa only [Pi.add_apply] using (hF_mem.add hJ_mem).norm.integrable_sq
    have hmono : ∫ x : AddCircle (1 : ℝ), ‖F x + J x‖ ^ 2 ∂haarAddCircle ≤
        ∫ x : AddCircle (1 : ℝ), (2 * ‖F x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle := by
      refine MeasureTheory.integral_mono hFJ2 ((hF2.const_mul 2).add (hJ2.const_mul 2)) fun x => ?_
      have h1 : ‖F x + J x‖ ^ 2 ≤ (‖F x‖ + ‖J x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      nlinarith [sq_nonneg (‖F x‖ - ‖J x‖)]
    rw [MeasureTheory.integral_add (hF2.const_mul 2) (hJ2.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    dsimp only [F, J] at hmono ⊢
    linarith
  · have hD2 : Integrable (fun x => ‖circleDiscrepancy N x‖ ^ 2) haarAddCircle :=
      (hF_mem.sub hJ_mem).norm.integrable_sq
    have hmono : ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ∂haarAddCircle ≤
        ∫ x : AddCircle (1 : ℝ), (2 * ‖F x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle := by
      refine MeasureTheory.integral_mono hD2 ((hF2.const_mul 2).add (hJ2.const_mul 2)) fun x => ?_
      have htri : ‖circleDiscrepancy N x‖ ≤ ‖F x‖ + ‖J x‖ := by
        simpa [circleDiscrepancy, F, J] using norm_sub_le (F x) (J x)
      have h1 : ‖circleDiscrepancy N x‖ ^ 2 ≤ (‖F x‖ + ‖J x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖F x‖ - ‖J x‖)]
    rw [MeasureTheory.integral_add (hF2.const_mul 2) (hJ2.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
    dsimp only [F, J] at hmono ⊢
    linarith

/-- Uniform `2j`-th moment inequality for same-sign Goldbach deviations on an arithmetic progression
    under GRH. -/
theorem signed_deviation_moment_bound :
    ∃ C_mom C_disc : ℝ, 1 ≤ C_mom ∧ 0 < C_disc ∧
      ∀ (N ϑ sgn : ℝ) (a d : ℤ) (m : ℕ) (B : Finset ℤ),
        3000 ≤ N → 0 < ϑ → ϑ ≤ 1 → |sgn| = 1 →
        (2 * Real.exp 2 * C_disc) ^ 16 + 1 ≤ N →
        N ^ (-(1 / 4 : ℝ)) < ϑ →
        d ≠ 0 → 2 ≤ m → 2 ≤ B.card →
        (∀ n ∈ B, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
          N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ Even n ∧
          ϑ * (n : ℝ) < sgn * (goldbachR n.toNat - (n : ℝ) * singularSeriesS n.toNat)) →
        ∀ j : ℕ, 1 ≤ j →
          (B.card : ℝ) ^ (2 * j) ≤
            (C_mom / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B := by
  have hGRH : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2 :=
    fun q _ ψ _ s h0 h1 hz => LFunction_eq_zero_re q ψ s h0 h1 hz
  obtain ⟨C7, hC7, hlem7⟩ := translated_grid_l2 hGRH
  obtain ⟨CJ, hCJ, hJ_en⟩ := arcModel_energy_sharp
  obtain ⟨Cdisc, hCdisc, hdisc⟩ := fourier_discrepancy_even
  let CFJ : ℝ := 2 * (400 + CJ)
  have hCFJ1 : 1 ≤ CFJ := by dsimp [CFJ]; linarith
  let C7' : ℝ := max 1 C7
  have hC7'1 : 1 ≤ C7' := le_max_left _ _
  have hC7_le : C7 ≤ C7' := le_max_right _ _
  let Cmom : ℝ := 160 * Real.exp 4 * C7' * CFJ ^ 2
  have hCmom1 : 1 ≤ Cmom := by
    have he1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hsq1 : (1 : ℝ) ≤ CFJ ^ 2 := one_le_pow₀ hCFJ1
    dsimp [Cmom]
    nlinarith [mul_le_mul_of_nonneg_left hC7'1 (by positivity : (0 : ℝ) ≤ 160 * Real.exp 4)]
  refine ⟨Cmom, Cdisc, hCmom1, hCdisc, ?_⟩
  intro N ϑ sgn a d m B hN3000 hϑ0 hϑ1 hsgn_abs hN_ge hϑsmall hd hm2 hBcard2 hBprop j hj
  have hN3 : 3 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  set L := Real.log (3 * N)
  have hL1 : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by linarith)).mpr
    linarith [Real.exp_one_lt_d9]
  have hL0 : 0 < L := by linarith
  have hB_nonneg : ∀ z ∈ B, 0 ≤ z := by
    intro z hz
    obtain ⟨_, _, _, hlo, _, _, _⟩ := hBprop z hz
    have : (0 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨hcard_eq, henergy_eq⟩ := energyNat_eq_energy_of_nonneg j B hB_nonneg
  let B' : Finset ℕ := B.image Int.toNat
  have hB'_card2 : 2 ≤ B'.card := by rw [hcard_eq]; exact hBcard2
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'_mem_orig : ∀ n ∈ B', (n : ℤ) ∈ B := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
    rwa [Int.toNat_of_nonneg (hB_nonneg z hz)]
  have hB'_prop : ∀ n ∈ B', N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N := by
    intro n hn
    obtain ⟨_, _, _, hlo, hhi, _, _⟩ := hBprop (n : ℤ) (hB'_mem_orig n hn)
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hB'_even : ∀ n ∈ B', Even n := by
    intro n hn
    obtain ⟨_, _, _, _, _, hev, _⟩ := hBprop (n : ℤ) (hB'_mem_orig n hn)
    obtain ⟨k, hk⟩ := hev
    exact ⟨k.toNat, by omega⟩
  have hB'_sign : ∀ n ∈ B', ϑ * (n : ℝ) < sgn * (goldbachR n - (n : ℝ) * singularSeriesS n) := by
    intro n hn
    obtain ⟨_, _, _, _, _, _, hsgn⟩ := hBprop (n : ℤ) (hB'_mem_orig n hn)
    simpa only [Int.toNat_natCast, Int.cast_natCast] using hsgn
  let n0 : ℕ := B'.min' hB'_ne
  let n1 : ℕ := B'.max' hB'_ne
  have hn0_mem : n0 ∈ B' := Finset.min'_mem B' hB'_ne
  have hn1_mem : n1 ∈ B' := Finset.max'_mem B' hB'_ne
  have hge_n0 : ∀ n ∈ B', n0 ≤ n := fun n hn => Finset.min'_le B' n hn
  have hle_n1 : ∀ n ∈ B', n ≤ n1 := fun n hn => Finset.le_max' B' n hn
  have hn0_lt_n1 : n0 < n1 := by
    by_contra hle
    have heq : n0 = n1 := le_antisymm (hge_n0 n1 hn1_mem) (by omega)
    have hsub : B' ⊆ {n0} := fun n hn => Finset.mem_singleton.mpr (by have := hge_n0 n hn; have := hle_n1 n hn; omega)
    have hle1 : B'.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  let k_step : ℕ := d.natAbs
  have hk_step_pos : 1 ≤ k_step := Int.natAbs_pos.mpr hd
  have hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0) := by
    intro n hn
    obtain ⟨kn, _, hkn, _, _, _, _⟩ := hBprop (n : ℤ) (hB'_mem_orig n hn)
    obtain ⟨k0, _, hk0, _, _, _, _⟩ := hBprop (n0 : ℤ) (hB'_mem_orig n0 hn0_mem)
    have hdiff : ((n - n0 : ℕ) : ℤ) = d * ((kn : ℤ) - (k0 : ℤ)) := by
      rw [Nat.cast_sub (hge_n0 n hn), hkn, hk0]; ring
    have habs : (n - n0 : ℕ) = k_step * ((kn : ℤ) - (k0 : ℤ)).natAbs := by
      have := congrArg Int.natAbs hdiff
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using this
    exact ⟨((kn : ℤ) - (k0 : ℤ)).natAbs, habs⟩
  have hspan_le_m : n1 - n0 ≤ k_step * (m - 1) := by
    obtain ⟨k1, hk1_r, hk1, _, _, _, _⟩ := hBprop (n1 : ℤ) (hB'_mem_orig n1 hn1_mem)
    obtain ⟨k0, hk0_r, hk0, _, _, _, _⟩ := hBprop (n0 : ℤ) (hB'_mem_orig n0 hn0_mem)
    have hk1_lt : k1 < m := Finset.mem_range.mp hk1_r
    have hk0_lt : k0 < m := Finset.mem_range.mp hk0_r
    have hdiff : ((n1 - n0 : ℕ) : ℤ) = d * ((k1 : ℤ) - (k0 : ℤ)) := by
      rw [Nat.cast_sub (le_of_lt hn0_lt_n1), hk1, hk0]; ring
    have habs : n1 - n0 = k_step * ((k1 : ℤ) - (k0 : ℤ)).natAbs := by
      have := congrArg Int.natAbs hdiff
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using this
    have hkd : ((k1 : ℤ) - (k0 : ℤ)).natAbs ≤ m - 1 := by omega
    rw [habs]
    exact Nat.mul_le_mul_left k_step hkd
  let q_span : ℕ := (n1 - n0) / k_step
  have hq_span_eq : q_span * k_step = n1 - n0 := Nat.div_mul_cancel (hdvd_step n1 hn1_mem)
  have hq_span_pos : 1 ≤ q_span := by
    by_contra h0
    have hq0 : q_span = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hq0, zero_mul] at hq_span_eq
    omega
  let m' : ℕ := q_span + 1
  have hm'_ge2 : 2 ≤ m' := by omega
  have hm'_le_m : m' ≤ m := by
    have : q_span ≤ m - 1 := by
      have h1 : k_step * q_span ≤ k_step * (m - 1) := by linarith [hq_span_eq, hspan_le_m]
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    omega
  set h : ℝ := ((n1 - n0 : ℕ) : ℝ)
  have hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ) := by
    dsimp only [h, m']
    simp only [Nat.add_sub_cancel]
    exact_mod_cast hq_span_eq.symm
  have hk_le_h : (k_step : ℝ) ≤ h := by
    rw [hh_eq]
    have h1 : (1 : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m' - 1 by omega)
    nlinarith [show (0 : ℝ) ≤ (k_step : ℝ) by positivity]
  have hh_le_N : h ≤ N := by
    have h0 := (hB'_prop n0 hn0_mem).1
    have h1 := (hB'_prop n1 hn1_mem).2
    have hsub : h = (n1 : ℝ) - (n0 : ℝ) := by
      dsimp only [h]
      exact Nat.cast_sub (le_of_lt hn0_lt_n1)
    linarith
  have hdisc_n : ∀ n ∈ B',
      ‖fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight N) x ^ 2 -
          arcModel N (arcQ N) (arcQ N) (majorProfile N) x ^ 2) (n : ℤ) -
        (((goldbachR n - (n : ℝ) * singularSeriesS n) * Real.exp (-(n : ℝ) / N) : ℝ) : ℂ)‖ ≤
      Cdisc * N ^ (11 / 16 : ℝ) := by
    intro n hn
    exact hdisc N n hN3000 (hB'_prop n hn).1 (hB'_prop n hn).2 (hB'_even n hn)
  have hlow := fourier_sum_lower_bound hN0 hϑ0 hCdisc hN_ge hϑsmall hsgn_abs hB'_prop hB'_sign hdisc_n
  have hlow_pow : ((1 / 2) * Real.exp (-2) * ϑ * N * (B'.card : ℝ)) ^ (2 * j) ≤
      ‖∑ n ∈ B', fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight N) x ^ 2 -
        arcModel N (arcQ N) (arcQ N) (majorProfile N) x ^ 2) (n : ℤ)‖ ^ (2 * j) :=
    pow_le_pow_left₀ (by positivity) hlow (2 * j)
  have hhold := fourier_sum_holder_2j (B' := B') hN1 j hj
  obtain ⟨hFJ_en, hD_en⟩ := pm_energy_bounds hN3 (hJ_en N hN3)
  have hsob := sobolev_grid_energy_pow hN3 hj hk_step_pos hm'_ge2 rfl hh_eq hk_le_h hh_le_N hC7
    hge_n0 hle_n1 hdvd_step (fun β => hlem7 N k_step h β hN3 hk_step_pos hk_le_h hh_le_N)
  have hFJ_pow : (∫ x : AddCircle (1 : ℝ),
      ‖positiveFrequencySeries (mangoldtWeight N) x +
        arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle) ^ j ≤
      (CFJ * N * L) ^ j :=
    pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hFJ_en j
  have hD_pow : (∫ x : AddCircle (1 : ℝ),
      ‖circleDiscrepancy N x‖ ^ 2 ∂haarAddCircle) ^ (j - 1) ≤
      (CFJ * N * L) ^ (j - 1) :=
    pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hD_en (j - 1)
  have hsob_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ),
      ‖circleDiscrepancy N x‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle :=
    MeasureTheory.integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)
  have hE_nat_nn : 0 ≤ energyNat j B' := by
    unfold energyNat
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hprod_le :
      ((1 / 2) * Real.exp (-2) * ϑ * N * (B'.card : ℝ)) ^ (2 * j) ≤
      (CFJ * N * L) ^ j * ((20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B') *
        (CFJ * N * L) ^ (j - 1)) := by
    refine hlow_pow.trans (hhold.trans ?_)
    have hsob_rhs_nn : 0 ≤ 20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B' := by
      exact mul_nonneg (by positivity) hE_nat_nn
    have hinner := mul_le_mul hsob hD_pow (pow_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) _) hsob_rhs_nn
    exact mul_le_mul hFJ_pow hinner (mul_nonneg hsob_nn (pow_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) _))
      (by positivity)
  have hE_nn : 0 ≤ energy j B := by rwa [← henergy_eq]
  rw [hcard_eq, henergy_eq] at hprod_le
  have hsqrt_le : Real.sqrt (m' : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hm'_le_m)
  have hLHS_rewrite :
      ((1 / 2) * Real.exp (-2) * ϑ * N * (B.card : ℝ)) ^ (2 * j) =
      ((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) ^ j * (B.card : ℝ) ^ (2 * j) := by
    rw [mul_pow, pow_mul ((1 / 2) * Real.exp (-2) * ϑ * N) 2 j]
    congr 1
    congr 1
    have he4 : Real.exp (-2) ^ 2 = Real.exp (-4) := by rw [sq, ← Real.exp_add]; norm_num
    calc ((1 / 2) * Real.exp (-2) * ϑ * N) ^ 2
        = (1 / 4) * Real.exp (-2) ^ 2 * ϑ ^ 2 * N ^ 2 := by ring
      _ = (1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2 := by rw [he4]
  have h20j_le : 20 * (j : ℝ) * C7 ≤ (40 * C7') ^ j := by
    have hj_pow : (j : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
    have h20_pow : (20 : ℝ) ≤ (20 : ℝ) ^ j := by
      have : (20 : ℝ) ^ 1 ≤ (20 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj
      simpa using this
    have hC7_pow : C7 ≤ C7' ^ j := hC7_le.trans (by
      have : C7' ^ 1 ≤ C7' ^ j := pow_le_pow_right₀ hC7'1 hj
      simpa using this)
    calc 20 * (j : ℝ) * C7
        ≤ (20 : ℝ) ^ j * (2 : ℝ) ^ j * C7' ^ j := by
          have h1 := mul_le_mul h20_pow hj_pow (by positivity) (by positivity)
          exact mul_le_mul h1 hC7_pow hC7.le (by positivity)
      _ = (40 * C7') ^ j := by rw [← mul_pow, ← mul_pow]; ring
  have hCFJ_pow : CFJ ^ j * CFJ ^ (j - 1) ≤ (CFJ ^ 2) ^ j := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hCFJ1 (by omega)
  have hN_pow : N ^ j * N * N ^ (j - 1) = (N ^ 2) ^ j := by
    have h1 : N ^ j * N * N ^ (j - 1) = N ^ (j + 1 + (j - 1)) := by
      rw [← pow_succ, ← pow_add]
    rw [h1, show j + 1 + (j - 1) = 2 * j by omega, pow_mul]
  have hL_pow : L ^ j * L ^ 2 * L ^ (j - 1) = L ^ (2 * j + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hRHS_simp :
      (CFJ * N * L) ^ j * ((20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energy j B) *
        (CFJ * N * L) ^ (j - 1)) ≤
      (40 * C7' * CFJ ^ 2) ^ j * (N ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B := by
    have heq :
        (CFJ * N * L) ^ j * ((20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energy j B) *
          (CFJ * N * L) ^ (j - 1)) =
        (20 * (j : ℝ) * C7) * (CFJ ^ j * CFJ ^ (j - 1)) * (N ^ j * N * N ^ (j - 1)) *
          (L ^ j * L ^ 2 * L ^ (j - 1)) * Real.sqrt (m' : ℝ) * energy j B := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    rw [heq, hN_pow, hL_pow]
    have h1 : (20 * (j : ℝ) * C7) * (CFJ ^ j * CFJ ^ (j - 1)) ≤ (40 * C7' * CFJ ^ 2) ^ j := by
      calc (20 * (j : ℝ) * C7) * (CFJ ^ j * CFJ ^ (j - 1))
          ≤ (40 * C7') ^ j * (CFJ ^ 2) ^ j := mul_le_mul h20j_le hCFJ_pow (by positivity) (by positivity)
        _ = (40 * C7' * CFJ ^ 2) ^ j := by rw [← mul_pow]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (N ^ 2) ^ j * L ^ (2 * j + 1))
    have h3 := mul_le_mul h2 hsqrt_le (Real.sqrt_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 hE_nn
    linarith [show (40 * C7' * CFJ ^ 2) ^ j * ((N ^ 2) ^ j * L ^ (2 * j + 1)) * Real.sqrt (m : ℝ) * energy j B =
      (40 * C7' * CFJ ^ 2) ^ j * (N ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B by ring]
  have hcomb := hLHS_rewrite.symm.trans_le (hprod_le.trans hRHS_simp)
  have hden_pos : 0 < ((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) ^ j := by positivity
  have hRHS_fac :
      (40 * C7' * CFJ ^ 2) ^ j * (N ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B =
      ((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) ^ j *
      ((Cmom / ϑ ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B) := by
    have hbase : ((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) * (Cmom / ϑ ^ 2) =
        (40 * C7' * CFJ ^ 2) * N ^ 2 := by
      have hexp : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
      have hϑ2 : ϑ ^ 2 ≠ 0 := (pow_pos hϑ0 2).ne'
      dsimp only [Cmom]
      calc ((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) * (160 * Real.exp 4 * C7' * CFJ ^ 2 / ϑ ^ 2)
          = (Real.exp (-4) * Real.exp 4) * (ϑ ^ 2 / ϑ ^ 2) * (40 * C7' * CFJ ^ 2 * N ^ 2) := by ring
        _ = (40 * C7' * CFJ ^ 2) * N ^ 2 := by rw [hexp, div_self hϑ2]; ring
    calc (40 * C7' * CFJ ^ 2) ^ j * (N ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B
        = ((40 * C7' * CFJ ^ 2) * N ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B := by
          rw [← mul_pow (40 * C7' * CFJ ^ 2) (N ^ 2) j]
      _ = (((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) * (Cmom / ϑ ^ 2)) ^ j *
          L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B := by rw [← hbase]
      _ = ((1 / 4) * Real.exp (-4) * ϑ ^ 2 * N ^ 2) ^ j *
          ((Cmom / ϑ ^ 2) ^ j * L ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j B) := by
          rw [mul_pow]; ring
  rw [hRHS_fac] at hcomb
  exact le_of_mul_le_mul_left hcomb hden_pos

end

end KcDevProgSqrt
