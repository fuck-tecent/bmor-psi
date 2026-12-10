import Mathlib
import Main
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceShiftedFourier

namespace KcFirstPrimePlace

open Real Complex MeasureTheory Set Finset Filter ArithmeticFunction DirichletCharacter
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle
open scoped BigOperators Classical

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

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
lemma sobolev_grid_energy_pow_shifted (y : ℝ)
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
      ‖circleDiscrepancy N (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle ≤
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
  let Dy : AddCircle (1 : ℝ) → ℂ := fun x => circleDiscrepancy N (x + (y : AddCircle (1 : ℝ)))
  have hD_meas : Measurable (fun x : AddCircle (1 : ℝ) => ‖Dy x‖ ^ 2) := by
    have h0 : Measurable (fun x : AddCircle (1 : ℝ) => ‖circleDiscrepancy N x‖ ^ 2) :=
      (((series_continuous (mangoldtWeight_summable hN1)).measurable.sub
        (measurable_arcModel_majorProfile hN0 (arcQ N) (arcQ N))).norm).pow_const 2
    exact h0.comp (measurable_id.add_const (y : AddCircle (1 : ℝ)))
  obtain ⟨MD, hMD⟩ := circleDiscrepancy_norm_sq_bounded hN
  have hDy_bd : ∀ x : AddCircle (1 : ℝ), ‖Dy x‖ ^ 2 ≤ MD := fun x => hMD (x + (y : AddCircle (1 : ℝ)))
  have hD_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ => ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ => ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2) :=
      hD_meas.comp (QuotientAddGroup.continuous_mk).measurable
    refine (intervalIntegrable_const (c := MD) (μ := volume) (a := a) (b := b)).mono_fun'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hDy_bd _
  have hDTB_ii (a b : ℝ) :
      IntervalIntegrable (fun t : ℝ =>
        ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) volume a b := by
    have hm : Measurable (fun t : ℝ =>
        ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2) :=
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
    exact mul_le_mul (hDy_bd _) (hg_bd t) (sq_nonneg _) (le_trans (sq_nonneg _) (hDy_bd (t : AddCircle (1 : ℝ))))
  have hcircle_to_grid :
      ∫ x : AddCircle (1 : ℝ), ‖Dy x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle =
      ∑ i ∈ Finset.range (m' - 1), ∑ r ∈ Finset.range k_step,
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
    have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : ∫ t in (0 : ℝ)..1,
        ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖TB (t : AddCircle (1 : ℝ))‖ ^ (2 * j) =
        ∫ t in (0 : ℝ)..1,
        ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [hg_norm, ← pow_mul, mul_comm j 2]
    rw [hcongr]
    have houter : ∫ t in (0 : ℝ)..1,
        ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 =
        ∑ r ∈ Finset.range k_step,
          ∫ t in ((r : ℝ) / (k_step : ℝ))..(((r + 1 : ℕ) : ℝ) / (k_step : ℝ)),
            ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 := by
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
  change ∫ x : AddCircle (1 : ℝ), ‖Dy x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle ≤
    20 * (j : ℝ) * C7 * N * L ^ 2 * Real.sqrt (m' : ℝ) * energyNat j B'
  rw [hcircle_to_grid]
  have hinner_i (i : ℕ) :
      ∑ r ∈ Finset.range k_step,
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
      S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) := by
    have hS0 : 0 ≤ S i := le_trans (sq_nonneg _) (hS_bd i ((i : ℝ) / h) ⟨le_rfl,
      div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le⟩)
    have hterm_r (r : ℕ) :
        ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
          ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
        S i * ∫ u in -(1 / h)..(1 / h),
          ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
      have hle_ab : (r : ℝ) / (k_step : ℝ) + (i : ℝ) / h ≤ (r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h := by
        have : (i : ℝ) / h ≤ ((i + 1 : ℕ) : ℝ) / h :=
          div_le_div_of_nonneg_right (by push_cast; linarith) hh_pos.le
        linarith
      have hmono :
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2 ≤
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            (S i * ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2) := by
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
      have hDy_coe (u : ℝ) :
          Dy ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) =
          circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) := by
        dsimp only [Dy]
        congr 1
        have hadd : ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ)) =
            ((((i : ℝ) / h) + (r : ℝ) / (k_step : ℝ) + u + y : ℝ) : AddCircle (1 : ℝ)) := rfl
        rw [hadd]
        congr 1; ring
      have hshift :
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 =
          ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        have hcongr_u : ∫ u in (0 : ℝ)..(1 / h),
            ‖Dy ((((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 =
            ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_congr fun u _ => by rw [hDy_coe u]
        rw [← hcongr_u, intervalIntegral.integral_comp_add_left
          (fun t : ℝ => ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2)
          ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)) (a := 0) (b := 1 / h)]
        congr 1
        · ring
        · push_cast; field_simp [hh_pos.ne']; ring
      have henlarge :
          ∫ u in (0 : ℝ)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
          ∫ u in -(1 / h)..(1 / h),
            ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
        have hii_u (a b : ℝ) : IntervalIntegrable (fun u : ℝ =>
            ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2)
            volume a b := by
          have h1 : IntervalIntegrable (fun u : ℝ =>
              ‖Dy ((((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) volume a b := by
            simpa using (hD_ii (a + ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)))
              (b + ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ)))).comp_add_left
              ((i : ℝ) / h + (r : ℝ) / (k_step : ℝ))
          refine h1.congr fun u _ => ?_
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hDy_coe u)
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hii_u (-(1 / h)) 0) (hii_u 0 (1 / h))
        have hneg0 : 0 ≤ ∫ u in -(1 / h)..(0 : ℝ),
            ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_nonneg (by linarith [show (0 : ℝ) < 1 / h by positivity])
            (fun _ _ => sq_nonneg _)
        linarith
      rw [hshift] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left henlarge hS0)
    calc ∑ r ∈ Finset.range k_step,
          ∫ t in ((r : ℝ) / (k_step : ℝ) + (i : ℝ) / h)..((r : ℝ) / (k_step : ℝ) + ((i + 1 : ℕ) : ℝ) / h),
            ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
        ≤ ∑ r ∈ Finset.range k_step,
            (S i * ∫ u in -(1 / h)..(1 / h),
              ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) :=
          Finset.sum_le_sum (fun r _ => hterm_r r)
      _ = S i * ∑ r ∈ Finset.range k_step,
            ∫ u in -(1 / h)..(1 / h),
              ‖circleDiscrepancy N ((((i : ℝ) / h + y) + (r : ℝ) / (k_step : ℝ) + u : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ S i * (C7 * N * Real.sqrt ((k_step : ℝ) / h) * L ^ 2) :=
          mul_le_mul_of_nonneg_left (hlem7 ((i : ℝ) / h + y)) hS0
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
          ‖Dy (t : AddCircle (1 : ℝ))‖ ^ 2 * ‖g t‖ ^ 2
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


/-- `∫ ‖∑_{n ∈ B'} e(-nx)‖^(2j) dx = energyNat j B'`. -/
lemma trig_poly_L2j_eq_energyNat (B' : Finset ℕ) (j : ℕ) :
    ∫ x : AddCircle (1 : ℝ), ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle =
      energyNat j B' := by
  let T := Fintype.piFinset (fun _ : Fin j => B')
  let val : (Fin j → ℕ) → ℕ := fun f => ∑ i : Fin j, f i
  let Sj : Finset ℕ := T.image val
  let cj : ℕ → ℂ := fun s => (((T.filter (fun f => val f = s)).card : ℕ) : ℂ)
  let g : ℝ → ℂ := fun t =>
    ∑ s ∈ Sj, cj s * Complex.exp (-2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ))
  have hcj_sq : ∑ s ∈ Sj, ‖cj s‖ ^ 2 = energyNat j B' := by
    have h1 : ∑ s ∈ Sj, ‖cj s‖ ^ 2 = ∑ s ∈ Sj, ((T.filter (fun f => val f = s)).card : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun s _ => by dsimp only [cj]; rw [Complex.norm_natCast]
    rw [h1]
    have hcard_sum (s : ℕ) : ((T.filter (fun f => val f = s)).card : ℝ) =
        ∑ f ∈ T, if val f = s then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
    simp_rw [sq, hcard_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ => ?_
    have hmem : val f ∈ Sj := Finset.mem_image_of_mem val hf
    rw [Finset.sum_eq_single (val f)]
    · simp [val, eq_comm]
    · intro s _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  have hg_eq (t : ℝ) :
      g t = (∑ n ∈ B', fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))) ^ j := by
    rw [Finset.sum_pow']
    have hprod_exp (f : Fin j → ℕ) :
        (∏ i : Fin j, fourier (-(f i : ℤ)) (t : AddCircle (1 : ℝ))) =
        Complex.exp (-2 * Real.pi * Complex.I * ((val f : ℕ) : ℂ) * (t : ℂ)) := by
      have hterm (i : Fin j) :
          fourier (-(f i : ℤ)) (t : AddCircle (1 : ℝ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ((f i : ℕ) : ℂ) * (t : ℂ)) := by
        rw [fourier_coe_apply]; congr 1; push_cast; ring
      simp_rw [hterm, ← Complex.exp_sum]
      congr 1
      dsimp only [val]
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
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = haarAddCircle := by
    simp [AddCircle.volume_eq_smul_haarAddCircle]
  rw [← hvol, ← AddCircle.integral_preimage (T := (1 : ℝ)) (t := (0 : ℝ)), zero_add,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hcongr : ∫ t in (0 : ℝ)..1, ‖∑ n ∈ B', fourier (-(n : ℤ)) (t : AddCircle (1 : ℝ))‖ ^ (2 * j) =
      ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hg_eq, norm_pow, ← pow_mul, mul_comm j 2]
  rw [hcongr]
  have hp := trig_poly_parseval_period_gen Sj 1 le_rfl (fun s _ => one_dvd s) cj
  rw [hcj_sq] at hp
  simpa [g] using hp

/-- General `2j`-th moment Cauchy-Schwarz + Hölder bound for `∫ A(x) * D(x) * TB(x)`. -/
lemma product_holder_2j
    {A D : AddCircle (1 : ℝ) → ℂ} {B' : Finset ℕ} {j : ℕ} (hj : 1 ≤ j)
    (hA : MemLp A 2 haarAddCircle) (hD : MemLp D 2 haarAddCircle) :
    ‖∫ x : AddCircle (1 : ℝ), A x * D x * (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      (∫ x : AddCircle (1 : ℝ), ‖A x‖ ^ 2 ∂haarAddCircle) ^ j *
      ((∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle) *
       (∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 ∂haarAddCircle) ^ (j - 1)) := by
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  have hnorm_le :
      ‖∫ x : AddCircle (1 : ℝ), A x * D x * TB x ∂haarAddCircle‖ ≤
      ∫ x : AddCircle (1 : ℝ), ‖A x‖ * (‖D x‖ * ‖TB x‖) ∂haarAddCircle := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [norm_mul, norm_mul]; ring
  have hA2 : Integrable (fun x => ‖A x‖ ^ 2) haarAddCircle := hA.norm.integrable_sq
  have hD2 : Integrable (fun x => ‖D x‖ ^ 2) haarAddCircle := hD.norm.integrable_sq
  have hTB_cont : Continuous TB := continuous_sum_finset B' _ fun n _ => (fourier (-(n : ℤ))).continuous
  have hTB_bd : ∀ x : AddCircle (1 : ℝ), ‖TB x‖ ≤ (B'.card : ℝ) := fun x => by
    dsimp only [TB]
    calc ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
      _ = (B'.card : ℝ) := by simp
  have hDTB_pow_int (k : ℕ) : Integrable (fun x : AddCircle (1 : ℝ) =>
      ‖D x‖ ^ 2 * (‖TB x‖ ^ 2) ^ k) haarAddCircle := by
    refine (hD2.const_mul (((B'.card : ℝ) ^ 2) ^ k)).mono'
      ((hD.norm.aestronglyMeasurable.pow 2).mul ((hTB_cont.norm.aestronglyMeasurable.pow 2).pow k))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (‖TB x‖ ^ 2) ^ k ≤ ((B'.card : ℝ) ^ 2) ^ k :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hTB_bd x) 2) k
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖D x‖)
    linarith
  have hDTB_int : Integrable (fun x : AddCircle (1 : ℝ) => (‖D x‖ * ‖TB x‖) ^ 2) haarAddCircle := by
    simpa [mul_pow] using hDTB_pow_int 1
  have hprod_int : Integrable (fun x : AddCircle (1 : ℝ) => ‖A x‖ * (‖D x‖ * ‖TB x‖)) haarAddCircle := by
    have h1 : Integrable (fun x => ‖A x‖ * ‖D x‖) haarAddCircle :=
      memLp_one_iff_integrable.mp (hA.norm.fun_mul hD.norm)
    refine (h1.const_mul (B'.card : ℝ)).mono'
      (hA.norm.aestronglyMeasurable.mul (hD.norm.aestronglyMeasurable.mul hTB_cont.norm.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (hTB_bd x) (mul_nonneg (norm_nonneg (A x)) (norm_nonneg (D x)))
    linarith
  have hcs := integral_mul_sq_le (fun _ => norm_nonneg _) (fun _ => by positivity) hA2 hDTB_int hprod_int
  have hcs2 : ‖∫ x : AddCircle (1 : ℝ), A x * D x * TB x ∂haarAddCircle‖ ^ 2 ≤
      (∫ x : AddCircle (1 : ℝ), ‖A x‖ ^ 2 ∂haarAddCircle) *
      (∫ x : AddCircle (1 : ℝ), ‖D x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle) := by
    have hmul_pow : (fun x : AddCircle (1 : ℝ) => (‖D x‖ * ‖TB x‖) ^ 2) =
        (fun x : AddCircle (1 : ℝ) => ‖D x‖ ^ 2 * ‖TB x‖ ^ 2) := by ext x; ring
    rw [hmul_pow] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hpow := pow_le_pow_left₀ (sq_nonneg _) hcs2 j
  rw [← pow_mul, mul_pow] at hpow
  have hhold := integral_weighted_holder_pow j hj
    (fun x => sq_nonneg ‖D x‖) (fun x => sq_nonneg ‖TB x‖)
    hD2 (by simpa [pow_one] using hDTB_pow_int 1) (hDTB_pow_int j)
  have hpow_eq : (fun x : AddCircle (1 : ℝ) => ‖D x‖ ^ 2 * (‖TB x‖ ^ 2) ^ j) =
      (fun x : AddCircle (1 : ℝ) => ‖D x‖ ^ 2 * ‖TB x‖ ^ (2 * j)) := by ext x; rw [← pow_mul]
  rw [hpow_eq] at hhold
  have hA_nn : 0 ≤ (∫ x : AddCircle (1 : ℝ), ‖A x‖ ^ 2 ∂haarAddCircle) ^ j :=
    pow_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) j
  exact hpow.trans (mul_le_mul_of_nonneg_left hhold hA_nn)

/-- Pointwise orthogonality of `arcModelLow` and `arcModelHigh` implies `‖J2‖_2^2 ≤ ‖J‖_2^2`. -/
lemma arcModelHigh_L2_le {N : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hQ0 : 1 ≤ Q0) (hQ0Q : Q0 ≤ Q)
    (h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N) :
    ∫ x : AddCircle (1 : ℝ), ‖arcModelHigh N Q0 Q x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x : AddCircle (1 : ℝ), ‖arcModel N (Q : ℝ) Q (majorProfile N) x‖ ^ 2 ∂haarAddCircle := by
  have hJ2_int : Integrable (fun x => ‖arcModelHigh N Q0 Q x‖ ^ 2) haarAddCircle :=
    (arcModelHigh_memLp hN Q0 Q 2).norm.integrable_sq
  have hJ_int : Integrable (fun x => ‖arcModel N (Q : ℝ) Q (majorProfile N) x‖ ^ 2) haarAddCircle :=
    (arcModel_memLp N (Q : ℝ) Q (majorProfile N) (majorProfile_continuous hN) 2).norm.integrable_sq
  refine MeasureTheory.integral_mono hJ2_int hJ_int fun x => ?_
  have hmul0 : arcModelLow N Q0 Q x * arcModelHigh N Q0 Q x = 0 := by
    have h0 := arcModelLow_mul_arcModelHigh_shifted hN hQ0 hQ0Q h3Q2 (y := 0)
      (by rw [abs_zero]; positivity) x
    have hadd0 : x + ((0 : ℝ) : AddCircle (1 : ℝ)) = x := by simp
    rwa [hadd0] at h0
  rw [arcModel_split hQ0Q x]
  rcases mul_eq_zero.mp hmul0 with hL0 | hH0
  · rw [hL0, zero_add]
  · rw [hH0, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- `L²`/`L⁴` Hölder interpolation for `arcModelHigh` at exponent `2p = 4j/(2j-1)`. -/
private lemma arcModelHigh_Lp_interp
    {N M : ℝ} {Q0 Q j : ℕ} (hN : 0 < N) (hj : 2 ≤ j)
    (hJ2_ae_le : ∀ᵐ x ∂haarAddCircle, ‖arcModelHigh N Q0 Q x‖ ≤ M) :
    let J2 := arcModelHigh N Q0 Q
    let p : ℝ := (2 * j : ℝ) / ((2 * j : ℝ) - 1)
    let q' : ℝ := (2 * j : ℝ) - 1
    let p' : ℝ := q' / (q' - 1)
    ∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle ≤
      (∫ x, ‖J2 x‖ ^ 2 ∂haarAddCircle) ^ (1 / p') *
      (∫ x, ‖J2 x‖ ^ 4 ∂haarAddCircle) ^ (1 / q') := by
  dsimp only
  let J2 := arcModelHigh N Q0 Q
  let p : ℝ := (2 * j : ℝ) / ((2 * j : ℝ) - 1)
  let q' : ℝ := (2 * j : ℝ) - 1
  let p' : ℝ := q' / (q' - 1)
  have hJ2_aesm : AEStronglyMeasurable J2 haarAddCircle := (arcModelHigh_memLp hN Q0 Q ⊤).aestronglyMeasurable
  have hj_R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hq'_gt1 : 1 < q' := by dsimp only [q']; linarith
  have hq'sub_pos : 0 < q' - 1 := by linarith
  have hp'_gt1 : 1 < p' := by dsimp only [p']; rw [one_lt_div hq'sub_pos]; linarith
  have hpq' : Real.HolderConjugate p' q' := by
    refine Real.holderConjugate_iff.mpr ⟨hp'_gt1, ?_⟩
    dsimp only [p']; field_simp [hq'_gt1.ne', hq'sub_pos.ne']; ring
  have h2p_split : ∀ x, ‖J2 x‖ ^ (2 * p) =
      (‖J2 x‖ ^ (2 : ℝ)) ^ (1 / p') * (‖J2 x‖ ^ (4 : ℝ)) ^ (1 / q') := fun x => by
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
    by_cases h0 : ‖J2 x‖ = 0
    · rw [h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
      congr 1; dsimp only [p, p', q']; field_simp [hq'_gt1.ne', hq'sub_pos.ne']; ring
  have hF1_mem : MemLp (fun x => (‖J2 x‖ ^ (2 : ℝ)) ^ (1 / p')) (ENNReal.ofReal p') haarAddCircle := by
    refine MemLp.of_bound (((hJ2_aesm.norm.aemeasurable.pow_const 2).pow_const (1 / p')).aestronglyMeasurable) ((M ^ (2 : ℝ)) ^ (1 / p')) ?_
    filter_upwards [hJ2_ae_le] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num)) (by positivity)
  have hF2_mem : MemLp (fun x => (‖J2 x‖ ^ (4 : ℝ)) ^ (1 / q')) (ENNReal.ofReal q') haarAddCircle := by
    refine MemLp.of_bound (((hJ2_aesm.norm.aemeasurable.pow_const 4).pow_const (1 / q')).aestronglyMeasurable) ((M ^ (4 : ℝ)) ^ (1 / q')) ?_
    filter_upwards [hJ2_ae_le] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_le_rpow (norm_nonneg _) hx (by norm_num)) (by positivity)
  have hfun_eq : (fun x => ‖J2 x‖ ^ (2 * p)) =
      fun x => (‖J2 x‖ ^ (2 : ℝ)) ^ (1 / p') * (‖J2 x‖ ^ (4 : ℝ)) ^ (1 / q') := funext h2p_split
  rw [hfun_eq]
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq'
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)
    hF1_mem hF2_mem
  have hr1 : ∀ x, ((‖J2 x‖ ^ (2 : ℝ)) ^ (1 / p')) ^ p' = ‖J2 x‖ ^ 2 := fun x => by
    rw [← Real.rpow_mul (Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel (by linarith),
      Real.rpow_one, Real.rpow_two]
  have hr2 : ∀ x, ((‖J2 x‖ ^ (4 : ℝ)) ^ (1 / q')) ^ q' = ‖J2 x‖ ^ 4 := fun x => by
    rw [← Real.rpow_mul (Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel (by linarith),
      Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [hr1, hr2] using h

/-- Cauchy-Schwarz reduction `∫ (‖J2(x+y)‖ * ‖J2 x‖)^p ≤ ∫ ‖J2 x‖^(2*p)`. -/
private lemma arcModelHigh_shifted_prod_Lp
    {N M p : ℝ} {Q0 Q : ℕ} (hN : 0 < N) (hp : 1 < p) (y : ℝ)
    (hJ2_ae_le : ∀ᵐ x ∂haarAddCircle, ‖arcModelHigh N Q0 Q x‖ ≤ M) :
    let J2 := arcModelHigh N Q0 Q
    ∫ x, (‖J2 (x + (y : AddCircle (1 : ℝ)))‖ * ‖J2 x‖) ^ p ∂haarAddCircle ≤
      ∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle := by
  dsimp only
  let J2 := arcModelHigh N Q0 Q
  have hJ2_aesm : AEStronglyMeasurable J2 haarAddCircle := (arcModelHigh_memLp hN Q0 Q ⊤).aestronglyMeasurable
  have hJ2p_mem : MemLp (fun x => ‖J2 x‖ ^ p) (ENNReal.ofReal 2) haarAddCircle := by
    refine MemLp.of_bound (hJ2_aesm.norm.aemeasurable.pow_const p).aestronglyMeasurable (M ^ p) ?_
    filter_upwards [hJ2_ae_le] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
  have hJ2p_sh_mem : MemLp (fun x => ‖J2 (x + (y : AddCircle (1 : ℝ)))‖ ^ p) (ENNReal.ofReal 2) haarAddCircle :=
    hJ2p_mem.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have hrew : (fun x => (‖J2 (x + (y : AddCircle (1 : ℝ)))‖ * ‖J2 x‖) ^ p) =
      fun x => ‖J2 (x + (y : AddCircle (1 : ℝ)))‖ ^ p * ‖J2 x‖ ^ p := by
    ext x; exact Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  rw [hrew]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hJ2p_sh_mem hJ2p_mem
  have hsq_eq : ∀ z : ℂ, (‖z‖ ^ p) ^ (2 : ℝ) = ‖z‖ ^ (2 * p) := fun z => by
    rw [← Real.rpow_mul (norm_nonneg _), mul_comm p 2]
  simp_rw [hsq_eq] at hcs
  have hsh : ∫ x, ‖J2 (x + (y : AddCircle (1 : ℝ)))‖ ^ (2 * p) ∂haarAddCircle =
      ∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle :=
    MeasureTheory.integral_add_right_eq_self (fun x => ‖J2 x‖ ^ (2 * p)) (y : AddCircle (1 : ℝ))
  rw [hsh] at hcs
  have hnn : 0 ≤ ∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle :=
    MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hprod_self : (∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle) ^ (1 / 2 : ℝ) *
      (∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle) ^ (1 / 2 : ℝ) =
      ∫ x, ‖J2 x‖ ^ (2 * p) ∂haarAddCircle := by
    rw [← Real.rpow_add' hnn (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]; norm_num
  linarith

/-- Higher-moment (`2j`) Hölder + `L²`/`L⁴` interpolation bound on `∫ J2(x+y) J2(x) TB(x) dx`. -/
lemma arcModelHigh_shifted_holder_2j
    {N : ℝ} {Q0 Q j : ℕ} {B' : Finset ℕ}
    (hN : 0 < N) (hj : 1 ≤ j) (y : ℝ) :
    ‖∫ x : AddCircle (1 : ℝ),
        arcModelHigh N Q0 Q (x + (y : AddCircle (1 : ℝ))) * arcModelHigh N Q0 Q x *
          (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      (∫ x : AddCircle (1 : ℝ), ‖arcModelHigh N Q0 Q x‖ ^ 2 ∂haarAddCircle) ^ (2 * j - 2) *
      (∫ x : AddCircle (1 : ℝ), ‖arcModelHigh N Q0 Q x‖ ^ 4 ∂haarAddCircle) *
      energyNat j B' := by
  let J2 : AddCircle (1 : ℝ) → ℂ := arcModelHigh N Q0 Q
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  have hTB_cont : Continuous TB := continuous_sum_finset B' _ fun n _ => (fourier (-(n : ℤ))).continuous
  have hTB_bd : ∀ x : AddCircle (1 : ℝ), ‖TB x‖ ≤ (B'.card : ℝ) := fun x => by
    dsimp only [TB]
    calc ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ≤ ∑ n ∈ B', ‖fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
      _ = (B'.card : ℝ) := by simp
  have hTB_mem (r : ENNReal) : MemLp TB r haarAddCircle :=
    MemLp.of_bound hTB_cont.aestronglyMeasurable (B'.card : ℝ) (Filter.Eventually.of_forall hTB_bd)
  have hTB_L2j : ∫ x : AddCircle (1 : ℝ), ‖TB x‖ ^ (2 * j) ∂haarAddCircle = energyNat j B' :=
    trig_poly_L2j_eq_energyNat B' j
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have h1 := norm_integral_arcModelHigh_shifted_mul_le (N := N) (Q0 := Q0) (Q := Q) hN y (hTB_mem 2)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _),
      Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)] at hsq
    have hTB2 : ∫ x : AddCircle (1 : ℝ), ‖TB x‖ ^ 2 ∂haarAddCircle = energyNat 1 B' := by
      simpa only [mul_one] using hTB_L2j
    rw [hTB2] at hsq
    simpa only [Nat.mul_one, Nat.sub_self, pow_zero, one_mul] using hsq
  · have hJ2_top : MemLp J2 ⊤ haarAddCircle := arcModelHigh_memLp hN Q0 Q ⊤
    have hJ2_aesm : AEStronglyMeasurable J2 haarAddCircle := hJ2_top.aestronglyMeasurable
    have hJ2_sh_aesm : AEStronglyMeasurable (fun x => J2 (x + (y : AddCircle (1 : ℝ)))) haarAddCircle :=
      (hJ2_top.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)).aestronglyMeasurable
    let M : ℝ := (eLpNormEssSup J2 haarAddCircle).toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hJ2_ae_le : ∀ᵐ x ∂haarAddCircle, ‖J2 x‖ ≤ M := by
      have hlt : eLpNormEssSup J2 haarAddCircle ≠ ⊤ := by
        have htop : eLpNorm J2 ⊤ haarAddCircle < ⊤ := hJ2_top.eLpNorm_lt_top
        rw [MeasureTheory.eLpNorm_exponent_top] at htop
        exact htop.ne
        exact hJ2_aesm
      filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := J2) (μ := haarAddCircle)] with x hx
      exact ENNReal.toReal_mono hlt hx
    have hJ2_sh_ae_le : ∀ᵐ x ∂haarAddCircle, ‖J2 (x + (y : AddCircle (1 : ℝ)))‖ ≤ M := by
      have h1 := (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ))).quasiMeasurePreserving.ae
        (p := fun x => ‖J2 x‖ ≤ M) hJ2_ae_le
      exact h1
    have hj_ge2 : 2 ≤ j := hj2
    let p : ℝ := (2 * j : ℝ) / ((2 * j : ℝ) - 1)
    let q : ℝ := (2 * j : ℝ)
    let q' : ℝ := (2 * j : ℝ) - 1
    let p' : ℝ := q' / (q' - 1)
    have hj_R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge2
    have h2j_sub1_pos : (0 : ℝ) < (2 * j : ℝ) - 1 := by linarith
    have hp_gt1 : 1 < p := by dsimp only [p]; rw [one_lt_div h2j_sub1_pos]; linarith
    have hpq : Real.HolderConjugate p q := by
      refine Real.holderConjugate_iff.mpr ⟨hp_gt1, ?_⟩
      dsimp only [p, q]; field_simp [(by linarith : (2 * (j : ℝ)) ≠ 0), h2j_sub1_pos.ne']; ring
    have hH_mem : MemLp (fun x => ‖J2 (x + (y : AddCircle (1 : ℝ)))‖ * ‖J2 x‖) (ENNReal.ofReal p) haarAddCircle := by
      refine MemLp.of_bound (hJ2_sh_aesm.norm.mul hJ2_aesm.norm) (M * M) ?_
      filter_upwards [hJ2_sh_ae_le, hJ2_ae_le] with x hx1 hx2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul hx1 hx2 (norm_nonneg _) hM_nn
    have hstep1 : ‖∫ x, J2 (x + (y : AddCircle (1 : ℝ))) * J2 x * TB x ∂haarAddCircle‖ ≤
        (∫ x, (‖J2 (x + (y : AddCircle (1 : ℝ)))‖ * ‖J2 x‖) ^ p ∂haarAddCircle) ^ (1 / p) *
        (∫ x, ‖TB x‖ ^ q ∂haarAddCircle) ^ (1 / q) := by
      have hnorm : ‖∫ x, J2 (x + (y : AddCircle (1 : ℝ))) * J2 x * TB x ∂haarAddCircle‖ ≤
          ∫ x, (‖J2 (x + (y : AddCircle (1 : ℝ)))‖ * ‖J2 x‖) * ‖TB x‖ ∂haarAddCircle := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only; rw [norm_mul, norm_mul]
      exact hnorm.trans (MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        hH_mem (hTB_mem (ENNReal.ofReal q)).norm)
    have hstep2 := arcModelHigh_shifted_prod_Lp (Q0 := Q0) (Q := Q) hN hp_gt1 y hJ2_ae_le
    have hstep3 := arcModelHigh_Lp_interp (Q0 := Q0) (Q := Q) hN hj_ge2 hJ2_ae_le
    have hI2_nn : 0 ≤ ∫ x, ‖J2 x‖ ^ 2 ∂haarAddCircle := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have hI4_nn : 0 ≤ ∫ x, ‖J2 x‖ ^ 4 ∂haarAddCircle := MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 4
    have hITB_nn : 0 ≤ ∫ x, ‖TB x‖ ^ (2 * j) ∂haarAddCircle := MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
    have hTB_rpow : ∫ x, ‖TB x‖ ^ q ∂haarAddCircle = ∫ x, ‖TB x‖ ^ (2 * j) ∂haarAddCircle := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [q]; rw [show (2 * j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hcomb1 : ‖∫ x, J2 (x + (y : AddCircle (1 : ℝ))) * J2 x * TB x ∂haarAddCircle‖ ≤
        ((∫ x, ‖J2 x‖ ^ 2 ∂haarAddCircle) ^ (1 / p') * (∫ x, ‖J2 x‖ ^ 4 ∂haarAddCircle) ^ (1 / q')) ^ (1 / p) *
        (∫ x, ‖TB x‖ ^ (2 * j) ∂haarAddCircle) ^ (1 / q) := by
      rw [hTB_rpow] at hstep1
      refine hstep1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hITB_nn _))
      exact Real.rpow_le_rpow (MeasureTheory.integral_nonneg fun _ => Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
        (hstep2.trans hstep3) (by positivity)
    have hpow2j := pow_le_pow_left₀ (norm_nonneg _) hcomb1 (2 * j)
    rw [mul_pow] at hpow2j
    have hrTB : ((∫ x, ‖TB x‖ ^ (2 * j) ∂haarAddCircle) ^ (1 / q)) ^ (2 * j) = energyNat j B' := by
      rw [← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul hITB_nn,
        show (1 / q) * ((2 * j : ℕ) : ℝ) = 1 by dsimp only [q]; push_cast; field_simp [(by linarith : (2 * (j : ℝ)) ≠ 0)],
        Real.rpow_one, hTB_L2j]
    have hrJ2 : (((∫ x, ‖J2 x‖ ^ 2 ∂haarAddCircle) ^ (1 / p') *
          (∫ x, ‖J2 x‖ ^ 4 ∂haarAddCircle) ^ (1 / q')) ^ (1 / p)) ^ (2 * j) =
        (∫ x, ‖J2 x‖ ^ 2 ∂haarAddCircle) ^ (2 * j - 2) * (∫ x, ‖J2 x‖ ^ 4 ∂haarAddCircle) := by
      rw [← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hI2_nn _) (Real.rpow_nonneg hI4_nn _),
        ← Real.rpow_mul hI2_nn, ← Real.rpow_mul hI4_nn]
      have hq'sub_ne : q' - 1 ≠ 0 := by dsimp only [q']; linarith
      have he1 : (1 / p') * ((1 / p) * ((2 * j : ℕ) : ℝ)) = ((2 * j - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * j)]; dsimp only [p, p', q']; push_cast
        field_simp [h2j_sub1_pos.ne', hq'sub_ne, (by linarith : (2 * (j : ℝ)) ≠ 0)]; ring
      have he2 : (1 / q') * ((1 / p) * ((2 * j : ℕ) : ℝ)) = 1 := by
        dsimp only [p, q']; push_cast; field_simp [h2j_sub1_pos.ne', (by linarith : (2 * (j : ℝ)) ≠ 0)]
      rw [he1, he2, Real.rpow_natCast, Real.rpow_one]
    rw [hrTB, hrJ2] at hpow2j
    exact hpow2j

end

end KcFirstPrimePlace
