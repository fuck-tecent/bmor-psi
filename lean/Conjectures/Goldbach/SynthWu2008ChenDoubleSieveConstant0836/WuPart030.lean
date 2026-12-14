import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart022
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart025

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFactorExtraction

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev FactorExtractionTuple := (ℕ × ℕ) × (ℕ × ℕ)

def factorExtraction (D r s : ℕ) : FactorExtractionTuple :=
  let Δ' := D.gcd s
  let Δ := D / Δ'
  ((Δ, Δ'), (r / Δ, s / Δ'))

def FactorExtractionValid (D r s : ℕ) (e : FactorExtractionTuple) : Prop :=
  0 < e.1.1 ∧ 0 < e.1.2 ∧ 0 < e.2.1 ∧ 0 < e.2.2 ∧
    D = e.1.1 * e.1.2 ∧ r = e.1.1 * e.2.1 ∧ s = e.1.2 * e.2.2 ∧
    e.2.2.Coprime e.1.1

theorem factorExtraction_valid {D r s : ℕ}
    (hD : 0 < D) (hr : 0 < r) (hs : 0 < s) (hd : D ∣ r * s) :
    FactorExtractionValid D r s (factorExtraction D r s) := by
  let g := D.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hD
  have hgD : g ∣ D := Nat.gcd_dvd_left D s
  have hgs : g ∣ s := Nat.gcd_dvd_right D s
  have hΔ : 0 < D / g := Nat.div_pos (Nat.le_of_dvd hD hgD) hg
  have hc : (D / g).Coprime (s / g) :=
    Nat.gcd_div_gcd_div_gcd_of_pos_left hD
  have hd' : D / g ∣ r * (s / g) := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    calc
      g * (D / g) = D := Nat.mul_div_cancel' hgD
      _ ∣ r * s := hd
      _ = g * (r * (s / g)) := by
        rw [mul_left_comm, Nat.mul_div_cancel' hgs]
  have hΔr : D / g ∣ r := hc.dvd_mul_right.mp hd'
  refine ⟨hΔ, hg, Nat.div_pos (Nat.le_of_dvd hr hΔr) hΔ,
    Nat.div_pos (Nat.le_of_dvd hs hgs) hg, ?_, ?_, ?_, hc.symm⟩
  · exact (Nat.div_mul_cancel hgD).symm
  · exact (Nat.mul_div_cancel' hΔr).symm
  · exact (Nat.mul_div_cancel' hgs).symm

theorem factorExtraction_unique {D r s : ℕ} {e : FactorExtractionTuple}
    (he : FactorExtractionValid D r s e) : e = factorExtraction D r s := by
  obtain ⟨hΔ, hΔ', _, _, hD, hr, hs, hc⟩ := he
  have hg : D.gcd s = e.1.2 := by
    rw [hD, hs, mul_comm e.1.1 e.1.2, Nat.gcd_mul_left,
      hc.symm.gcd_eq_one, mul_one]
  have hquot : D / D.gcd s = e.1.1 := by
    rw [hg, hD, Nat.mul_div_cancel _ hΔ']
  have hrquot : r / (D / D.gcd s) = e.2.1 := by
    rw [hquot, hr, Nat.mul_div_right _ hΔ]
  have hsquot : s / D.gcd s = e.2.2 := by
    rw [hg, hs, Nat.mul_div_right _ hΔ']
  exact Prod.ext (Prod.ext hquot.symm hg.symm) (Prod.ext hrquot.symm hsquot.symm)

def factorExtractionSource {ι : Type*} (R S : ℕ) (U : Finset ι)
    (P : ℕ → ℕ → ι → Prop) : Finset ((ℕ × ℕ) × ι) :=
  (((Ioc 0 R) ×ˢ (Ioc 0 S)) ×ˢ U).filter (fun z => P z.1.1 z.1.2 z.2)

def factorExtractionReconstruct {ι : Type*} (z : FactorExtractionTuple × ι) :
    (ℕ × ℕ) × ι :=
  ((z.1.1.1 * z.1.2.1, z.1.1.2 * z.1.2.2), z.2)

def factorExtractionTarget {ι : Type*} (R S : ℕ) (U : Finset ι)
    (D : ℕ → ℕ → ι → ℕ) (P : ℕ → ℕ → ι → Prop) :
    Finset (FactorExtractionTuple × ι) :=
  ((((Ioc 0 R) ×ˢ (Ioc 0 S)) ×ˢ ((Ioc 0 R) ×ˢ (Ioc 0 S))) ×ˢ U).filter
    (fun z =>
      let r := z.1.1.1 * z.1.2.1
      let s := z.1.1.2 * z.1.2.2
      r ≤ R ∧ s ≤ S ∧ P r s z.2 ∧
        D r s z.2 = z.1.1.1 * z.1.1.2 ∧ z.1.2.2.Coprime z.1.1.1)

private theorem wu1482_source_mem {ι : Type*} {R S : ℕ} {U : Finset ι}
    {P : ℕ → ℕ → ι → Prop} {z : (ℕ × ℕ) × ι} :
    z ∈ factorExtractionSource R S U P ↔
      (0 < z.1.1 ∧ z.1.1 ≤ R) ∧ (0 < z.1.2 ∧ z.1.2 ≤ S) ∧
        z.2 ∈ U ∧ P z.1.1 z.1.2 z.2 := by
  simp only [factorExtractionSource, mem_filter, mem_product, mem_Ioc]
  tauto

private theorem wu1482_target_mem {ι : Type*} {R S : ℕ} {U : Finset ι}
    {D : ℕ → ℕ → ι → ℕ} {P : ℕ → ℕ → ι → Prop}
    {z : FactorExtractionTuple × ι} :
    z ∈ factorExtractionTarget R S U D P ↔
      (0 < z.1.1.1 ∧ z.1.1.1 ≤ R) ∧ (0 < z.1.1.2 ∧ z.1.1.2 ≤ S) ∧
      (0 < z.1.2.1 ∧ z.1.2.1 ≤ R) ∧ (0 < z.1.2.2 ∧ z.1.2.2 ≤ S) ∧
      z.2 ∈ U ∧ z.1.1.1 * z.1.2.1 ≤ R ∧ z.1.1.2 * z.1.2.2 ≤ S ∧
      P (z.1.1.1 * z.1.2.1) (z.1.1.2 * z.1.2.2) z.2 ∧
      D (z.1.1.1 * z.1.2.1) (z.1.1.2 * z.1.2.2) z.2 =
        z.1.1.1 * z.1.1.2 ∧ z.1.2.2.Coprime z.1.1.1 := by
  simp only [factorExtractionTarget, mem_filter, mem_product, mem_Ioc]
  tauto

theorem sum_factorExtraction {ι A : Type*} [AddCommMonoid A]
    (R S : ℕ) (U : Finset ι) (D : ℕ → ℕ → ι → ℕ)
    (P : ℕ → ℕ → ι → Prop)
    (hD : ∀ z ∈ factorExtractionSource R S U P,
      0 < D z.1.1 z.1.2 z.2 ∧ D z.1.1 z.1.2 z.2 ∣ z.1.1 * z.1.2)
    (F : (ℕ × ℕ) × ι → A) :
    (∑ z ∈ factorExtractionSource R S U P, F z) =
      ∑ z ∈ factorExtractionTarget R S U D P, F (factorExtractionReconstruct z) := by
  have hv (z : FactorExtractionTuple × ι)
      (hz : z ∈ factorExtractionTarget R S U D P) :
      FactorExtractionValid
        (D (factorExtractionReconstruct z).1.1 (factorExtractionReconstruct z).1.2 z.2)
        (factorExtractionReconstruct z).1.1 (factorExtractionReconstruct z).1.2 z.1 := by
    obtain ⟨hΔ, hΔ', hr, hs, _, _, _, _, he, hc⟩ := wu1482_target_mem.mp hz
    exact ⟨hΔ.1, hΔ'.1, hr.1, hs.1, he, rfl, rfl, hc⟩
  symm
  refine sum_bij (fun z _ => factorExtractionReconstruct z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hΔ, hΔ', hr, hs, hu, hR, hS, hP, _, _⟩ := wu1482_target_mem.mp hz
    exact wu1482_source_mem.mpr
      ⟨⟨Nat.mul_pos hΔ.1 hr.1, hR⟩, ⟨Nat.mul_pos hΔ'.1 hs.1, hS⟩, hu, hP⟩
  · intro z hz y hy he
    have hzv := factorExtraction_unique (hv z hz)
    have hyv := factorExtraction_unique (hv y hy)
    have hu : z.2 = y.2 := congrArg (fun v : (ℕ × ℕ) × ι => v.2) he
    apply Prod.ext _ hu
    rw [hzv, hyv, he, hu]
  · intro z hz
    obtain ⟨hr, hs, hu, hP⟩ := wu1482_source_mem.mp hz
    obtain ⟨hpos, hdvd⟩ := hD z hz
    let e := factorExtraction (D z.1.1 z.1.2 z.2) z.1.1 z.1.2
    have hev : FactorExtractionValid (D z.1.1 z.1.2 z.2) z.1.1 z.1.2 e :=
      factorExtraction_valid hpos hr.1 hs.1 hdvd
    obtain ⟨hΔ, hΔ', hr', hs', heD, her, hes, hec⟩ := hev
    have hΔR : e.1.1 ≤ R := (Nat.le_of_dvd hr.1 ⟨e.2.1, her⟩).trans hr.2
    have hΔ'S : e.1.2 ≤ S := (Nat.le_of_dvd hs.1 ⟨e.2.2, hes⟩).trans hs.2
    have hr'R : e.2.1 ≤ R := (Nat.le_of_dvd hr.1
      ⟨e.1.1, her.trans (mul_comm _ _)⟩).trans hr.2
    have hs'S : e.2.2 ≤ S := (Nat.le_of_dvd hs.1
      ⟨e.1.2, hes.trans (mul_comm _ _)⟩).trans hs.2
    refine ⟨(e, z.2), wu1482_target_mem.mpr ?_, ?_⟩
    · exact ⟨⟨hΔ, hΔR⟩, ⟨hΔ', hΔ'S⟩, ⟨hr', hr'R⟩, ⟨hs', hs'S⟩, hu,
        her ▸ hr.2, hes ▸ hs.2, her ▸ hes ▸ hP, her ▸ hes ▸ heD, hec⟩
    · exact Prod.ext (Prod.ext her.symm hes.symm) rfl
  · intro _ _
    rfl

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDelayedConvolution

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem factorConvolution_eq_sum_box {R S : ℝ} {γ ζ : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ) (q : ℕ) :
    factorConvolution γ ζ q =
      ∑ r ∈ Ioc 0 ⌊R⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
        if r * s = q then γ r * ζ s else 0 := by
  let B := ((Ioc 0 ⌊R⌋₊) ×ˢ (Ioc 0 ⌊S⌋₊)).filter
    (fun p : ℕ × ℕ => p.1 * p.2 = q)
  have hB : B ⊆ q.divisorsAntidiagonal := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    obtain ⟨hr, hs⟩ := mem_product.mp hp
    exact Nat.mem_divisorsAntidiagonal.mpr
      ⟨he, he ▸ (Nat.mul_pos (mem_Ioc.mp hr).1 (mem_Ioc.mp hs).1).ne'⟩
  have he :
      (∑ p ∈ B, γ p.1 * ζ p.2) =
        ∑ p ∈ q.divisorsAntidiagonal, γ p.1 * ζ p.2 := by
    apply sum_subset hB
    intro p hp hnot
    by_cases hg : γ p.1 = 0
    · simp [hg]
    by_cases hz : ζ p.2 = 0
    · simp [hz]
    obtain ⟨hr0, hrR⟩ := hγ _ hg
    obtain ⟨hs0, hsS⟩ := hζ _ hz
    exact (hnot (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hr0, Nat.le_floor hrR⟩,
        mem_Ioc.mpr ⟨hs0, Nat.le_floor hsS⟩⟩,
        (Nat.mem_divisorsAntidiagonal.mp hp).1⟩)).elim
  rw [factorConvolution, ← he]
  simp only [B, sum_filter, sum_product]

theorem sum_factorConvolution_eq_box_fibers {ι : Type*}
    {R S : ℝ} {γ ζ : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (T : Finset ι) (q : ι → ℕ) (F : ι → ℝ) :
    (∑ t ∈ T, factorConvolution γ ζ (q t) * F t) =
      ∑ r ∈ Ioc 0 ⌊R⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
        ∑ t ∈ T.filter (fun t => q t = r * s), γ r * ζ s * F t := by
  simp only [factorConvolution_eq_sum_box hγ hζ, sum_mul, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  by_cases h : q t = r * s
  · simp [h]
  · simp [h, Ne.symm h]

theorem sum_factorConvolution_lowOmega_eq_box_fibers {ι : Type*}
    {R S : ℝ} {γ ζ : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (ξ : ℝ) (T : Finset ι) (q : ι → ℕ) (F : ι → ℝ) :
    (∑ t ∈ T, factorConvolution γ (betaLowOmega ζ ξ) (q t) * F t) =
      ∑ r ∈ Ioc 0 ⌊R⌋₊,
        ∑ s ∈ (Ioc 0 ⌊S⌋₊).filter (fun s => (s.primeFactors.card : ℝ) ≤ ξ),
          ∑ t ∈ T.filter (fun t => q t = r * s), γ r * ζ s * F t := by
  rw [sum_factorConvolution_eq_box_fibers hγ (factorLowOmega_supported hζ ξ)]
  apply sum_congr rfl
  intro r _
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases h : (s.primeFactors.card : ℝ) ≤ ξ
  · simp [betaLowOmega, h]
  · simp [betaLowOmega, h]

def wDelayedTuples (N Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop)
    (r s : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (reducedModuli Q a ×ˢ (N ×ˢ N)).filter (fun u =>
    r * s ∈ reducedModuli Q a ∧
      WCompatible u.1 (r * s) u.2.1 u.2.2 ∧ P ((u.1, r * s), u.2))

theorem mem_wDelayedTuples_iff {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {r s : ℕ} {u : ℕ × (ℕ × ℕ)} :
    u ∈ wDelayedTuples N Q a P r s ↔
      ((u.1, r * s), u.2) ∈ wMaskedTuples N Q a P := by
  simp only [wDelayedTuples, wMaskedTuples, wOriginalTuples,
    mem_filter, mem_product]
  tauto

theorem sum_wMaskedTuples_productFiber {A : Type*} [AddCommMonoid A]
    (N Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop)
    (r s : ℕ) (F : WOriginalTuple → A) :
    (∑ t ∈ (wMaskedTuples N Q a P).filter (fun t => t.1.2 = r * s), F t) =
      ∑ u ∈ wDelayedTuples N Q a P r s, F ((u.1, r * s), u.2) := by
  have hrec (t : WOriginalTuple)
      (ht : t ∈ (wMaskedTuples N Q a P).filter (fun t => t.1.2 = r * s)) :
      ((t.1.1, r * s), t.2) = t :=
    Prod.ext (Prod.ext rfl (mem_filter.mp ht).2.symm) rfl
  refine sum_bij (fun t _ => (t.1.1, t.2)) ?_ ?_ ?_ ?_
  · intro t ht
    apply mem_wDelayedTuples_iff.mpr
    rw [hrec t ht]
    exact (mem_filter.mp ht).1
  · intro t ht v hv he
    have he' := congrArg (fun u : ℕ × (ℕ × ℕ) => ((u.1, r * s), u.2)) he
    simpa only [hrec t ht, hrec v hv] using he'
  · intro u hu
    exact ⟨((u.1, r * s), u.2),
      mem_filter.mpr ⟨mem_wDelayedTuples_iff.mp hu, rfl⟩, rfl⟩
  · intro t ht
    rw [hrec t ht]

def wSecondModulusKernel (M : ℝ) (H : ℕ → ℕ → ℕ)
    (β c₁ : ℕ → ℝ) (a : ℤ) (t : WOriginalTuple) : ℝ :=
  (c₁ t.1.1 * β t.2.1 * β t.2.2) *
    (∑ h ∈ Icc (-(H t.1.1 t.1.2 : ℤ)) (H t.1.1 t.1.2),
      wPoissonFrequency M a t.1.1 t.1.2 t.2.1 t.2.2 h).re

def wMaskedFactoredTruncated (M : ℝ) (H : ℕ → ℕ → ℕ)
    (N Q : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) : ℝ :=
  ∑ r ∈ Ioc 0 ⌊R⌋₊,
    ∑ s ∈ (Ioc 0 ⌊S⌋₊).filter (fun s => (s.primeFactors.card : ℝ) ≤ ξ),
      ∑ u ∈ wDelayedTuples N Q a P r s,
        γ r * ζ s * wSecondModulusKernel M H β c₁ a ((u.1, r * s), u.2)

theorem sum_secondModulusConvolution_eq_factored
    {R S : ℝ} {γ ζ : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (ξ : ℝ) :
    (∑ t ∈ wMaskedTuples N Q a P,
      factorConvolution γ (betaLowOmega ζ ξ) t.1.2 *
        wSecondModulusKernel M H β c₁ a t) =
      wMaskedFactoredTruncated M H N Q β c₁ γ ζ a P R S ξ := by
  rw [sum_factorConvolution_lowOmega_eq_box_fibers hγ hζ]
  unfold wMaskedFactoredTruncated
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  exact sum_wMaskedTuples_productFiber N Q a P r s
    (fun t => γ r * ζ s * wSecondModulusKernel M H β c₁ a t)

theorem wMaskedTruncated_factorConvolution
    {R S : ℝ} {γ ζ : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (ξ : ℝ) :
    wMaskedTruncated M H N Q β (factorConvolution γ (betaLowOmega ζ ξ)) a P =
      wMaskedFactoredTruncated M H N Q β
        (factorConvolution γ (betaLowOmega ζ ξ)) γ ζ a P R S ξ := by
  unfold wMaskedTruncated
  calc
    _ = ∑ t ∈ wMaskedTuples N Q a P,
        factorConvolution γ (betaLowOmega ζ ξ) t.1.2 *
          wSecondModulusKernel M H β
            (factorConvolution γ (betaLowOmega ζ ξ)) a t := by
      apply sum_congr rfl
      intro t _
      simp only [wOriginalTerm, wSecondModulusKernel]
      ring
    _ = _ := sum_secondModulusConvolution_eq_factored hγ hζ M H N Q β
      (factorConvolution γ (betaLowOmega ζ ξ)) a P ξ

theorem wMaskedTruncated_eq_factored_of_eq
    {R S ξ : ℝ} {γ ζ c : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (hc : c = factorConvolution γ (betaLowOmega ζ ξ))
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q β c a P =
      wMaskedFactoredTruncated M H N Q β c γ ζ a P R S ξ := by
  subst c
  exact wMaskedTruncated_factorConvolution hγ hζ M H N Q β a P ξ

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWModulusSupportOriginal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wOriginalSparseRow (Q S : Finset ℕ) (c : ℕ → ℝ) (a : ℤ) (n m : ℕ) : ℝ :=
  ∑ q ∈ Q, if q ∈ S ∧ n.Coprime q ∧ Int.ModEq q ((m : ℤ) * n) a
    then |c q| else 0

theorem wOriginalSparseRow_nonneg (Q S : Finset ℕ) (c : ℕ → ℝ)
    (a : ℤ) (n m : ℕ) : 0 ≤ wOriginalSparseRow Q S c a n m := by
  apply sum_nonneg
  intro q _
  split_ifs <;> positivity

theorem sum_cutoff_wOriginalSparseRow_le {M L Z A : ℝ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hZ : 0 < Z) (hA : 0 ≤ A)
    (Q S : Finset ℕ) (hS : S ⊆ largeSquareDivisorSet ⌊L⌋₊ Z)
    (c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ A) (a : ℤ) (n : ℕ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      scaledDyadicCutoff M m * wOriginalSparseRow Q S c a n m) ≤
      A * (8 * M * (1 + Real.log L) + 2 * L) / Z := by
  let R := Q.filter (fun q => q ∈ S ∧ n.Coprime q)
  have hR : R ⊆ largeSquareDivisorSet ⌊L⌋₊ Z := by
    intro q hq
    exact hS (mem_filter.mp hq).2.1
  have hh : (∑ q ∈ R, (1 : ℝ) / q) ≤ (2 / Z) * (1 + Real.log L) :=
    (sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => by positivity)).trans
      (sum_one_div_largeSquareDivisorSet_le hL hZ)
  have hcard : (R.card : ℝ) ≤ 2 * L / Z :=
    (Nat.cast_le.mpr (card_le_card hR)).trans
      (card_largeSquareDivisorSet_le_real (by linarith) hZ)
  calc
    _ = ∑ q ∈ R, |c q| * ∑ m ∈ dyadicCutoffNatSupport M,
        if Int.ModEq q ((m : ℤ) * n) a then scaledDyadicCutoff M m else 0 := by
      simp only [wOriginalSparseRow, mul_sum, R, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      split_ifs with hq
      · apply sum_congr rfl
        intro m _
        simp only [hq.1, Nat.Coprime, hq.2, true_and]
        split_ifs <;> ring
      · apply sum_eq_zero
        intro m _
        simp only [not_and] at hq
        split_ifs with hm
        · exact False.elim (hq hm.1 hm.2.1)
        · simp
    _ ≤ ∑ q ∈ R, A * (4 * M / q + 1) := by
      apply sum_le_sum
      intro q hq
      have hq0 : 0 < q := (mem_Ioc.mp (mem_filter.mp (hR hq)).1).1
      exact mul_le_mul (hc q (mem_filter.mp hq).1)
        (sum_cutoff_product_modEq_le hM hq0 (mem_filter.mp hq).2.2 a)
        (sum_nonneg (fun m _ => by
          split_ifs <;> first | rfl | exact scaledDyadicCutoff_nonneg M m)) hA
    _ = A * (4 * M * (∑ q ∈ R, (1 : ℝ) / q) + R.card) := by
      simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      congr 1
      · apply sum_congr rfl
        intro q _
        ring
      · ring
    _ ≤ A * (4 * M * ((2 / Z) * (1 + Real.log L)) + 2 * L / Z) := by
      gcongr
    _ = _ := by ring

theorem wMaskedOriginal_abs_le_sparse_modulus_sums
    (M : ℝ) (N Q S : Finset ℕ) (β c : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → t.1.1 ∈ S ∨ t.1.2 ∈ S) :
    |wMaskedOriginal M N Q β c a P| ≤
      ∑ p ∈ N ×ˢ N, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (wOriginalSparseRow Q S c a p.1 m *
            (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) +
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
            wOriginalSparseRow Q S c a p.2 m) := by
  let F : WOriginalTuple → ℝ := fun t =>
    |wTupleCoefficient β c t| * ∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq t.1.1 ((m : ℤ) * t.2.1) a ∧
          Int.ModEq t.1.2 ((m : ℤ) * t.2.2) a then
        scaledDyadicCutoff M m *
          ((if t.1.1 ∈ S ∧ t.2.1.Coprime t.1.1 then 1 else 0) +
            (if t.1.2 ∈ S ∧ t.2.2.Coprime t.1.2 then 1 else 0)) else 0
  have hF (t : WOriginalTuple) : 0 ≤ F t := by
    apply mul_nonneg (abs_nonneg _)
    apply sum_nonneg
    intro m _
    have hm := scaledDyadicCutoff_nonneg M m
    split_ifs <;> positivity
  have hw (q r n₁ n₂ : ℕ) : 0 ≤
      productProgressionWeight (dyadicCutoffNatSupport M)
        (fun m => scaledDyadicCutoff M m) a q r n₁ n₂ := by
    apply sum_nonneg
    intro m _
    split_ifs <;> first | rfl | exact scaledDyadicCutoff_nonneg M m
  calc
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, |wTupleCoefficient β c t| *
        productProgressionWeight (dyadicCutoffNatSupport M)
          (fun m => scaledDyadicCutoff M m) a t.1.1 t.1.2 t.2.1 t.2.2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro t _
      rw [abs_mul, abs_of_nonneg (hw _ _ _ _)]
    _ ≤ ∑ t ∈ wMaskedTuples N Q a P, F t := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ho, hp⟩ := mem_filter.mp ht
      have hcompat := (mem_filter.mp ho).2
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply sum_le_sum
      intro m _
      dsimp only
      by_cases hm : Int.ModEq t.1.1 ((m : ℤ) * t.2.1) a ∧
          Int.ModEq t.1.2 ((m : ℤ) * t.2.2) a
      · simp only [ite_eq_left hm]
        rcases hP t ho hp with hs | hs
        · rw [ite_eq_left ⟨hs, hcompat.1⟩]
          split_ifs <;> nlinarith [scaledDyadicCutoff_nonneg M m]
        · rw [ite_eq_left (show t.1.2 ∈ S ∧ t.2.2.Coprime t.1.2 from ⟨hs, hcompat.2.1⟩)]
          split_ifs <;> nlinarith [scaledDyadicCutoff_nonneg M m]
      · simp only [ite_eq_right hm, le_refl]
    _ ≤ ∑ t ∈ (Q ×ˢ Q) ×ˢ (N ×ˢ N), F t := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨ho, _⟩ := mem_filter.mp ht
        obtain ⟨hqr, hn⟩ := mem_product.mp (mem_filter.mp ho).1
        obtain ⟨hq, hr⟩ := mem_product.mp hqr
        exact mem_product.mpr ⟨mem_product.mpr
          ⟨(mem_filter.mp hq).1, (mem_filter.mp hr).1⟩, hn⟩
      · intro t _ _
        exact hF t
    _ = _ := by
      rw [sum_product, sum_comm]
      apply sum_congr rfl
      intro p _
      simp only [sum_product, F, mul_sum]
      rw [sum_comm]
      conv_lhs => arg 2; ext r; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      simp only [wOriginalSparseRow, mul_add, mul_sum, sum_mul,
        ← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro q _
      dsimp [wTupleCoefficient]
      simp only [abs_mul, ← and_assoc]
      by_cases hq : q ∈ S ∧ p.1.Coprime q <;>
        by_cases hr : r ∈ S ∧ p.2.Coprime r <;>
        by_cases hqm : Int.ModEq q ((m : ℤ) * p.1) a <;>
        by_cases hrm : Int.ModEq r ((m : ℤ) * p.2) a <;>
        simp_all only [Nat.Coprime, and_true, and_false, ite_true, ite_false,
          mul_one, mul_zero, zero_mul, add_zero, zero_add] <;> ring

theorem wMaskedOriginal_abs_le_sparse_row_cap {M L Z A B : ℝ}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hZ : 0 < Z) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (N Q S : Finset ℕ) (hS : S ⊆ largeSquareDivisorSet ⌊L⌋₊ Z)
    (β c : ℕ → ℝ) (hc : ∀ q ∈ Q, |c q| ≤ A) (a : ℤ)
    (hrow : ∀ n ∈ N, β n ≠ 0 → ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 →
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ B)
    (P : WOriginalTuple → Prop)
    (hP : ∀ t ∈ wOriginalTuples N Q a, P t → t.1.1 ∈ S ∨ t.1.2 ∈ S) :
    |wMaskedOriginal M N Q β c a P| ≤
      2 * A * B * (8 * M * (1 + Real.log L) + 2 * L) *
        (∑ n ∈ N, |β n|) ^ 2 / Z := by
  let E := A * (8 * M * (1 + Real.log L) + 2 * L) / Z
  have hE (n : ℕ) :
      (∑ m ∈ dyadicCutoffNatSupport M,
        scaledDyadicCutoff M m * wOriginalSparseRow Q S c a n m) ≤ E :=
    sum_cutoff_wOriginalSparseRow_le hM hL hZ hA Q S hS c hc a n
  calc
    _ ≤ ∑ p ∈ N ×ˢ N, ∑ m ∈ dyadicCutoffNatSupport M,
        |β p.1 * β p.2| * scaledDyadicCutoff M m *
          (wOriginalSparseRow Q S c a p.1 m *
            (∑ r ∈ Q, if Int.ModEq r ((m : ℤ) * p.2) a then |c r| else 0) +
          (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * p.1) a then |c q| else 0) *
            wOriginalSparseRow Q S c a p.2 m) :=
      wMaskedOriginal_abs_le_sparse_modulus_sums M N Q S β c a P hP
    _ ≤ ∑ p ∈ N ×ˢ N, |β p.1 * β p.2| * B * (E + E) := by
      apply sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ m ∈ dyadicCutoffNatSupport M,
            |β p.1 * β p.2| * B *
              (scaledDyadicCutoff M m * wOriginalSparseRow Q S c a p.1 m +
                scaledDyadicCutoff M m * wOriginalSparseRow Q S c a p.2 m) := by
          apply sum_le_sum
          intro m _
          by_cases hb₁ : β p.1 = 0
          · simp [hb₁]
          by_cases hb₂ : β p.2 = 0
          · simp [hb₂]
          by_cases hm : scaledDyadicCutoff M m = 0
          · simp [hm]
          have hh := add_le_add
            (mul_le_mul_of_nonneg_left
              (hrow p.2 (mem_product.mp hp).2 hb₂ m hm)
              (wOriginalSparseRow_nonneg Q S c a p.1 m))
            (mul_le_mul_of_nonneg_right
              (hrow p.1 (mem_product.mp hp).1 hb₁ m hm)
              (wOriginalSparseRow_nonneg Q S c a p.2 m))
          calc
            _ ≤ |β p.1 * β p.2| * scaledDyadicCutoff M m *
                (wOriginalSparseRow Q S c a p.1 m * B +
                  B * wOriginalSparseRow Q S c a p.2 m) :=
              mul_le_mul_of_nonneg_left hh
                (mul_nonneg (abs_nonneg _) (scaledDyadicCutoff_nonneg M m))
            _ = _ := by ring
        _ = |β p.1 * β p.2| * B *
            ((∑ m ∈ dyadicCutoffNatSupport M,
              scaledDyadicCutoff M m * wOriginalSparseRow Q S c a p.1 m) +
              ∑ m ∈ dyadicCutoffNatSupport M,
                scaledDyadicCutoff M m * wOriginalSparseRow Q S c a p.2 m) := by
          rw [← mul_sum, sum_add_distrib]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hE p.1) (hE p.2))
          (mul_nonneg (abs_nonneg _) hB)
    _ = _ := by
      simp only [E, sum_product, abs_mul, ← mul_sum, ← sum_mul, pow_two]
      ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthAssembly

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

theorem truncatedSixth_quotient_lower_weights (N : ℕ) (z w u v V : ℝ)
    (hzw : z ≤ w) (hwu : w ≤ u) :
    lowerWeightRHS N w u + lowerWeightRHS N z v =
      fourModulusQuotientEleven N z w u v V + s3Delta2Quotient N z w u v +
        (∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          fourModulusQuotientTerm N t) +
        (∑ t ∈ s3Upsilon11Range N z w V, fourModulusQuotientTerm N t) +
        (∑ t ∈ orderedTriples (primeWindow N w u), s3PositiveTripleTerm N t) +
        s3VariableSlack N w u - s3PairRepeatedBudget N w u - 2 * lowerS2 N z v := by
  have hW := finiteElevenMixed_exact_lower_weights N z w u v V hzw hwu
  have hE := fourModulus_eleven_difference N z w u v V
  have hG := fourModulusGain_eq_source_sub_quotient N z w V
  omega

theorem truncatedSixth_delta_exact (N : ℕ) (z w u v V : ℝ)
    (hwv : w ≤ v) (huv : u ≤ v) (hu : 0 ≤ u) (hV : V ≤ z * u)
    (hthird : s3ThirdRange N w u ⊆ orderedTriples (primeWindow N z v)) :
    s3Delta2Quotient N z w u v +
        (∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          fourModulusQuotientTerm N t) +
        (∑ t ∈ s3Upsilon11Range N z w V, fourModulusQuotientTerm N t) =
      s3RetainedTripleMass N z w u v -
        s3RepeatedFirstPrimeMass N (orderedTriples (primeWindow N z w)) -
        s3RepeatedFirstPrimeMass N (s3SecondRange N z w u) -
        truncatedSixthExcessMass N z w u V := by
  have hA := s3_fourprime_sum_split N (orderedTriples (primeWindow N z w)) (by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨ha, haN, _, _, _, _, _, _, hab, _⟩ := mem_s3_ordered_triples.mp ht
    exact ⟨ha, haN, hab⟩)
  have hB := s3_fourprime_sum_split N (s3SecondRange N z w u) (by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨ha, haN, _, _, _, _, _, _, hab, _⟩ :=
      mem_s3_ordered_triples.mp (mem_filter.mp ht).1
    exact ⟨ha, haN, hab⟩)
  have hD := s3_delta2_exact_retained N z w u v hwv huv hthird
  have hsplit := truncatedSixth_rectangle_split (N := N) (w := w) hu hV
  simp only [fourModulusQuotientTerm, fourModulusProduct] at hsplit ⊢
  simp only [s3RepeatedFirstPrimeMass]
  omega

theorem truncatedSixth_le_lower_weights (N : ℕ) (z w u v V : ℝ)
    (hzw : z ≤ w) (hwu : w ≤ u) (hwv : w ≤ v) (huv : u ≤ v)
    (hu : 0 ≤ u) (hV : V ≤ z * u) (hv : 0 ≤ v) (hNv : (N : ℝ) ≤ v ^ 3)
    (hthird : s3ThirdRange N w u ⊆ orderedTriples (primeWindow N z v)) :
    truncatedSixthExpression N z w u v V ≤
      lowerWeightRHS N w u + lowerWeightRHS N z v +
        s3RepeatedFirstPrimeMass N (orderedTriples (primeWindow N z w)) +
        s3RepeatedFirstPrimeMass N (s3SecondRange N z w u) +
        s3PairRepeatedBudget N w u := by
  have hW := truncatedSixth_quotient_lower_weights N z w u v V hzw hwu
  have hD := truncatedSixth_delta_exact N z w u v V hwv huv hu hV hthird
  have hX := truncatedSixth_excess_le_omitted N z w u V
  have hR := s3RetainedTripleMass_nonneg N z w u v
  have hS := s3VariableSlack_nonneg N w u
  have hT : 0 ≤ ∑ t ∈ orderedTriples (primeWindow N w u), s3PositiveTripleTerm N t :=
    sum_nonneg (fun _ _ => sieveCount_nonneg _ _ _ _)
  rw [lowerS2_eq_zero_of_cubic_cutoff hv hNv] at hW
  unfold truncatedSixthExpression
  rw [truncatedSixth_full_sub_kept]
  omega

theorem truncatedSixth_le_count_explicit {N : ℕ} {z w u v V : ℝ}
    (hN : 0 < N) (hz : 2 ≤ z)
    (hzw : z ≤ w) (hwu : w ≤ u) (hwv : w ≤ v) (huv : u ≤ v)
    (hu : 0 ≤ u) (hV : V ≤ z * u) (hv : 0 ≤ v) (hNv : (N : ℝ) ≤ v ^ 3)
    (hthird : s3ThirdRange N w u ⊆ orderedTriples (primeWindow N z v)) :
    (truncatedSixthExpression N z w u v V : ℝ) ≤
      4 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) +
        (4 * (N : ℝ) / w + 2 * (Real.sqrt N + 1)) +
        (4 * (N : ℝ) / z + 2 * (Real.sqrt N + 1)) +
        (s3RepeatedFirstPrimeMass N (orderedTriples (primeWindow N z w)) : ℝ) +
        (s3RepeatedFirstPrimeMass N (s3SecondRange N z w u) : ℝ) +
        (s3PairRepeatedBudget N w u : ℝ) := by
  have h := (Int.cast_le (R := ℝ)).mpr
    (truncatedSixth_le_lower_weights N z w u v V hzw hwu hwv huv hu hV hv hNv hthird)
  push_cast at h
  have hW := lowerWeightRHS_le_count_add_explicit_error hN (hz.trans hzw) u
  have hZ := lowerWeightRHS_le_count_add_explicit_error hN hz v
  linarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixth

namespace Wu2008DoubleSieve

open Real

theorem truncatedSixth_le_count_power {N : ℕ} {κ₁ κ₂ : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hκ₁ : 1 / 18 ≤ κ₁) (hκ : κ₁ ≤ κ₂)
    (hupper : 3 * κ₁ + κ₂ ≤ 1 / 2) (hparam : 3 * κ₁ - κ₂ ≤ 1 / 6)
    (hz : 2 ≤ (N : ℝ) ^ κ₁) :
    let z := (N : ℝ) ^ κ₁
    let w := (N : ℝ) ^ κ₂
    let u := (N : ℝ) ^ (1 / 2 - 3 * κ₁)
    let v := (N : ℝ) ^ (1 / 3 : ℝ)
    let V := (N : ℝ) ^ (1 / 2 - 2 * κ₁)
    (truncatedSixthExpression N z w u v V : ℝ) ≤
      4 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) +
        (16 + 2 * (1 / κ₁) ^ 3 + 2 * (1 / κ₂) ^ 2) * (N : ℝ) ^ (1 - κ₁) := by
  dsimp only
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hzw := rpow_le_rpow_of_exponent_le hN1 hκ
  have hwu := rpow_le_rpow_of_exponent_le hN1
    (show κ₂ ≤ 1 / 2 - 3 * κ₁ by linarith)
  have hwv := rpow_le_rpow_of_exponent_le hN1
    (show κ₂ ≤ 1 / 3 by linarith)
  have huv := rpow_le_rpow_of_exponent_le hN1
    (show 1 / 2 - 3 * κ₁ ≤ 1 / 3 by linarith)
  have hu : 0 ≤ (N : ℝ) ^ (1 / 2 - 3 * κ₁) := rpow_nonneg hN0.le _
  have hV : (N : ℝ) ^ (1 / 2 - 2 * κ₁) =
      (N : ℝ) ^ κ₁ * (N : ℝ) ^ (1 / 2 - 3 * κ₁) := by
    rw [← rpow_add hN0]
    congr 1
    ring
  have hv : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := rpow_nonneg hN0.le _
  have hNv : (N : ℝ) ≤ ((N : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [← rpow_natCast, ← rpow_mul hN0.le]
    norm_num
  have hE := truncatedSixth_le_count_explicit (by omega : 0 < N) hz
    hzw hwu hwv huv hu hV.le hv hNv
    (s3ThirdRange_subset_source_triples (by omega) hκ hparam)
  have hR := s3_repeated_first_two_ranges_le hN he (by linarith : 0 < κ₁) hz hwu
  have hP := pair_endpoint_sum_le hN he (by linarith : 0 < κ₂) (hz.trans hzw) hwu
  have hdiv : (N : ℝ) / (N : ℝ) ^ κ₂ = (N : ℝ) ^ (1 - κ₂) := by
    rw [rpow_sub hN0, rpow_one]
  rw [hdiv] at hP
  have hP' : (s3PairRepeatedBudget N ((N : ℝ) ^ κ₂)
      ((N : ℝ) ^ (1 / 2 - 3 * κ₁)) : ℝ) ≤
        2 * (1 / κ₂) ^ 2 * (N : ℝ) ^ (1 - κ₂) := by
    simpa only [s3PairRepeatedBudget, Int.cast_sum, Int.cast_natCast] using hP
  have hpw := rpow_le_rpow_of_exponent_le hN1 (show 1 - κ₂ ≤ 1 - κ₁ by linarith)
  have hP'' := hP'.trans (mul_le_mul_of_nonneg_left hpw
    (show 0 ≤ 2 * (1 / κ₂) ^ 2 by positivity))
  have hEw := lowerWeight_error_le_rpow (by omega : 0 < N)
    (show κ₂ ≤ 1 / 2 by linarith)
  have hEz := lowerWeight_error_le_rpow (by omega : 0 < N)
    (show κ₁ ≤ 1 / 2 by linarith)
  nlinarith

noncomputable def truncatedSixthFixedExpression (N : ℕ) : ℤ :=
  let κ₁ : ℝ := 100 / 1327
  let κ₂ : ℝ := 25 / 206
  truncatedSixthExpression N ((N : ℝ) ^ κ₁) ((N : ℝ) ^ κ₂)
    ((N : ℝ) ^ (1 / 2 - 3 * κ₁)) ((N : ℝ) ^ (1 / 3 : ℝ))
    ((N : ℝ) ^ (1 / 2 - 2 * κ₁))

noncomputable def truncatedSixthErrorConstant : ℝ :=
  16 + 2 * (1327 / 100 : ℝ) ^ 3 + 2 * (206 / 25 : ℝ) ^ 2

theorem truncatedSixthErrorConstant_pos : 0 < truncatedSixthErrorConstant := by
  norm_num [truncatedSixthErrorConstant]

theorem truncatedSixth_fixed_le_count {N : ℕ}
    (hN : 4 ≤ N) (he : Even N) (hz : 2 ≤ (N : ℝ) ^ (100 / 1327 : ℝ)) :
    (truncatedSixthFixedExpression N : ℝ) ≤
      4 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) +
        truncatedSixthErrorConstant * (N : ℝ) ^ (1 - (100 / 1327 : ℝ)) := by
  have h := truncatedSixth_le_count_power (κ₁ := 100 / 1327) (κ₂ := 25 / 206)
    hN he (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz
  norm_num only [truncatedSixthFixedExpression, truncatedSixthErrorConstant,
    one_div_div, div_one] at h ⊢
  exact h

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthFiniteSwitching

namespace Wu2008DoubleSieve.SeventhEighth

open Finset

noncomputable def atoms (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset NinthLabel :=
  D.sigma fun t => sieveCarrier N (t.1 * t.2) (N * t.1) t.2

noncomputable def physical (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset NinthLabel := by
  classical
  exact D.sigma fun t => (range (N + 1)).filter fun r =>
    Nat.Prime r ∧ t.2 ≤ r ∧ t.1 * t.2 * r < N ∧ Nat.Prime (N - t.1 * t.2 * r)

noncomputable def divisorBad (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset NinthLabel := by
  classical
  exact (atoms N D).filter fun x => x.2 ∣ N

noncomputable def squareBad (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset NinthLabel := by
  classical
  exact (atoms N D).filter fun x => x.1.1 ^ 2 ∣ N - x.2

noncomputable def unitBad (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset NinthLabel := by
  classical
  exact (atoms N D).filter fun x => (N - x.2) / (x.1.1 * x.1.2) = 1

noncomputable def good (N : ℕ) (D : Finset (ℕ × ℕ)) : Finset NinthLabel := by
  classical
  exact (atoms N D).filter fun x => ¬x.2 ∣ N ∧
    ¬x.1.1 ^ 2 ∣ N - x.2 ∧ (N - x.2) / (x.1.1 * x.1.2) ≠ 1

@[simp] theorem mem_atoms {N : ℕ} {D : Finset (ℕ × ℕ)} {x : NinthLabel} :
    x ∈ atoms N D ↔ x.1 ∈ D ∧ x.2 ∈ sieveCarrier N (x.1.1 * x.1.2) (N * x.1.1) x.1.2 := by
  classical
  exact mem_sigma

theorem atom_data {N : ℕ} {D : Finset (ℕ × ℕ)} {x : NinthLabel}
    (hx : x ∈ atoms N D) : x.2 ≤ N ∧ Nat.Prime x.2 ∧
    x.1.1 * x.1.2 ∣ N - x.2 := by
  classical
  obtain ⟨hr, hp, hd, _⟩ := mem_filter.mp (mem_atoms.mp hx).2
  exact ⟨by have := mem_range.mp hr; omega, hp, hd⟩

theorem atoms_card (N : ℕ) (D : Finset (ℕ × ℕ)) :
    ((atoms N D).card : ℤ) = ∑ t ∈ D, sieveCount N (t.1 * t.2) (N * t.1) t.2 := by
  classical
  simp only [atoms, card_sigma, Nat.cast_sum, sieveCount]

def switch (N : ℕ) (x : NinthLabel) : NinthLabel :=
  ⟨x.1, (N - x.2) / (x.1.1 * x.1.2)⟩

theorem good_card_le_physical {N : ℕ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N)
    (hD : ∀ t ∈ D, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ N ≤ t.1 * t.2 ^ 3) :
    (good N D).card ≤ (physical N D).card := by
  classical
  apply card_le_card_of_injOn (switch N)
  · intro x hx
    obtain ⟨hx, hn, hs, hu⟩ := mem_filter.mp hx
    obtain ⟨ht, hp⟩ := mem_atoms.mp hx
    obtain ⟨ha, hb, hg⟩ := hD x.1 ht
    obtain ⟨hpN, hpp, hd⟩ := atom_data hx
    have hmul := Nat.mul_div_cancel' hd
    obtain h1 | ⟨hm, hmb⟩ := cofactor_one_or_prime hN he ha hb hg hp hn hs
    · exact (hu h1).elim
    apply mem_sigma.mpr
    refine ⟨ht, mem_filter.mpr ⟨mem_range.mpr ?_, hm, hmb, ?_, ?_⟩⟩
    · dsimp [switch]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    · dsimp [switch]
      rw [hmul]
      have := hpp.pos
      omega
    · dsimp [switch]
      simpa only [hmul, Nat.sub_sub_self hpN] using hpp
  · intro x hx y hy hxy
    have hxa := (mem_filter.mp hx).1
    have hya := (mem_filter.mp hy).1
    obtain ⟨hxp, _, hxd⟩ := atom_data hxa
    obtain ⟨hyp, _, hyd⟩ := atom_data hya
    have ht : x.1 = y.1 := by
      simpa only [switch] using congrArg (fun z : NinthLabel => z.1) hxy
    have hm : (N - x.2) / (x.1.1 * x.1.2) =
        (N - y.2) / (y.1.1 * y.1.2) := congrArg Sigma.snd hxy
    have hcomp : N - x.2 = N - y.2 := by
      rw [← Nat.mul_div_cancel' hxd, ← Nat.mul_div_cancel' hyd, hm, ht]
    have hp : x.2 = y.2 := by omega
    exact Sigma.ext ht (heq_of_eq hp)

theorem atoms_card_le_parts (N : ℕ) (D : Finset (ℕ × ℕ)) :
    (atoms N D).card ≤ (good N D).card + (divisorBad N D).card +
      (squareBad N D).card + (unitBad N D).card := by
  classical
  have hsub : atoms N D ⊆ ((good N D ∪ divisorBad N D) ∪ squareBad N D) ∪ unitBad N D := by
    intro x hx
    by_cases hd : x.2 ∣ N
    · simp only [mem_union]; exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hx, hd⟩)))
    by_cases hs : x.1.1 ^ 2 ∣ N - x.2
    · simp only [mem_union]; exact Or.inl (Or.inr (mem_filter.mpr ⟨hx, hs⟩))
    by_cases hu : (N - x.2) / (x.1.1 * x.1.2) = 1
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hx, hu⟩))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hx, hd, hs, hu⟩))))))
  have h0 := card_le_card hsub
  have h1 := card_union_le ((good N D ∪ divisorBad N D) ∪ squareBad N D) (unitBad N D)
  have h2 := card_union_le (good N D ∪ divisorBad N D) (squareBad N D)
  have h3 := card_union_le (good N D) (divisorBad N D)
  omega

theorem finite_switching {N : ℕ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N)
    (hD : ∀ t ∈ D, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ N ≤ t.1 * t.2 ^ 3) :
    (∑ t ∈ D, sieveCount N (t.1 * t.2) (N * t.1) t.2 : ℤ) ≤
      (physical N D).card + (divisorBad N D).card + (squareBad N D).card +
        (unitBad N D).card := by
  rw [← atoms_card]
  have hp := atoms_card_le_parts N D
  have hg := good_card_le_physical hN he hD
  have h : (atoms N D).card ≤ (physical N D).card + (divisorBad N D).card +
      (squareBad N D).card + (unitBad N D).card := by omega
  exact_mod_cast h

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthExceptions

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real

def PairDomain (N : ℕ) (k : ℝ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ t ∈ D, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ (N : ℝ) ^ k ≤ t.1 ∧
    t.1 < t.2 ∧ t.1 * t.2 ^ 2 < N

theorem atom_pair_divisors {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hD : PairDomain N k D) {x : NinthLabel} (hx : x ∈ atoms N D)
    (hn : 0 < N - x.2) :
    x.1 ∈ largePrimeDivisors (N - x.2) ((N : ℝ) ^ k) ×ˢ
      largePrimeDivisors (N - x.2) ((N : ℝ) ^ k) := by
  obtain ⟨ha, hb, hka, hab, _⟩ := hD x.1 (mem_atoms.mp hx).1
  have hd := (atom_data hx).2.2
  have hkb : (N : ℝ) ^ k ≤ x.1.2 := hka.trans (by exact_mod_cast hab.le)
  exact mem_product.mpr ⟨mem_largePrimeDivisors.mpr
    ⟨ha, (dvd_mul_right _ _).trans hd, hn.ne', hka⟩,
    mem_largePrimeDivisors.mpr ⟨hb, (dvd_mul_left _ _).trans hd, hn.ne', hkb⟩⟩

theorem card_le_indices {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) (hD : PairDomain N k D)
    {A : Finset NinthLabel} (hA : A ⊆ atoms N D) {S : Finset ℕ}
    (hindex : ∀ x ∈ A, x.2 ∈ S) :
    (A.card : ℝ) ≤ 1 / k ^ 2 * S.card := by
  classical
  have hcard := card_eq_sum_card_fiberwise hindex
  rw [hcard, Nat.cast_sum]
  calc
    _ ≤ ∑ _p ∈ S, (1 / k ^ 2 : ℝ) := by
      apply sum_le_sum
      intro p _
      let F := A.filter fun x => x.2 = p
      by_cases hF : F.Nonempty
      · obtain ⟨x, hx⟩ := hF
        obtain ⟨hxA, hxp⟩ := mem_filter.mp hx
        obtain ⟨hpN, hpp, _⟩ := atom_data (hA hxA)
        rw [hxp] at hpN hpp
        have hn := complement_pos_of_even hN he hpN hpp
        have hinj : F.card ≤ (largePrimeDivisors (N - p) ((N : ℝ) ^ k) ×ˢ
            largePrimeDivisors (N - p) ((N : ℝ) ^ k)).card := by
          apply card_le_card_of_injOn (fun y : NinthLabel => y.1)
          · intro y hy
            obtain ⟨hyA, hyp⟩ := mem_filter.mp hy
            have := atom_pair_divisors hD (hA hyA) (by simpa only [hyp] using hn)
            simpa only [Finset.mem_coe, hyp] using this
          · intro y hy z hz hyz
            have hyp := (mem_filter.mp hy).2
            have hzp := (mem_filter.mp hz).2
            exact Sigma.ext hyz (heq_of_eq (hyp.trans hzp.symm))
        exact (show (F.card : ℝ) ≤ _ by exact_mod_cast hinj).trans
          (ninth_pair_budget (by omega) hn (Nat.sub_le _ _) hk)
      · have hz : F = ∅ := not_nonempty_iff_eq_empty.mp hF
        change (F.card : ℝ) ≤ _
        rw [hz, card_empty, Nat.cast_zero]
        positivity
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem card_le_complements {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) (hD : PairDomain N k D)
    {A : Finset NinthLabel} (hA : A ⊆ atoms N D) {E : Finset ℕ}
    (hcomp : ∀ x ∈ A, N - x.2 ∈ E) :
    (A.card : ℝ) ≤ 1 / k ^ 2 * E.card := by
  classical
  have hi : ∀ x ∈ A, x.2 ∈ E.image (fun n => N - n) := by
    intro x hx
    refine mem_image.mpr ⟨N - x.2, hcomp x hx, ?_⟩
    exact Nat.sub_sub_self (atom_data (hA hx)).1
  exact (card_le_indices hN he hk hD hA hi).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast card_image_le (s := E) (f := fun n => N - n))
      (by positivity))

theorem divisorBad_bound {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) (hD : PairDomain N k D) :
    ((divisorBad N D).card : ℝ) ≤ 1 / k ^ 2 * (sqrt N + 1) := by
  classical
  have hc : ((divisorBad N D).card : ℝ) ≤ 1 / k ^ 2 * N.primeFactors.card := by
    apply card_le_indices hN he hk hD (filter_subset _ _)
    intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    exact Nat.mem_primeFactors.mpr ⟨(atom_data hx).2.1, hd, by omega⟩
  exact hc.trans (mul_le_mul_of_nonneg_left (primeFactors_card_le_sqrt_add_one N) (by positivity))

theorem squareBad_bound {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) (hD : PairDomain N k D)
    (hcut : 2 ≤ (N : ℝ) ^ k) :
    ((squareBad N D).card : ℝ) ≤ 2 / k ^ 2 * (N : ℝ) ^ (1 - k) := by
  classical
  have hc : ((squareBad N D).card : ℝ) ≤
      1 / k ^ 2 * (largePrimeSquareExceptions N ((N : ℝ) ^ k)).card := by
    apply card_le_complements hN he hk hD (filter_subset _ _)
    intro x hx
    obtain ⟨hx, hs⟩ := mem_filter.mp hx
    obtain ⟨hpN, hp, _⟩ := atom_data hx
    obtain ⟨ha, _, hka, _, _⟩ := hD x.1 (mem_atoms.mp hx).1
    exact mem_largePrimeSquareExceptions.mpr
      ⟨complement_pos_of_even hN he hpN hp, Nat.sub_le _ _, x.1.1, ha, hka, hs⟩
  have hp := mul_le_mul_of_nonneg_left
    (largePrimeSquareExceptions_card_le_rpow (by omega : 0 < N) hcut)
    (by positivity : 0 ≤ 1 / k ^ 2)
  calc
    _ ≤ 1 / k ^ 2 * (2 * (N : ℝ) ^ (1 - k)) := hc.trans hp
    _ = _ := by ring

theorem unit_complement_bound {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 0 < N) (hD : PairDomain N k D) {x : NinthLabel}
    (hx : x ∈ unitBad N D) : (N - x.2 : ℕ) ≤ (N : ℝ) ^ (1 - k) := by
  classical
  obtain ⟨hx, hu⟩ := mem_filter.mp hx
  obtain ⟨_, hb, hka, hab, hgeom⟩ := hD x.1 (mem_atoms.mp hx).1
  have hd := (atom_data hx).2.2
  have hmul : N - x.2 = x.1.1 * x.1.2 := by
    rw [← Nat.mul_div_cancel' hd, hu, mul_one]
  have hkb : (N : ℝ) ^ k ≤ x.1.2 := hka.trans (by exact_mod_cast hab.le)
  have hprod : (x.1.1 * x.1.2 : ℕ) * (N : ℝ) ^ k ≤ N := by
    calc
      _ ≤ (x.1.1 : ℝ) * x.1.2 * x.1.2 := by
        push_cast
        exact mul_le_mul_of_nonneg_left hkb (by positivity)
      _ = (x.1.1 * x.1.2 ^ 2 : ℕ) := by push_cast; ring
      _ ≤ N := by exact_mod_cast hgeom.le
  rw [hmul, rpow_sub (by positivity : (0 : ℝ) < N), rpow_one]
  exact (le_div_iff₀ (rpow_pos_of_pos (by positivity) _)).mpr hprod

theorem unitBad_bound {N : ℕ} {k : ℝ} {D : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (he : Even N) (hk : 0 < k) (hD : PairDomain N k D) :
    ((unitBad N D).card : ℝ) ≤ 1 / k ^ 2 * (N : ℝ) ^ (1 - k) := by
  classical
  let E := Ioc 0 ⌊(N : ℝ) ^ (1 - k)⌋₊
  have hc : ((unitBad N D).card : ℝ) ≤ 1 / k ^ 2 * E.card := by
    apply card_le_complements hN he hk hD (filter_subset _ _)
    intro x hx
    have ha := (mem_filter.mp hx).1
    obtain ⟨hpN, hp, _⟩ := atom_data ha
    exact mem_Ioc.mpr ⟨complement_pos_of_even hN he hpN hp,
      Nat.le_floor (unit_complement_bound (by omega) hD hx)⟩
  have hE : (E.card : ℝ) ≤ (N : ℝ) ^ (1 - k) := by
    simpa [E] using (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (1 - k)))
  exact hc.trans (mul_le_mul_of_nonneg_left hE (by positivity))

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SeventhEighthFixedGeometry

namespace Wu2008DoubleSieve.SeventhEighth

open Finset Real

noncomputable def alpha : ℝ := 100 / 1327

noncomputable def beta : ℝ := 25 / 206

noncomputable def sigma : ℝ := 1 / 2 - 3 * alpha

noncomputable def z (N : ℕ) : ℝ := (N : ℝ) ^ alpha

noncomputable def w (N : ℕ) : ℝ := (N : ℝ) ^ beta

noncomputable def u (N : ℕ) : ℝ := (N : ℝ) ^ sigma

noncomputable def v (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 3 : ℝ)

noncomputable def seventhPairs (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (lowerPairs N N (w N) (u N)).filter fun t => u N ≤ t.1

noncomputable def eighthPairs (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (lowerPairs N N (z N) (v N)).filter fun t => (t.1 : ℝ) < v N

noncomputable def physicalT7 (N : ℕ) : Finset NinthLabel := physical N (seventhPairs N)

noncomputable def physicalT8 (N : ℕ) : Finset NinthLabel := physical N (eighthPairs N)

theorem lowerPairs_data {N : ℕ} {s t : ℝ} {a b : ℕ}
    (h : (a, b) ∈ lowerPairs N N s t) :
    Nat.Prime a ∧ Nat.Prime b ∧ a.Coprime N ∧ b.Coprime N ∧
      s ≤ a ∧ t ≤ b ∧ a < b ∧ a * b ^ 2 < N := by
  obtain ⟨hp, hab, hprod⟩ := mem_filter.mp h
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  obtain ⟨hap, hac, hsa, _⟩ := mem_primeWindow.mp ha
  obtain ⟨hbp, hbc, htb, _⟩ := mem_primeWindow.mp hb
  exact ⟨hap, hbp, hac, hbc, hsa, htb, hab, hprod⟩

theorem seventh_pairDomain {N : ℕ} (hN : 1 ≤ N) :
    PairDomain N alpha (seventhPairs N) := by
  classical
  intro t ht
  obtain ⟨ht, _⟩ := mem_filter.mp ht
  obtain ⟨ha, hb, _, _, hw, _, hab, hg⟩ := lowerPairs_data ht
  refine ⟨ha, hb, ?_, hab, hg⟩
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
    (by norm_num [alpha, beta] : alpha ≤ beta)).trans hw

theorem eighth_pairDomain (N : ℕ) : PairDomain N alpha (eighthPairs N) := by
  classical
  intro t ht
  obtain ⟨ht, _⟩ := mem_filter.mp ht
  obtain ⟨ha, hb, _, _, hz, _, hab, hg⟩ := lowerPairs_data ht
  exact ⟨ha, hb, hz, hab, hg⟩

theorem cube_geometry {N a b : ℕ} {s t : ℝ} (hN : 1 ≤ N)
    (hsa : (N : ℝ) ^ s ≤ a) (htb : (N : ℝ) ^ t ≤ b)
    (hexp : 1 ≤ s + 3 * t) : N ≤ a * b ^ 3 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : ((N : ℝ) ^ t) ^ (3 : ℕ) ≤ (b : ℝ) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (rpow_nonneg hN0.le _) htb 3
  have heq : (N : ℝ) ^ s * ((N : ℝ) ^ t) ^ (3 : ℕ) =
      (N : ℝ) ^ (s + 3 * t) := by
    rw [← rpow_natCast, ← rpow_mul hN0.le, ← rpow_add hN0]
    congr 1
    ring
  have hp := mul_le_mul hsa hc (by positivity) (by positivity : (0 : ℝ) ≤ a)
  rw [heq] at hp
  have hn : (N : ℝ) ≤ (N : ℝ) ^ (s + 3 * t) := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp
  exact_mod_cast hn.trans hp

theorem seventh_geometry {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ seventhPairs N, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ N ≤ t.1 * t.2 ^ 3 := by
  classical
  intro t ht
  obtain ⟨ht, hu⟩ := mem_filter.mp ht
  obtain ⟨ha, hb, _, _, _, hub, _, _⟩ := lowerPairs_data ht
  exact ⟨ha, hb, cube_geometry hN hu hub (by norm_num [sigma, alpha])⟩

theorem eighth_geometry {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ eighthPairs N, Nat.Prime t.1 ∧ Nat.Prime t.2 ∧ N ≤ t.1 * t.2 ^ 3 := by
  classical
  intro t ht
  obtain ⟨ht, _⟩ := mem_filter.mp ht
  obtain ⟨ha, hb, _, _, hz, hv, _, _⟩ := lowerPairs_data ht
  exact ⟨ha, hb, cube_geometry hN hz hv (by norm_num [alpha])⟩

theorem mem_physicalT8 {N a b r : ℕ} :
    (⟨(a, b), r⟩ : NinthLabel) ∈ physicalT8 N ↔
      (a, b) ∈ lowerPairs N N (z N) (v N) ∧ (a : ℝ) < v N ∧
      r < N + 1 ∧ Nat.Prime r ∧ b ≤ r ∧ a * b * r < N ∧
      Nat.Prime (N - a * b * r) := by
  classical
  simp only [physicalT8, physical, eighthPairs, mem_sigma, mem_filter, mem_range]
  tauto

end Wu2008DoubleSieve.SeventhEighth

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKModSupportOriginal

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedOriginal_abs_le_modulus_support_kscale
    (Cscale : ℝ) (hCscale : 1 ≤ Cscale) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T L x Y : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → M * T ≤ x → L ≤ x → 0 < Y →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
        (∀ t ∈ wOriginalTuples N Q a, P t →
          Y < ((wGCDTuple t).δ₁ : ℝ) ∨ Y < ((wGCDTuple t).δ₂ : ℝ)) →
      |wMaskedOriginal M N Q β c a P| ≤
        C * x ^ ε * (M * (1 + Real.log L) + L) *
          (∑ n ∈ N, |β n|) ^ 2 / Real.sqrt Y := by
  obtain ⟨D, hD, hdiv⟩ := fouvryTau_le_const_rpow (k := j + 1) (by omega)
    (show 0 < ε / 2 by linarith)
  refine ⟨16 * D ^ 2 * (4 * Cscale) ^ ε, by positivity, ?_⟩
  intro M T L x Y hM hT hL hMT hLx hY N Q hN hQ β c hc a ha hs P hP
  have hx : 1 ≤ x := hL.trans hLx
  have hK0 : 0 < Cscale := by linarith
  have hxK : x ≤ Cscale * x := le_mul_of_one_le_left (by linarith) hCscale
  let A := D * (4 * Cscale * x) ^ (ε / 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc' (q : ℕ) (hq : q ∈ Q) : |c q| ≤ A := by
    have hqx : (q : ℝ) ≤ x :=
      (by exact_mod_cast (mem_Ioc.mp (hQ hq)).2 : (q : ℝ) ≤ ⌊L⌋₊).trans
        ((Nat.floor_le (by linarith)).trans hLx)
    calc
      _ ≤ (fouvryTau j q : ℝ) := hc q hq
      _ ≤ (fouvryTau (j + 1) q : ℝ) := by exact_mod_cast fouvryTau_le_succ j q
      _ ≤ D * (q : ℝ) ^ (ε / 2) := hdiv q (mem_Ioc.mp (hQ hq)).1
      _ ≤ A := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by linarith)) hD.le
  have hrow (n : ℕ) (hn : n ∈ N) (hβn : β n ≠ 0)
      (m : ℕ) (hm : scaledDyadicCutoff M m ≠ 0) :
      (∑ q ∈ Q, if Int.ModEq q ((m : ℤ) * n) a then |c q| else 0) ≤ A := by
    have hne := mul_sub_ne_zero_of_not_dvd m n a (hs n hn hβn)
    have hnT : (n : ℝ) ≤ T :=
      (by exact_mod_cast (mem_Ioc.mp (hN hn)).2 : (n : ℝ) ≤ ⌊T⌋₊).trans
        (Nat.floor_le (by linarith))
    calc
      _ ≤ (fouvryTau (j + 1) ((m : ℤ) * n - a).natAbs : ℝ) :=
        sum_modEq_abs_le_fouvryTau j Q c hc m n a hne
      _ ≤ D * (((m : ℤ) * n - a).natAbs : ℝ) ^ (ε / 2) :=
        hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne))
      _ ≤ A := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity)
          (by
            have hb := natAbs_mul_sub_le_of_cutoff (by linarith) (hMT.trans hxK) hnT hm a ha
            nlinarith [hb])
          (by linarith)) hD.le
  have hAsq : A ^ 2 = D ^ 2 * (4 * Cscale) ^ ε * x ^ ε := by
    dsimp [A]
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 4 * Cscale * x)]
    norm_num
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Cscale) (by linarith : 0 ≤ x)]
    ring
  let S := largeSquareDivisorSet ⌊L⌋₊ (Real.sqrt Y)
  have hPS : ∀ t ∈ wOriginalTuples N Q a, P t → t.1.1 ∈ S ∨ t.1.2 ∈ S := by
    intro t ht hp
    obtain ⟨hqr, _⟩ := mem_product.mp (mem_filter.mp ht).1
    obtain ⟨hq, hr⟩ := mem_product.mp hqr
    rcases hP t ht hp with hδ | hδ
    · exact Or.inl (deltaOne_mem_largeSquareDivisorSet _ _ _
        (hQ (mem_filter.mp hq).1) hY.le hδ)
    · exact Or.inr (deltaTwo_mem_largeSquareDivisorSet _ _ _
        (hQ (mem_filter.mp hr).1) hY.le hδ)
  calc
    _ ≤ 2 * A * A * (8 * M * (1 + Real.log L) + 2 * L) *
        (∑ n ∈ N, |β n|) ^ 2 / Real.sqrt Y :=
      wMaskedOriginal_abs_le_sparse_row_cap hM hL (Real.sqrt_pos.mpr hY)
        hA hA N Q S (fun _ h => h) β c hc' a hrow P hPS
    _ ≤ 2 * A * A * (8 * (M * (1 + Real.log L) + L)) *
        (∑ n ∈ N, |β n|) ^ 2 / Real.sqrt Y := by
      gcongr
      linarith
    _ = 16 * A ^ 2 * (M * (1 + Real.log L) + L) *
        (∑ n ∈ N, |β n|) ^ 2 / Real.sqrt Y := by ring
    _ = _ := by rw [hAsq]; ring

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKModSupportPayment

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem eventually_wMaskedOriginal_zero_modulus_support_power_saving_kscale
    (Cscale : ℝ) (hCscale : 1 ≤ Cscale)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → M * T ≤ x → L ≤ M →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t →
        x ^ η < ((wGCDTuple t).δ₁ : ℝ) ∨ x ^ η < ((wGCDTuple t).δ₂ : ℝ)) →
      |wMaskedOriginal M N Q β c a P| + |wMaskedZeroMode M N Q β c a P| ≤
        2 * M * T ^ 2 * x ^ (-η / 4) := by
  obtain ⟨C, hC, hOriginal⟩ :=
    wMaskedOriginal_abs_le_modulus_support_kscale Cscale hCscale j (show 0 < η / 8 by linarith)
  obtain ⟨D, hD, hZero⟩ :=
    wMaskedZeroMode_abs_le_modulus_support j (show 0 < η / 8 by linarith)
  let p := (k - 1) * 2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    betaPayment_eventually_log_mul_rpow_le (2 * C) (by positivity) (p + 1)
      (b := η / 8 - η / 2) (d := -η / 4) (by linarith),
    betaPayment_eventually_log_mul_rpow_le (D * |dyadicCutoffMass|)
      (by positivity) (p + 2) (b := η / 8 - η / 2) (d := -η / 4) (by linarith)]
    with x hx hpayOriginal hpayZero
  intro M T L hM hT hL hMT hLM N Q hN hQ β c hβ hc a ha hs P hP
  have hx0 : 0 < x := by linarith
  have hMx : M ≤ x := (le_mul_of_one_le_right (by linarith : 0 ≤ M) hT).trans hMT
  have hTx : T ≤ x := (le_mul_of_one_le_left (by linarith : 0 ≤ T) hM).trans hMT
  have hLx : L ≤ x := hLM.trans hMx
  let H := 1 + Real.log x
  have hH : 1 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hx]
  have hHT0 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
  have hHL0 : 0 ≤ 1 + Real.log L := by linarith [Real.log_nonneg hL]
  have hHT : 1 + Real.log T ≤ H := by
    dsimp [H]
    linarith [Real.log_le_log (by linarith : 0 < T) hTx]
  have hHL : 1 + Real.log L ≤ H := by
    dsimp [H]
    linarith [Real.log_le_log (by linarith : 0 < L) hLx]
  have hB : (∑ n ∈ N, |β n|) ^ 2 ≤ T ^ 2 * H ^ p := by
    calc
      _ ≤ (T * (1 + Real.log T) ^ (k - 1)) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
          (sum_abs_le_fouvryTau_mean hk hT N hN β hβ) 2
      _ ≤ (T * H ^ (k - 1)) ^ 2 := by
        gcongr
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hroot : Real.sqrt (x ^ η) = x ^ (η / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hlength : M * (1 + Real.log L) + L ≤ 2 * M * H := by
    have := mul_le_mul_of_nonneg_left hHL (by linarith : 0 ≤ M)
    have := mul_le_mul_of_nonneg_left hH (by linarith : 0 ≤ M)
    nlinarith
  have hO : |wMaskedOriginal M N Q β c a P| ≤ M * T ^ 2 * x ^ (-η / 4) := by
    calc
      _ ≤ C * x ^ (η / 8) * (M * (1 + Real.log L) + L) *
          (∑ n ∈ N, |β n|) ^ 2 / Real.sqrt (x ^ η) :=
        hOriginal M T L x (x ^ η) hM hT hL hMT hLx
          (Real.rpow_pos_of_pos hx0 _) N Q hN hQ β c hc a ha hs P hP
      _ ≤ C * x ^ (η / 8) * (2 * M * H) *
          (T ^ 2 * H ^ p) / Real.sqrt (x ^ η) := by gcongr
      _ = M * T ^ 2 * (2 * C * H ^ (p + 1) * x ^ (η / 8 - η / 2)) := by
        rw [hroot, Real.rpow_sub hx0, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpayOriginal (by positivity)
  have hZ : |wMaskedZeroMode M N Q β c a P| ≤ M * T ^ 2 * x ^ (-η / 4) := by
    calc
      _ ≤ D * |M * dyadicCutoffMass| * x ^ (η / 8) *
          (∑ n ∈ N, |β n|) ^ 2 * (1 + Real.log L) ^ 2 / Real.sqrt (x ^ η) :=
        hZero L x (x ^ η) hL hLx (Real.rpow_pos_of_pos hx0 _)
          M N Q hQ β c hc a P hP
      _ ≤ D * (M * |dyadicCutoffMass|) * x ^ (η / 8) *
          (T ^ 2 * H ^ p) * H ^ 2 / Real.sqrt (x ^ η) := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ M)]
        gcongr
      _ = M * T ^ 2 *
          (D * |dyadicCutoffMass| * H ^ (p + 2) * x ^ (η / 8 - η / 2)) := by
        rw [hroot, Real.rpow_sub hx0, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpayZero (by positivity)
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKModSupportGeometry

noncomputable section

open Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem kModSupport_eventually_level_le_long :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      0 < T → 4 * M * T = x → T ≤ x ^ (1 / 9 : ℝ) →
      L ≤ x ^ (5 / 9 : ℝ) → L ≤ M := by
  filter_upwards [betaPayment_eventually_log_mul_rpow_le 4 (by norm_num) 0
    (b := (1 / 9 : ℝ) + 5 / 9) (d := 1) (by norm_num),
    eventually_gt_atTop (0 : ℝ)] with x hlong hx
  intro M T L hT hscale hhigh hlevel
  apply hlevel.trans
  have hbound : 4 * T * x ^ (5 / 9 : ℝ) ≤ 4 * T * M := by
    calc
      _ ≤ 4 * x ^ (1 / 9 : ℝ) * x ^ (5 / 9 : ℝ) := by gcongr
      _ = 4 * x ^ ((1 / 9 : ℝ) + 5 / 9) := by
        rw [mul_assoc, ← Real.rpow_add hx]
      _ ≤ x := by simpa only [pow_zero, mul_one, Real.rpow_one] using hlong
      _ = _ := by rw [← hscale]; ring
  exact le_of_mul_le_mul_left hbound (by positivity)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKModSupportPaymentDyadic

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_wMaskedTruncated_modulus_support_dyadic_kscale
    (Cscale : ℝ) (hCscale : 1 ≤ Cscale)
    (i k j A : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 4 * M * T = x →
      T ≤ x ^ (1 / 9 : ℝ) → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t →
        x ^ η < ((wGCDTuple t).δ₁ : ℝ) ∨ x ^ η < ((wGCDTuple t).δ₂ : ℝ)) →
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q
          (betaClean β a) c a P| ≤ x ^ 2 / Real.log x ^ A := by
  let u : ℕ := (i + 1) ^ 2 - 1
  filter_upwards [
    eventually_wMaskedOriginal_zero_modulus_support_power_saving_kscale Cscale hCscale
      (by omega : 1 ≤ k + 1) j hη,
    wMaskedTail_uniformCutoff_alpha_log_payment i k j (A + 1) hη,
    betaPayment_eventually_log_mul_rpow_le 4 (by norm_num) (u + (A + 1))
      (b := -η / 4) (d := 0) (by linarith),
    kModSupport_eventually_level_le_long,
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)]
    with x hpower htail hpay hlong hx hlog
  intro M T L hM hT hL hscale hhigh hlevel S N Q hS hN hQ
    α β c hα hβ hc a hax P hP
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by linarith
  have hMT : M * (2 * T) ≤ x := by nlinarith
  have hMx : 2 * M ≤ x := by nlinarith
  have hTx : 2 * T ≤ x := by nlinarith
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hLM : L ≤ M := hlong M T L hT0 hscale hhigh hlevel
  have hNupper : N ⊆ Ioc 0 ⌊2 * T⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hN n hn).2⟩
    have : (0 : ℝ) < n := by have := (hN n hn).1; linarith
    exact_mod_cast this
  have hSx : S ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hS m hm).2.trans hMx)⟩
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hNx : N ⊆ Ioc 0 ⌊x⌋₊ :=
    hNupper.trans (Ioc_subset_Ioc_right (Nat.floor_mono hTx))
  have hQx : Q ⊆ Ioc 0 ⌊x⌋₊ :=
    hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx))
  have hclean : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau k n : ℝ) :=
    fun n hn ↦ (abs_betaClean_le _ _ _).trans (hβ n hn)
  have hclean' : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau (k + 1) n : ℝ) :=
    fun n hn ↦ (hclean n hn).trans (by exact_mod_cast fouvryTau_le_succ k n)
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) :=
    fun m hm ↦ (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hheadPower := hpower M (2 * T) L hM (by linarith) hL hMT hLM
    N Q hNupper hQ (betaClean β a) c hclean' hc a hax
    (fun _ _ hn ↦ betaClean_nonzero_not_dvd hn) P hP
  have htailPay := htail M hM0 S N Q hSx hNx hQx α (betaClean β a) c
    hα hclean hc a P
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hAlpha : (∑ m ∈ S, α m ^ 2) ≤ 2 * M * H ^ u := by
    apply (sum_alpha_sq_dyadic_le (by omega : 1 ≤ i + 1) hM S hS α hα').trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (show 1 ≤ 2 * M by linarith)])
    dsimp [H]
    linarith [Real.log_le_log (by positivity : 0 < 2 * M) hMx]
  exact wMaskedTruncated_dyadic_power_payment hM0 hT0 (by linarith) hMT hlog
    (sum_nonneg (fun _ _ ↦ sq_nonneg _)) hAlpha
    (by simpa only [Real.rpow_zero] using hpay)
    (wUniformCutoff M (x ^ η)) N Q (betaClean β a) c a P
    (fun q hq ↦ (mem_Ioc.mp (hQx hq)).1.ne') hheadPower htailPay

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: U8PhysicalCompatible

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal

open Wu2008DoubleSieve

open Wu2008DoubleSieve.SeventhEighth

def physicalSmall (N : ℕ) : Finset Label := by
  classical
  exact (physicalT8 N).filter fun x => (x.1.1 : ℝ) < (N : ℝ)^(1/10 : ℝ)

def physicalPrefix (N : ℕ) (e : ℝ) : Finset Label := by
  classical
  exact (physicalSmall N).filter fun x => e*(N : ℝ) < (x.1.1*x.1.2*x.2 : ℕ)

def smallPrefix (N : ℕ) (e : ℝ) : Finset Label := by
  classical
  exact (physicalSmall N).filter fun x => (x.1.1*x.1.2*x.2 : ℕ) ≤ e*(N : ℝ)

def occupied (N : ℕ) (e ρ : ℝ) : Finset Key := by
  classical
  exact (physicalPrefix N e).image (gridKey ρ)

def cell (N : ℕ) (e ρ : ℝ) (k : Key) : Finset Label := by
  classical
  exact (physicalPrefix N e).filter fun x => gridKey ρ x=k

theorem physicalSmall_data {N : ℕ} {x : Label} (hx : x ∈ physicalSmall N) :
    x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.Prime ∧
    x.1.1.Coprime N ∧ x.1.2.Coprime N ∧
    (N : ℝ)^originalAlpha ≤ x.1.1 ∧ (x.1.1 : ℝ) < (N : ℝ)^(1/10 : ℝ) ∧
    (N : ℝ)^(1/3 : ℝ) ≤ x.1.2 ∧ x.1.1 < x.1.2 ∧ x.1.2 ≤ x.2 ∧
    x.1.2 < N+1 ∧ x.2 < N+1 ∧ x.1.1*x.1.2*x.2 < N ∧
    (N-x.1.1*x.1.2*x.2).Prime := by
  classical
  obtain ⟨⟨a,b⟩,r⟩ := x
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨hp,_,hrN,hr,hbr,hprod,hout⟩ := mem_physicalT8.mp hx
  obtain ⟨ha,hb,hac,hbc,hlo,hblo,hab,_⟩ := lowerPairs_data hp
  have hbN : b < N+1 := by
    have hba : b ≤ a*b := Nat.le_mul_of_pos_left b ha.pos
    have hbar : a*b ≤ a*b*r := Nat.le_mul_of_pos_right (a*b) hr.pos
    omega
  exact ⟨ha,hb,hr,hac,hbc,hlo,hs,hblo,hab,hbr,hbN,hrN,hprod,hout⟩

theorem cell_rectangle {N : ℕ} (hN : 1 ≤ N) {e ρ : ℝ} (hρ : 1 < ρ)
    {k : Key} {x : Label} (hx : x ∈ cell N e ρ k) :
    x.1.1 ∈ shortPrimeSupport N ρ k ∧ (x.1.2,x.2) ∈ longLabels N ρ k := by
  classical
  obtain ⟨hx,hkey⟩ := mem_filter.mp hx
  have hs := (mem_filter.mp hx).1
  obtain ⟨ha,hb,hr,_,hbc,hlo,hhi,hblo,_,hbr,hbN,hrN,_,_⟩ := physicalSmall_data hs
  have ga := gridIndex_bounds hρ (show (1 : ℝ) ≤ x.1.1 by exact_mod_cast ha.one_le)
  have gb := gridIndex_bounds hρ (show (1 : ℝ) ≤ x.1.2 by exact_mod_cast hb.one_le)
  have gr := gridIndex_bounds hρ (show (1 : ℝ) ≤ x.2 by exact_mod_cast hr.one_le)
  have hi := congrArg Prod.fst hkey
  have hj := congrArg (fun k : Key => k.2.1) hkey
  have hl := congrArg (fun k : Key => k.2.2) hkey
  change gridIndex ρ x.1.1 = k.1 at hi
  change gridIndex ρ x.1.2 = k.2.1 at hj
  change gridIndex ρ x.2 = k.2.2 at hl
  rw [hi] at ga
  rw [hj] at gb
  rw [hl] at gr
  refine ⟨(mem_shortPrimeSupport hN hρ k _).mpr ⟨ga.1,hlo,ga.2,hhi⟩,?_⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbN,mem_range.mpr hrN⟩,
    hb,hr,hbc,hbr,hblo,gb.1,gb.2,gr.1,gr.2⟩

theorem physicalSmall_card_split (N : ℕ) (e : ℝ) :
    (physicalSmall N).card = (physicalPrefix N e).card + (smallPrefix N e).card := by
  classical
  have h := card_filter_add_card_filter_not
    (s := physicalSmall N) (p := fun x : Label => e*(N : ℝ) < (x.1.1*x.1.2*x.2 : ℕ))
  simpa only [not_lt, physicalPrefix, smallPrefix] using h.symm

theorem output_eq_original {N : ℕ} {x : Label} (hx : x ∈ physicalSmall N) :
    output N x.1.1 (x.1.2*x.2) = N-x.1.1*x.1.2*x.2 := by
  have hprod := (physicalSmall_data hx).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm : (x.1.2*x.2)*x.1.1 = x.1.1*x.1.2*x.2 := by ring
  unfold output
  rw [← Nat.cast_mul, hm, ← Nat.cast_sub hprod.le, Int.natAbs_natCast]

end U8Literal

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKHighOmega

noncomputable section

open Classical Finset Filter

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_highOmega_signedError_bound_kscale (i k j : ℕ) {Cscale : ℝ} (hCscale : 1 ≤ Cscale)
    {U V x : ℝ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hx : 1 ≤ x)
    (hUV : U * V ≤ x) (hUx : U ≤ x) (hVx : V ≤ x)
    (S N Q : Finset ℕ) (hS : S ⊆ Ioc 0 ⌊U⌋₊)
    (hN : N ⊆ Ioc 0 ⌊V⌋₊) (hQ : Q ⊆ Ioc 0 ⌊x⌋₊)
    (α β c : ℕ → ℝ)
    (hα : ∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ))
    (hβ : ∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ))
    (hc : ∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ))
    (a : ℤ) (ha : |(a : ℝ)| ≤ Cscale*x) (ξ : ℝ) :
    |signedError S N Q α (betaHighOmega (betaClean β a) ξ) c a| ≤
      (6*Cscale*(1+Real.log Cscale)^highOmegaLogExponent i k j) * (2 : ℝ) ^ (-ξ) * x *
        (1 + Real.log (2 * x)) ^ highOmegaLogExponent i k j := by
  have hxx : x ≤ Cscale*x := le_mul_of_one_le_left (by linarith) hCscale
  have hh := betaClean_highOmega_signedError_bound i k j hU hV (hx.trans hxx)
    (hUV.trans hxx) (hUx.trans hxx) (hVx.trans hxx) S N Q hS hN
    (hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hxx))) α β c hα hβ hc a ha ξ
  have hl := kscale_log_cost hCscale hx (highOmegaLogExponent i k j)
  calc
    _ ≤ 6*(2 : ℝ)^(-ξ)*(Cscale*x)*
        (1+Real.log (2*Cscale*x))^highOmegaLogExponent i k j := by
      simpa only [mul_assoc] using hh
    _ ≤ 6*(2 : ℝ)^(-ξ)*(Cscale*x)*
        ((1+Real.log Cscale)^highOmegaLogExponent i k j *
          (1+Real.log (2*x))^highOmegaLogExponent i k j) := by gcongr
    _ = _ := by ring

theorem betaClean_highOmega_signedError_log_payment_kscale (i k j A : ℕ)
    {Cscale : ℝ} (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ U V : ℝ,
      1 ≤ U → 1 ≤ V → U * V ≤ x → U ≤ x → V ≤ x →
      ∀ S N Q : Finset ℕ,
      S ⊆ Ioc 0 ⌊U⌋₊ → N ⊆ Ioc 0 ⌊V⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale*x →
      |signedError S N Q α (betaHighOmega (betaClean β a) (highOmegaCutoff x)) c a| ≤
        x / Real.log x ^ A ∧
      |signedError S N Q α (betaClean β a) c a -
        signedError S N Q α (betaLowOmega (betaClean β a) (highOmegaCutoff x)) c a| ≤
          x / Real.log x ^ A ∧
      |signedError S N Q α (betaClean β a) c a| ≤
        |signedError S N Q α (betaLowOmega (betaClean β a) (highOmegaCutoff x)) c a| +
          x / Real.log x ^ A := by
  have hlogC := Real.log_nonneg hCscale
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    highOmega_eventually_log_payment (6*Cscale*(1+Real.log Cscale)^highOmegaLogExponent i k j) (by positivity) (highOmegaLogExponent i k j) A]
    with x hx hpay
  intro U V hU hV hUV hUx hVx S N Q hS hN hQ α β c hα hβ hc a ha
  have hb : |signedError S N Q α
      (betaHighOmega (betaClean β a) (highOmegaCutoff x)) c a| ≤ x / Real.log x ^ A := by
    calc
      _ ≤ (6*Cscale*(1+Real.log Cscale)^highOmegaLogExponent i k j) * (2 : ℝ) ^ (-highOmegaCutoff x) * x *
          (1 + Real.log (2 * x)) ^ highOmegaLogExponent i k j :=
        betaClean_highOmega_signedError_bound_kscale i k j hCscale hU hV hx hUV hUx hVx
          S N Q hS hN hQ α β c hα hβ hc a ha (highOmegaCutoff x)
      _ = x * ((6*Cscale*(1+Real.log Cscale)^highOmegaLogExponent i k j) * (2 : ℝ) ^ (-highOmegaCutoff x) *
          (1 + Real.log (2 * x)) ^ highOmegaLogExponent i k j) := by ring
      _ ≤ x * (1 / Real.log x ^ A) :=
        mul_le_mul_of_nonneg_left hpay (by linarith)
      _ = _ := by ring
  have he := signedError_eq_lowOmega_add_highOmega S N Q α (betaClean β a) c a
    (highOmegaCutoff x)
  refine ⟨hb, ?_, ?_⟩
  · rw [he, add_sub_cancel_left]
    exact hb
  · rw [he]
    exact (abs_add_le _ _).trans (add_le_add le_rfl hb)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKLargeGCDBetaClean

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_wMaskedTruncated_largeGCD_dyadic_kscale
    (i k j : ℕ) (A : ℝ) {η Cscale : ℝ} (hη : 0 < η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 4 * M * T = x → L ≤ x ^ (5 / 9 : ℝ) →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t → x ^ η < (t.2.1.gcd t.2.2 : ℝ)) →
      |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q (betaClean β a) c a P| ≤
        12 * M * T ^ 2 * x ^ (-η / 8) ∧
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q (betaClean β a) c a P| ≤
          x ^ 2 / (Real.log x) ^ A := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_wMaskedTruncated_largeGCD_power_saving_kscale
      (k := k + 1) (j := j + 1) (by omega) (by omega) hη hCscale,
    wMaskedTruncated_largeGCD_alpha_real_log_payment_kscale
      (i := i + 1) (k := k + 1) (j := j + 1) (by omega) (by omega) (by omega) A hη hCscale]
    with x hx hpower hpay
  intro M T L hM hT _ hscale hlevel S N Q hS hN hQ α β c hα hβ hc a ha P hP
  have hN' : N ⊆ Ioc 0 ⌊2 * T⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hN n hn).2⟩
    have : (0 : ℝ) < n := by have := (hN n hn).1; linarith
    exact_mod_cast this
  have hLx : L ≤ x := hlevel.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hx (show (5 / 9 : ℝ) ≤ 1 by norm_num))
  have hQ' : Q ⊆ Ioc 0 ⌊x⌋₊ :=
    hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx))
  have hMT : M * (2 * T) ≤ x := by nlinarith
  have hT' : 1 ≤ 2 * T := by linarith
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) := by
    intro m hm
    exact (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hβ' : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau (k + 1) n : ℝ) := by
    intro n hn
    exact ((abs_betaClean_le _ _ _).trans (hβ n hn)).trans
      (by exact_mod_cast fouvryTau_le_succ k n)
  have hc' : ∀ q ∈ Q, |c q| ≤ (fouvryTau (j + 1) q : ℝ) := by
    intro q hq
    exact (hc q hq).trans (by exact_mod_cast fouvryTau_le_succ j q)
  have hs : ∀ n ∈ N, betaClean β a n ≠ 0 → ¬(n : ℤ) ∣ a :=
    fun _ _ hn => betaClean_nonzero_not_dvd hn
  refine ⟨?_, hpay M (2 * T) hM hT' hMT S N Q hS hN' hQ'
    α (betaClean β a) c hα' hβ' hc' a ha hs P hP⟩
  exact (hpower M (2 * T) hM hT' hMT N Q hN' hQ'
    (betaClean β a) c hβ' hc' a ha hs P hP).trans_eq (by ring)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: U8SmallPrefixFibres

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

open Wu2008DoubleSieve Wu2008DoubleSieve.SeventhEighth

def pairs (N : ℕ) (e : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (eighthPairs N).filter fun t =>
    (t.1 : ℝ) < (N : ℝ)^(1/10 : ℝ) ∧ (t.1*t.2^2 : ℕ) ≤ e*(N : ℝ)

def interval (N : ℕ) (e : ℝ) (t : ℕ × ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter fun r =>
    t.2 ≤ r ∧ t.1*t.2*r < N ∧ (t.1*t.2*r : ℕ) ≤ e*(N : ℝ)

def primePair (N : ℕ) (e : ℝ) (t : ℕ × ℕ) : Finset ℕ := by
  classical
  exact (interval N e t).filter fun r => r.Prime ∧ (N-t.1*t.2*r).Prime

theorem mem_smallPrefix_iff {N : ℕ} {e : ℝ} {x : Label} :
    x ∈ smallPrefix N e ↔ x ∈ physicalSmall N ∧
      (x.1.1*x.1.2*x.2 : ℕ) ≤ e*(N : ℝ) := by
  classical
  exact mem_filter

theorem pair_square_le {N : ℕ} {e : ℝ} {x : Label}
    (hx : x ∈ smallPrefix N e) :
    (x.1.1*x.1.2^2 : ℕ) ≤ e*(N : ℝ) := by
  obtain ⟨hs,hcut⟩ := mem_smallPrefix_iff.mp hx
  have hd := physicalSmall_data hs
  have hbr : x.1.2 ≤ x.2 := hd.2.2.2.2.2.2.2.2.2.1
  have hm : x.1.1*x.1.2^2 ≤ x.1.1*x.1.2*x.2 := by
    simpa only [pow_two, mul_assoc] using Nat.mul_le_mul_left (x.1.1*x.1.2) hbr
  exact (show ((x.1.1*x.1.2^2 : ℕ) : ℝ) ≤ ((x.1.1*x.1.2*x.2 : ℕ) : ℝ) by exact_mod_cast hm).trans hcut

theorem smallPrefix_eq_sigma (N : ℕ) (e : ℝ) :
    smallPrefix N e = (pairs N e).sigma (primePair N e) := by
  classical
  ext x
  obtain ⟨⟨a,b⟩,r⟩ := x
  constructor
  · intro hx
    have hsq := pair_square_le hx
    obtain ⟨hs,hcut⟩ := mem_smallPrefix_iff.mp hx
    obtain ⟨ht,ha⟩ := mem_filter.mp hs
    obtain ⟨hp,hav,hrN,hr,hbr,hprod,hout⟩ := mem_physicalT8.mp ht
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hav⟩,ha,hsq⟩,?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrN,hbr,hprod,hcut⟩,hr,hout⟩
  · intro hx
    obtain ⟨hp,hr⟩ := mem_sigma.mp hx
    obtain ⟨hp,ha,_hsq⟩ := mem_filter.mp hp
    obtain ⟨hp,hav⟩ := mem_filter.mp hp
    obtain ⟨hr,hrp,hout⟩ := mem_filter.mp hr
    obtain ⟨hrN,hbr,hprod,hcut⟩ := mem_filter.mp hr
    exact mem_smallPrefix_iff.mpr ⟨mem_filter.mpr
      ⟨mem_physicalT8.mpr ⟨hp,hav,mem_range.mp hrN,hrp,hbr,hprod,hout⟩,ha⟩,hcut⟩

theorem smallPrefix_card_eq_sum (N : ℕ) (e : ℝ) :
    (smallPrefix N e).card = ∑ t ∈ pairs N e, (primePair N e t).card := by
  rw [smallPrefix_eq_sigma, card_sigma]

theorem smallPrefix_card_real_eq_sum (N : ℕ) (e : ℝ) :
    ((smallPrefix N e).card : ℝ) = ∑ t ∈ pairs N e, ((primePair N e t).card : ℝ) := by
  rw [smallPrefix_card_eq_sum, Nat.cast_sum]

theorem pairs_data {N : ℕ} {e : ℝ} {t : ℕ × ℕ} (ht : t ∈ pairs N e) :
    t.1.Prime ∧ t.2.Prime ∧ (t.1*t.2).Coprime N ∧
    (N : ℝ)^originalAlpha ≤ t.1 ∧ (t.1 : ℝ) < (N : ℝ)^(1/10 : ℝ) ∧
    (N : ℝ)^(1/3 : ℝ) ≤ t.2 ∧ t.1 < t.2 ∧
    (t.1*t.2^2 : ℕ) ≤ e*(N : ℝ) := by
  obtain ⟨ht,ha,hcut⟩ := mem_filter.mp ht
  obtain ⟨ht,_⟩ := mem_filter.mp ht
  obtain ⟨hp,hq,hpc,hqc,hlo,hql,hpq,_⟩ := lowerPairs_data ht
  exact ⟨hp,hq,hpc.mul_left hqc,hlo,ha,hql,hpq,hcut⟩

theorem primePair_cutoff {N : ℕ} {e : ℝ} {t : ℕ × ℕ} {r : ℕ}
    (ht : t ∈ pairs N e) (hr : r ∈ primePair N e t) :
    t.2 ≤ r ∧ (r : ℝ) ≤ e*(N : ℝ)/(t.1*t.2 : ℕ) ∧
      (1-e)*(N : ℝ) ≤ (N-t.1*t.2*r : ℕ) := by
  obtain ⟨hi,_,_⟩ := mem_filter.mp hr
  obtain ⟨_,hbr,hprod,hcut⟩ := mem_filter.mp hi
  have hd := pairs_data ht
  have hpos : (0 : ℝ) < (t.1*t.2 : ℕ) := by
    exact_mod_cast Nat.mul_pos hd.1.pos hd.2.1.pos
  refine ⟨hbr, (le_div_iff₀ hpos).mpr ?_, ?_⟩
  · simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using hcut
  · rw [Nat.cast_sub hprod.le]
    nlinarith

end U8Literal.SmallProduct

end

end

section

-- Source: U8SmallPrefixTwoLinear

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

def twoLinear (N : ℕ) (t : ℕ × ℕ) (r : ℕ) : ℕ := r*(N-t.1*t.2*r)

def sievePrimes (Z : ℝ) : Finset ℕ := by
  classical
  exact (range ⌈Z⌉₊).filter fun p => p.Prime

theorem mem_sievePrimes {Z : ℝ} {p : ℕ} :
    p ∈ sievePrimes Z ↔ p.Prime ∧ (p : ℝ) < Z := by
  classical
  simp only [sievePrimes, mem_filter, mem_range, Nat.lt_ceil]
  tauto

theorem sievePrimes_prod_ne_zero (Z : ℝ) : (sievePrimes Z).prod id ≠ 0 := by
  classical
  exact prod_ne_zero_iff.mpr fun p hp => (mem_sievePrimes.mp hp).1.ne_zero

theorem primePair_coprime {N : ℕ} {e Z : ℝ} {t : ℕ × ℕ} {r : ℕ}
    (ht : t ∈ pairs N e) (hr : r ∈ primePair N e t)
    (hZb : Z ≤ (t.2 : ℝ)) (hZo : Z ≤ (1-e)*(N : ℝ)) :
    (twoLinear N t r).Coprime ((sievePrimes Z).prod id) := by
  classical
  have hc := primePair_cutoff ht hr
  obtain ⟨_,hrp,hop⟩ := mem_filter.mp hr
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hp,hpZ⟩ := mem_sievePrimes.mp hp
  have hbr : (t.2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hc.1
  have hpr : p < r := by exact_mod_cast hpZ.trans_le (hZb.trans hbr)
  have hpo : p < N-t.1*t.2*r := by exact_mod_cast hpZ.trans_le (hZo.trans hc.2.2)
  exact (Nat.coprime_of_lt_prime hp.ne_zero hpr hrp).mul_left
    (Nat.coprime_of_lt_prime hp.ne_zero hpo hop)

def divisorSum (D : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ D, if d ∣ m then w d else 0

theorem divisorSum_eq_one {D : Finset ℕ} {Q m : ℕ} {w : ℕ → ℝ}
    (h1 : 1 ∈ D) (hD : ∀ d ∈ D, d ∣ Q) (hw : w 1 = 1)
    (hc : m.Coprime Q) : divisorSum D w m = 1 := by
  classical
  unfold divisorSum
  rw [sum_eq_single 1]
  · simpa using hw
  · intro d hd hd1
    have hn : ¬d ∣ m := fun hdm => hd1 (Nat.eq_one_of_dvd_coprimes hc hdm (hD d hd))
    simp only [ite_eq_right hn]
  · exact fun hn => False.elim (hn h1)

theorem primePair_card_le_square {N : ℕ} {e Z : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (hZb : Z ≤ (t.2 : ℝ)) (hZo : Z ≤ (1-e)*(N : ℝ))
    (D : Finset ℕ) (w : ℕ → ℝ) (h1 : 1 ∈ D)
    (hD : ∀ d ∈ D, d ∣ (sievePrimes Z).prod id) (hw : w 1 = 1) :
    ((primePair N e t).card : ℝ) ≤
      ∑ r ∈ interval N e t, (divisorSum D w (twoLinear N t r))^2 := by
  classical
  calc
    ((primePair N e t).card : ℝ) = ∑ r ∈ primePair N e t, (1 : ℝ) := by simp
    _ = ∑ r ∈ primePair N e t, (divisorSum D w (twoLinear N t r))^2 := by
      apply sum_congr rfl
      intro r hr
      rw [divisorSum_eq_one h1 hD hw (primePair_coprime ht hr hZb hZo), one_pow]
    _ ≤ ∑ r ∈ interval N e t, (divisorSum D w (twoLinear N t r))^2 := by
      apply sum_le_sum_of_subset_of_nonneg
      · exact filter_subset _ _
      · intro r _ _
        exact sq_nonneg _

def divisibilityCount (N : ℕ) (e : ℝ) (t : ℕ × ℕ) (d f : ℕ) : ℕ := by
  classical
  exact ((interval N e t).filter fun r => d ∣ twoLinear N t r ∧ f ∣ twoLinear N t r).card

def quadratic (N : ℕ) (e : ℝ) (t : ℕ × ℕ) (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ f ∈ D, w d * w f * (divisibilityCount N e t d f : ℝ)

theorem square_eq_quadratic (N : ℕ) (e : ℝ) (t : ℕ × ℕ)
    (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ r ∈ interval N e t, (divisorSum D w (twoLinear N t r))^2) =
      quadratic N e t D w := by
  classical
  unfold divisorSum quadratic
  simp_rw [pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  have hpoint (r : ℕ) :
      (if d ∣ twoLinear N t r then w d else 0) *
        (if f ∣ twoLinear N t r then w f else 0) =
      if d ∣ twoLinear N t r ∧ f ∣ twoLinear N t r then w d*w f else 0 := by
    split_ifs <;> simp_all
  simp_rw [hpoint]
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul, divisibilityCount]
  ring

theorem smallPrefix_card_le_twoLinearQuadratic (N : ℕ) (e Z : ℝ)
    (hZb : Z ≤ (N : ℝ)^(1/3 : ℝ)) (hZo : Z ≤ (1-e)*(N : ℝ))
    (D : Finset ℕ) (w : ℕ → ℝ) (h1 : 1 ∈ D)
    (hD : ∀ d ∈ D, d ∣ (sievePrimes Z).prod id) (hw : w 1 = 1) :
    ((smallPrefix N e).card : ℝ) ≤ ∑ t ∈ pairs N e, quadratic N e t D w := by
  rw [smallPrefix_card_real_eq_sum]
  apply sum_le_sum
  intro t ht
  have htb := (pairs_data ht).2.2.2.2.2.1
  exact (primePair_card_le_square ht (hZb.trans htb) hZo D w h1 hD hw).trans_eq
    (square_eq_quadratic N e t D w)

theorem cubeRoot_le_output_floor {N : ℕ} {e : ℝ} (hN : 4 ≤ N) (he : e ≤ 1/2) :
    (N : ℝ)^(1/3 : ℝ) ≤ (1-e)*(N : ℝ) := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc
    (N : ℝ)^(1/3 : ℝ) ≤ (N : ℝ)^(1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = Real.sqrt (N : ℝ) := Real.sqrt_eq_rpow (N : ℝ) |>.symm
    _ ≤ (N : ℝ)/2 := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
    _ ≤ (1-e)*(N : ℝ) := by nlinarith

theorem smallPrefix_card_le_cubeRootQuadratic (N : ℕ) (e : ℝ)
    (hN : 4 ≤ N) (he : e ≤ 1/2)
    (D : Finset ℕ) (w : ℕ → ℝ) (h1 : 1 ∈ D)
    (hD : ∀ d ∈ D, d ∣ (sievePrimes ((N : ℝ)^(1/3 : ℝ))).prod id)
    (hw : w 1 = 1) :
    ((smallPrefix N e).card : ℝ) ≤ ∑ t ∈ pairs N e, quadratic N e t D w :=
  smallPrefix_card_le_twoLinearQuadratic N e _ le_rfl
    (cubeRoot_le_output_floor hN he) D w h1 hD hw

end U8Literal.SmallProduct

end

end

section

-- Source: U8SmallPrefixLocalRoots

noncomputable section

open Finset

namespace U8Literal.SmallProduct

def localRoots (p N a : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact univ.filter fun x => x*((N : ZMod p)-(a : ZMod p)*x)=0

theorem localRoots_eq_pair {p N a : ℕ} [Fact p.Prime] (ha : ¬p ∣ a) :
    localRoots p N a = {0, (N : ZMod p)/(a : ZMod p)} := by
  classical
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  ext x
  simp only [localRoots, mem_filter, mem_univ, true_and, mul_eq_zero,
    mem_insert, mem_singleton]
  apply or_congr Iff.rfl
  rw [sub_eq_zero, eq_div_iff ha0]
  constructor <;> intro h <;> simpa only [mul_comm] using h.symm

theorem localRoots_card_two {p N a : ℕ} [Fact p.Prime]
    (ha : ¬p ∣ a) (hN : ¬p ∣ N) : (localRoots p N a).card = 2 := by
  classical
  rw [localRoots_eq_pair ha]
  apply card_pair
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hN0 : (N : ZMod p) ≠ 0 := fun h => hN ((ZMod.natCast_eq_zero_iff N p).mp h)
  exact Ne.symm (div_ne_zero hN0 ha0)

theorem localRoots_card_one_of_dvd_N {p N a : ℕ} [Fact p.Prime]
    (ha : ¬p ∣ a) (hN : p ∣ N) : (localRoots p N a).card = 1 := by
  classical
  rw [localRoots_eq_pair ha, (ZMod.natCast_eq_zero_iff N p).mpr hN]
  simp

end U8Literal.SmallProduct

end

end

section

-- Source: U8TwoLinearCRT

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct

def residueRootCount (m N a : ℕ) : ℕ :=
  Nat.card {x : ZMod m // x * ((N : ZMod m) - (a : ZMod m) * x) = 0}

def residueRootCRT (m n N a : ℕ) (h : m.Coprime n) :
    {x : ZMod (m*n) // x*((N : ZMod (m*n))-(a : ZMod (m*n))*x)=0} ≃
    {x : ZMod m // x*((N : ZMod m)-(a : ZMod m)*x)=0} ×
    {x : ZMod n // x*((N : ZMod n)-(a : ZMod n)*x)=0} := by
  let E := ZMod.chineseRemainder h
  refine (Equiv.subtypeEquiv E.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  have he := E.injective.eq_iff (a := x*((N : ZMod (m*n))-(a : ZMod (m*n))*x)) (b := 0)
  simpa [map_mul, map_sub, map_natCast, map_zero, Prod.ext_iff] using he.symm

theorem residueRootCount_mul (m n N a : ℕ) (h : m.Coprime n) :
    residueRootCount (m*n) N a = residueRootCount m N a * residueRootCount n N a := by
  unfold residueRootCount
  rw [Nat.card_congr (residueRootCRT m n N a h), Nat.card_prod]

theorem residueRootCount_one (N a : ℕ) : residueRootCount 1 N a = 1 := by
  unfold residueRootCount
  have : Unique {x : ZMod 1 // x*((N : ZMod 1)-(a : ZMod 1)*x)=0} :=
    { default := ⟨0, by simp⟩, uniq := fun _ => Subsingleton.elim _ _ }
  exact Nat.card_unique

theorem residueRootCount_prime {p : ℕ} [Fact p.Prime] (N a : ℕ) :
    residueRootCount p N a = (localRoots p N a).card := by
  classical
  simp only [residueRootCount, Nat.card_eq_fintype_card, Fintype.card_subtype,
    localRoots]

theorem residueRootCount_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (N a : ℕ) :
    residueRootCount (s.prod id) N a = ∏ p ∈ s, residueRootCount p N a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueRootCount_one]
  | @insert p s hp ih =>
    have hpP := hs p (mem_insert_self p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : p.Coprime (s.prod id) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (hpP.coprime_iff_not_dvd).mpr fun hd =>
        hp ((hsP q hq).eq_one_or_self_of_dvd p hd |>.resolve_left hpP.ne_one ▸ hq)
    rw [prod_insert hp, prod_insert hp, id_eq, residueRootCount_mul p (s.prod id) N a hc, ih hsP]

theorem residueRootCount_squarefree {m : ℕ} (hm : Squarefree m) (N a : ℕ) :
    residueRootCount m N a = ∏ p ∈ m.primeFactors, residueRootCount p N a := by
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hm]
  exact residueRootCount_prod _ (fun p hp => Nat.prime_of_mem_primeFactors hp) N a

def nuN (N m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, if p ∣ N then 1 else 2

theorem small_prime_not_dvd_pair {N p : ℕ} {e : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (hp : p.Prime)
    (hsmall : (p : ℝ) < (N : ℝ)^originalAlpha) :
    ¬p ∣ t.1*t.2 := by
  have hd := pairs_data ht
  have hp1 : p < t.1 := by exact_mod_cast hsmall.trans_le hd.2.2.2.1
  have hp2 : p < t.2 := hp1.trans hd.2.2.2.2.2.2.1
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · exact (ne_of_lt hp1) ((hd.1.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  · exact (ne_of_lt hp2) ((hd.2.1.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)

theorem residueRootCount_eq_nuN {N m : ℕ} {e : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e) (hm : Squarefree m)
    (hsmall : ∀ p ∈ m.primeFactors,
      (p : ℝ) < (N : ℝ)^originalAlpha) :
    residueRootCount m N (t.1*t.2) = nuN N m := by
  classical
  rw [residueRootCount_squarefree hm, nuN]
  apply prod_congr rfl
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpP⟩
  have ha := small_prime_not_dvd_pair ht hpP (hsmall p hp)
  rw [residueRootCount_prime]
  by_cases hN : p ∣ N
  · rw [ite_eq_left hN, localRoots_card_one_of_dvd_N ha hN]
  · rw [ite_eq_right hN, localRoots_card_two ha hN]

theorem sievePrimes_prod_squarefree (Z : ℝ) : Squarefree ((sievePrimes Z).prod id) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (mem_sievePrimes.mp hp).1 (mem_sievePrimes.mp hq).1).mpr hpq
  · intro p hp
    exact (mem_sievePrimes.mp hp).1.squarefree

theorem sieve_lcm_squarefree {d f : ℕ} {Z : ℝ}
    (hd : d ∣ (sievePrimes Z).prod id) (hf : f ∣ (sievePrimes Z).prod id) :
    Squarefree (Nat.lcm d f) :=
  (sievePrimes_prod_squarefree Z).squarefree_of_dvd (Nat.lcm_dvd hd hf)

theorem lcm_rootCount_small_support {N d f : ℕ} {e Z : ℝ} {t : ℕ × ℕ}
    (ht : t ∈ pairs N e)
    (hd : d ∣ (sievePrimes Z).prod id) (hf : f ∣ (sievePrimes Z).prod id)
    (hsd : ∀ p ∈ d.primeFactors, (p : ℝ) < (N : ℝ)^originalAlpha)
    (hsf : ∀ p ∈ f.primeFactors, (p : ℝ) < (N : ℝ)^originalAlpha) :
    residueRootCount (Nat.lcm d f) N (t.1*t.2) = nuN N (Nat.lcm d f) := by
  apply residueRootCount_eq_nuN ht (sieve_lcm_squarefree hd hf)
  intro p hp
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  rcases hpP.dvd_mul.mp (hpd.trans (Nat.lcm_dvd_mul d f)) with h | h
  · exact hsd p (hpP.mem_primeFactors h (ne_zero_of_dvd_ne_zero (sievePrimes_prod_ne_zero Z) hd))
  · exact hsf p (hpP.mem_primeFactors h (ne_zero_of_dvd_ne_zero (sievePrimes_prod_ne_zero Z) hf))

end U8Literal.SmallProduct

end

end

section

-- Source: U8TwoDimensionalDensity

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct.TwoDimensional

def roots (N p : ℕ) : ℝ := if p ∣ N then 1 else 2

def density (N : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p => roots N p / p)

def term (N d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, roots N p / ((p : ℝ) - roots N p)

def carrier (Z R : ℝ) : Finset ℕ := by
  classical
  exact ((sievePrimes Z).prod id).divisors.filter fun d => (d : ℝ) ≤ R

def denominator (N : ℕ) (Z R : ℝ) : ℝ := ∑ d ∈ carrier Z R, term N d

theorem roots_pos (N p : ℕ) : 0 < roots N p := by
  unfold roots
  split_ifs <;> norm_num

theorem roots_le (N p : ℕ) : 1 ≤ roots N p := by
  unfold roots
  split_ifs <;> norm_num

theorem roots_lt {N p : ℕ} (hN : Even N) (hp : p.Prime) : roots N p < p := by
  unfold roots
  split_ifs with h
  · exact_mod_cast hp.one_lt
  · have hn : p ≠ 2 := fun he => h (he.symm ▸ hN.two_dvd)
    have : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hn)
    exact_mod_cast this

theorem density_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    density N p = roots N p / p := by
  simp [density, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors]

theorem primorial_squarefree (Z : ℝ) : Squarefree ((sievePrimes Z).prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (mem_sievePrimes.mp hp).1.squarefree)
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (mem_sievePrimes.mp hp).1 (mem_sievePrimes.mp hq).1).mpr hpq)

def model (N : ℕ) (hN : Even N) (Z : ℝ) : BoundingSieve where
  support := ∅
  prodPrimes := (sievePrimes Z).prod id
  prodPrimes_squarefree := primorial_squarefree Z
  weights := fun _ => 0
  weights_nonneg := fun _ => le_rfl
  totalMass := 0
  nu := density N
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp _
    rw [density_prime N hp]
    exact div_pos (roots_pos N p) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := by
    intro p hp _
    rw [density_prime N hp]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (roots_lt hN hp)

theorem term_eq (N : ℕ) (hN : Even N) (Z : ℝ) {d : ℕ}
    (hd : d ∣ (sievePrimes Z).prod id) :
    (model N hN Z).selbergTerms d = term N d := by
  rw [BoundingSieve.selbergTerms_apply, ← (model N hN Z).prod_primeFactors_nu hd,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  change density N p * (1 - density N p)⁻¹ = _
  rw [density_prime N hp']
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
  have hsub : (p : ℝ) - roots N p ≠ 0 := sub_ne_zero.mpr (roots_lt hN hp').ne'
  field_simp

end U8Literal.SmallProduct.TwoDimensional

end

end

section

-- Source: U8TruncatedSelberg

noncomputable section

open Finset

open scoped BigOperators ArithmeticFunction.Moebius

namespace U8Literal.SmallProduct.TruncatedSelberg

open scoped Classical

def C (S : BoundingSieve) (R : ℝ) : Finset ℕ :=
  S.prodPrimes.divisors.filter fun d => (d : ℝ) ≤ R

def G (S : BoundingSieve) (R : ℝ) : ℝ := ∑ d ∈ C S R, S.selbergTerms d

def X (S : BoundingSieve) (R : ℝ) (e : ℕ) : ℝ :=
  if e ∈ C S R then (μ e : ℝ) * S.selbergTerms e / G S R else 0

def weight (S : BoundingSieve) (R : ℝ) (d : ℕ) : ℝ :=
  if d ∣ S.prodPrimes then
    (∑ e ∈ S.prodPrimes.divisors, if d ∣ e then (μ (e/d) : ℝ)*X S R e else 0) / S.nu d
  else 0

theorem G_pos (S : BoundingSieve) {R : ℝ} (hR : 1 ≤ R) : 0 < G S R := by
  apply Finset.sum_pos
  · intro d hd
    exact S.selbergTerms_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  · exact ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, S.prodPrimes_ne_zero⟩,
      by simpa using hR⟩⟩

theorem X_zero (S : BoundingSieve) {R : ℝ} {e : ℕ} (h : R < e) : X S R e = 0 := by
  simp [X, C, not_le.mpr h]

theorem weight_zero (S : BoundingSieve) {R : ℝ} {d : ℕ}
    (h : ¬ d ∣ S.prodPrimes ∨ R < d) : weight S R d = 0 := by
  unfold weight
  split_ifs with hd
  · rcases h with h | h
    · exact (h hd).elim
    · apply (div_eq_zero_iff).mpr
      left
      apply sum_eq_zero
      intro e he
      split_ifs with hde
      · have hde' : (d : ℝ) ≤ e := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero
            (ne_zero_of_dvd_ne_zero S.prodPrimes_ne_zero (Nat.mem_divisors.mp he).1)) hde
        rw [X_zero S (h.trans_le hde'), mul_zero]
      · rfl
  · rfl

theorem weight_support (S : BoundingSieve) {R : ℝ} {d : ℕ}
    (h : weight S R d ≠ 0) : d ∈ C S R := by
  apply mem_filter.mpr
  have hd : d ∣ S.prodPrimes := by
    by_contra hn
    exact h (weight_zero S (Or.inl hn))
  refine ⟨Nat.mem_divisors.mpr ⟨hd, S.prodPrimes_ne_zero⟩, ?_⟩
  by_contra hn
  exact h (weight_zero S (Or.inr (lt_of_not_ge hn)))

theorem weight_one (S : BoundingSieve) {R : ℝ} (hR : 1 ≤ R) : weight S R 1 = 1 := by
  rw [weight, ite_eq_left (one_dvd _), S.nu_mult.map_one, div_one]
  simp only [one_dvd, ite_true, Nat.div_one]
  have heq : ∀ e ∈ S.prodPrimes.divisors,
      (μ e : ℝ) * X S R e = if e ∈ C S R then S.selbergTerms e / G S R else 0 := by
    intro e he
    have hmu : (μ e : ℝ)^2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
        (S.squarefree_of_mem_divisors_prodPrimes he)
    unfold X
    split_ifs <;> try simp only [mul_zero]
    calc
      _ = (μ e : ℝ)^2 * S.selbergTerms e / G S R := by ring
      _ = _ := by rw [hmu, one_mul]
  simp_rw [Finset.sum_congr rfl heq]
  rw [← sum_filter]
  have hc : S.prodPrimes.divisors.filter (fun e => e ∈ C S R) = C S R :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [hc, ← sum_div]
  exact div_self (G_pos S hR).ne'

private theorem wu1433_reverse_cancel (S : BoundingSieve) {l e : ℕ}
    (he : e ∈ S.prodPrimes.divisors) :
    (∑ d ∈ S.prodPrimes.divisors,
      if l ∣ d ∧ d ∣ e then (μ (e/d) : ℝ) else 0) =
      if e = l then 1 else 0 := by
  have he0 := ne_zero_of_dvd_ne_zero S.prodPrimes_ne_zero (Nat.mem_divisors.mp he).1
  by_cases hl : l ∣ e
  · have hf : S.prodPrimes.divisors.filter (fun d => l ∣ d ∧ d ∣ e) =
        e.divisors.filter fun d => l ∣ d := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_,hld,hde⟩
        exact ⟨⟨hde,he0⟩,hld⟩
      · rintro ⟨⟨hde,_⟩,hld⟩
        exact ⟨⟨hde.trans (Nat.mem_divisors.mp he).1,S.prodPrimes_ne_zero⟩,hld,hde⟩
    rw [← sum_filter, hf, sum_filter]
    exact AnalyticNumberTheory.Sieve.sum_moebius_quotient_of_dvd he0 hl
  · have hne : e ≠ l := fun h => hl (h ▸ dvd_refl e)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d _
    exact ite_eq_right (fun h => hl (h.1.trans h.2))

theorem diagonal (S : BoundingSieve) (R : ℝ) {l : ℕ} (hl : l ∣ S.prodPrimes) :
    (∑ d ∈ S.prodPrimes.divisors, if l ∣ d then S.nu d * weight S R d else 0) =
      X S R l := by
  have hw (d : ℕ) (hd : d ∈ S.prodPrimes.divisors) :
      S.nu d * weight S R d =
        ∑ e ∈ S.prodPrimes.divisors, if d ∣ e then (μ (e/d) : ℝ)*X S R e else 0 := by
    rw [weight, ite_eq_left (Nat.mem_divisors.mp hd).1]
    exact mul_div_cancel₀ _ (S.nu_ne_zero (Nat.mem_divisors.mp hd).1)
  have hexp :
      (∑ d ∈ S.prodPrimes.divisors, if l ∣ d then S.nu d * weight S R d else 0) =
      ∑ d ∈ S.prodPrimes.divisors, ∑ e ∈ S.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ e then (μ (e/d) : ℝ) else 0)*X S R e := by
    apply sum_congr rfl
    intro d hd
    rw [hw d hd]
    by_cases hld : l ∣ d <;> simp [hld, ite_mul]
  rw [hexp, sum_comm]
  simp_rw [← sum_mul]
  have hc := fun (e : ℕ) (he : e ∈ S.prodPrimes.divisors) => wu1433_reverse_cancel S (l := l) he
  simp_rw [Finset.sum_congr rfl (fun e he => congrArg (fun z : ℝ => z * X S R e) (hc e he))]
  simp only [ite_mul, one_mul, zero_mul]
  exact sum_ite_eq_of_mem' _ l _ (Nat.mem_divisors.mpr ⟨hl,S.prodPrimes_ne_zero⟩)

theorem main_eq (S : BoundingSieve) {R : ℝ} (hR : 1 ≤ R) :
    S.mainSum (BoundingSieve.lambdaSquared (weight S R)) = 1 / G S R := by
  rw [S.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hpoint (l : ℕ) (hl : l ∈ S.prodPrimes.divisors) :
      (S.selbergTerms l)⁻¹ *
        (∑ d ∈ S.prodPrimes.divisors, if l ∣ d then S.nu d * weight S R d else 0)^2 =
      if l ∈ C S R then S.selbergTerms l / (G S R)^2 else 0 := by
    rw [diagonal S R (Nat.mem_divisors.mp hl).1, X]
    split_ifs
    · have hg := (S.selbergTerms_pos (Nat.mem_divisors.mp hl).1).ne'
      have hmu : (μ l : ℝ)^2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree
          (S.squarefree_of_mem_divisors_prodPrimes hl)
      rw [div_pow, mul_pow, hmu, one_mul]
      field_simp
    · simp
  rw [sum_congr rfl hpoint, ← sum_filter]
  have hc : S.prodPrimes.divisors.filter (fun e => e ∈ C S R) = C S R :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [hc, ← sum_div]
  change G S R / (G S R)^2 = 1 / G S R
  field_simp [(G_pos S hR).ne']

theorem abs_X (S : BoundingSieve) {R : ℝ} (hR : 1 ≤ R) (e : ℕ) :
    |X S R e| = if e ∈ C S R then S.selbergTerms e / G S R else 0 := by
  unfold X
  split_ifs with he
  · have heQ := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
    have hmu : |(μ e : ℝ)| = 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
        (S.squarefree_of_dvd_prodPrimes heQ)
    rw [abs_div, abs_mul, hmu, one_mul,
      abs_of_pos (S.selbergTerms_pos heQ), abs_of_pos (G_pos S hR)]
  · exact abs_zero

theorem sum_abs_X (S : BoundingSieve) {R : ℝ} (hR : 1 ≤ R) :
    (∑ e ∈ S.prodPrimes.divisors, |X S R e|) = 1 := by
  simp_rw [abs_X S hR]
  rw [← sum_filter]
  have hc : S.prodPrimes.divisors.filter (fun e => e ∈ C S R) = C S R :=
    filter_mem_eq_inter |>.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [hc, ← sum_div]
  exact div_self (G_pos S hR).ne'

theorem abs_weight_le_inv (S : BoundingSieve) {R : ℝ} (hR : 1 ≤ R)
    {d : ℕ} (hd : d ∣ S.prodPrimes) : |weight S R d| ≤ 1 / S.nu d := by
  rw [weight, ite_eq_left hd, abs_div, abs_of_pos (S.nu_pos_of_dvd_prodPrimes hd)]
  apply div_le_div_of_nonneg_right _ (S.nu_pos_of_dvd_prodPrimes hd).le
  calc
    _ ≤ ∑ e ∈ S.prodPrimes.divisors,
        |if d ∣ e then (μ (e/d) : ℝ)*X S R e else 0| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ S.prodPrimes.divisors, |X S R e| := by
      apply sum_le_sum
      intro e _
      split_ifs
      · rw [abs_mul]
        have hmu : |(μ (e/d) : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := e/d))
        simpa using mul_le_mul_of_nonneg_right hmu (abs_nonneg (X S R e))
      · simp
    _ = 1 := sum_abs_X S hR

end U8Literal.SmallProduct.TruncatedSelberg

end

end

section

-- Source: U8TwoDimensionalMain

noncomputable section

open Finset

open scoped BigOperators

namespace U8Literal.SmallProduct.TwoDimensional

open TruncatedSelberg

def rootCount (N d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, roots N p

def optimalWeight (N : ℕ) (hN : Even N) (Z R : ℝ) : ℕ → ℝ :=
  weight (model N hN Z) R

def mainMatrix (N : ℕ) (Z R : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ carrier Z R, ∑ f ∈ carrier Z R,
    w d * w f * rootCount N (Nat.lcm d f) / Nat.lcm d f

theorem density_eq (N : ℕ) {d : ℕ} (hd : Squarefree d) :
    density N d = rootCount N d / d := by
  rw [density, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero,
    Finset.prod_div_distrib]
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rfl

theorem rootCount_one_le (N d : ℕ) : 1 ≤ rootCount N d := by
  apply Finset.one_le_prod₀
  intro p _
  exact roots_le N p

theorem denominator_eq (N : ℕ) (hN : Even N) (Z R : ℝ) :
    G (model N hN Z) R = denominator N Z R := by
  apply sum_congr rfl
  intro d hd
  exact term_eq N hN Z (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

theorem optimalWeight_one (N : ℕ) (hN : Even N) (Z : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    optimalWeight N hN Z R 1 = 1 := weight_one _ hR

theorem optimalWeight_support (N : ℕ) (hN : Even N) (Z R : ℝ) {d : ℕ}
    (hd : optimalWeight N hN Z R d ≠ 0) :
    d ∣ (sievePrimes Z).prod id ∧ (d : ℝ) ≤ R := by
  have h := weight_support (model N hN Z) hd
  exact ⟨(Nat.mem_divisors.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩

theorem optimalWeight_abs_le (N : ℕ) (hN : Even N) (Z : ℝ) {R : ℝ}
    (hR : 1 ≤ R) (d : ℕ) : |optimalWeight N hN Z R d| ≤ d := by
  by_cases hw : optimalWeight N hN Z R d = 0
  · rw [hw, abs_zero]
    exact Nat.cast_nonneg d
  have hd := (optimalWeight_support N hN Z R hw).1
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (sievePrimes_prod_ne_zero Z) hd
  have hdp : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
  have hs := (primorial_squarefree Z).squarefree_of_dvd hd
  have hc := rootCount_one_le N d
  calc
    _ ≤ 1 / density N d := abs_weight_le_inv (model N hN Z) hR hd
    _ = (d : ℝ) / rootCount N d := by rw [density_eq N hs]; field_simp
    _ ≤ d := (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hc)).mpr (by nlinarith)

theorem mainMatrix_eq_mainSum (N : ℕ) (hN : Even N) (Z R : ℝ) :
    mainMatrix N Z R (optimalWeight N hN Z R) =
      (model N hN Z).mainSum (BoundingSieve.lambdaSquared (optimalWeight N hN Z R)) := by
  let S := model N hN Z
  let w := optimalWeight N hN Z R
  have hloc (d f : ℕ) (hd : d ∈ S.prodPrimes.divisors) (hf : f ∈ S.prodPrimes.divisors) :
      w d * w f * rootCount N (Nat.lcm d f) / Nat.lcm d f =
      S.nu d * w d * S.nu f * w f * (S.nu (Nat.gcd d f))⁻¹ := by
    have hl := Nat.lcm_dvd (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hf).1
    have hg := (Nat.gcd_dvd_left d f).trans (Nat.mem_divisors.mp hd).1
    rw [mul_div_assoc]
    rw [show rootCount N (Nat.lcm d f) / (Nat.lcm d f : ℝ) = S.nu (Nat.lcm d f) from
      (density_eq N (S.squarefree_of_dvd_prodPrimes hl)).symm] at ⊢
    rw [S.nu_mult.map_lcm (S.nu_ne_zero hg)]
    ring
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul]
  unfold mainMatrix carrier
  simp only [sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases hdR : (d : ℝ) ≤ R
  · rw [ite_eq_left hdR]
    apply sum_congr rfl
    intro f hf
    by_cases hfR : (f : ℝ) ≤ R
    · rw [ite_eq_left hfR]
      exact hloc d f hd hf
    · have hf0 : w f = 0 := weight_zero S (Or.inr (lt_of_not_ge hfR))
      simp [hfR, show optimalWeight N hN Z R f = 0 from hf0]
  · have hd0 : w d = 0 := weight_zero S (Or.inr (lt_of_not_ge hdR))
    simp [hdR, show optimalWeight N hN Z R d = 0 from hd0]

theorem mainMatrix_optimal (N : ℕ) (hN : Even N) (Z : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    mainMatrix N Z R (optimalWeight N hN Z R) = 1 / denominator N Z R := by
  rw [mainMatrix_eq_mainSum]
  change (model N hN Z).mainSum (BoundingSieve.lambdaSquared (weight (model N hN Z) R)) = _
  rw [main_eq _ hR, denominator_eq]

theorem carrier_eq_squarefree {Z R : ℝ} (hRZ : R < Z) :
    carrier Z R = (Finset.Icc 1 ⌊R⌋₊).filter Squarefree := by
  classical
  ext d
  simp only [carrier, mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd,_⟩,hdR⟩
    have hs := (primorial_squarefree Z).squarefree_of_dvd hd
    exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hs.ne_zero, Nat.le_floor hdR⟩,hs⟩
  · rintro ⟨⟨_,hdR⟩,hs⟩
    have hdR' : (d : ℝ) ≤ R := (Nat.le_floor_iff' hs.ne_zero).mp hdR
    have hsub : d.primeFactors ⊆ sievePrimes Z := by
      intro p hp
      have hpd : (p : ℝ) ≤ d := by
        exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero)
          (Nat.dvd_of_mem_primeFactors hp))
      exact mem_sievePrimes.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        hpd.trans_lt (hdR'.trans_lt hRZ)⟩
    refine ⟨⟨?_,sievePrimes_prod_ne_zero Z⟩,hdR'⟩
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

theorem power_cutoff_legal {N : ℕ} (hN : 1 < N) {β : ℝ}
    (hβ : 0 < β) (hβα : β < originalAlpha) :
    1 ≤ (N : ℝ)^β ∧ (N : ℝ)^β < (N : ℝ)^originalAlpha ∧
      (N : ℝ)^β < (N : ℝ)^(1/3 : ℝ) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  refine ⟨Real.one_le_rpow hN'.le hβ.le,
    Real.rpow_lt_rpow_of_exponent_lt hN' hβα, ?_⟩
  apply Real.rpow_lt_rpow_of_exponent_lt hN'
  exact hβα.trans (by norm_num [originalAlpha])

end U8Literal.SmallProduct.TwoDimensional

end

end

section

-- Source: Hf4QuadSharedCertificates

noncomputable section

namespace Hf4Quad.SharedCertificates

open Hf4Quad.CompactDag Hf4Quad.RationalModel

def c1 : Certificate := ⟨(1549193338483/400000000000),0,0,0,(1/2000000000000)⟩

theorem h1 (m h : ℝ) : c1.Valid (fun x => f1 (m+h*x)) := by
  convert radical using 1 <;> norm_num [Certificate.Valid,Certificate.cubic,c1,f1]

def c2 : Certificate := ⟨(184/105),0,0,0,0⟩

theorem h2 (m h : ℝ) : c2.Valid (fun x => f2 (m+h*x)) := by
  simpa [Certificate.Valid,Certificate.cubic,c2,f2] using constant ((184/105))

def c4 : Certificate := ⟨(32/35),0,0,0,0⟩

theorem h4 (m h : ℝ) : c4.Valid (fun x => f4 (m+h*x)) := by
  simpa [Certificate.Valid,Certificate.cubic,c4,f4] using constant ((32/35))

end Hf4Quad.SharedCertificates

end

end
