import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPOuter050
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPSwitchDispIntegral
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispS1Final
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

section PsLibPFourier049Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Fourier049
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of FourierKernel, FourierIntegral.
section SourceFourierKernel

/-! The physical and Fourier variables for the fixed-residue Poisson kernel.
The separation follows DistributionSwitch DispAtoms and DispIntegral (Apache-2.0). -/

open Finset MeasureTheory SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus columnDensity transformWindow poisson_kernel_separate)

def columnScale (Q R S : ℕ) (a : DispLabel) : ℝ :=
  ((a.q:ℝ)/Q) * ((a.r₁:ℝ)/R) * ((a.r₂:ℝ)/R) * ((a.s₂:ℝ)/S)

def atomSet (N Q R S : ℕ) (freq : Finset ℤ) : Finset (DispLabel × ℕ × ℤ) :=
  (DispLabel.window N Q R S ×ˢ (Icc S (2*S) ×ˢ freq)).filter
    (fun v => v.1.b.Coprime v.1.c ∧ v.2.1.Coprime v.1.c)

lemma mem_atomSet {N Q R S : ℕ} {freq : Finset ℤ} {a : DispLabel} {s₁ : ℕ} {h : ℤ} :
    (a,s₁,h) ∈ atomSet N Q R S freq ↔
      a ∈ DispLabel.window N Q R S ∧ s₁ ∈ Icc S (2*S) ∧ h ∈ freq ∧
      a.b.Coprime a.c ∧ s₁.Coprime a.c := by
  simp [atomSet,and_assoc]

lemma modulus_scale {Q R S : ℕ} {a : DispLabel} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (s₁ : ℕ) : localModulus a s₁ / baseModulus Q R S =
      columnScale Q R S a * ((s₁:ℝ)/S) := by
  unfold localModulus baseModulus columnScale
  have hQ' : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hS' : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp [hQ',hR',hS']

lemma dyad_ratio {A a : ℕ} (hA : 0 < A) (ha : a ∈ Icc A (2*A)) :
    1 ≤ (a:ℝ)/A ∧ (a:ℝ)/A ≤ 2 := by
  have h : (0:ℝ) < A := by exact_mod_cast hA
  exact ⟨(le_div_iff₀ h).mpr (by simpa using (show (A:ℝ) ≤ a by exact_mod_cast (mem_Icc.mp ha).1)),
    (div_le_iff₀ h).mpr (by exact_mod_cast (mem_Icc.mp ha).2)⟩

lemma columnScale_bounds {N Q R S : ℕ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S) :
    (1/2:ℝ) ≤ columnScale Q R S a ∧ columnScale Q R S a ≤ 24 := by
  obtain ⟨hq,_,_,hr₁,hr₂,hs₂,_⟩ := DispLabel.mem_window.mp ha
  have hql : (1/2:ℝ) ≤ (a.q:ℝ)/Q := by
    apply (le_div_iff₀ (show (0:ℝ) < Q by exact_mod_cast hQ)).mpr
    have h : (Q:ℝ) ≤ 2*a.q := by exact_mod_cast (show Q ≤ 2*a.q by have hh := (mem_Icc.mp hq).1; omega)
    linarith only [h]
  have hqh : (a.q:ℝ)/Q ≤ 3 := by
    apply (div_le_iff₀ (show (0:ℝ) < Q by exact_mod_cast hQ)).mpr
    exact_mod_cast (show a.q ≤ 3*Q by have hh := (mem_Icc.mp hq).2; omega)
  have hr₁' := dyad_ratio hR hr₁
  have hr₂' := dyad_ratio hR hr₂
  have hs₂' := dyad_ratio hS hs₂
  constructor
  · unfold columnScale
    calc _ = (1/2:ℝ)*1*1*1 := by ring
         _ ≤ _ := by gcongr <;> first | exact hr₁'.1 | exact hr₂'.1 | exact hs₂'.1
  · unfold columnScale
    calc _ ≤ (3:ℝ)*2*2*2 := by gcongr <;> first | exact hr₁'.2 | exact hr₂'.2 | exact hs₂'.2
         _ = _ := by norm_num

theorem local_atom_separation {M N Q R S : ℕ}
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) {a : DispLabel} {s : ℕ}
    (ha : a ∈ DispLabel.window N Q R S) (hs : s ∈ Icc S (2*S)) (h : ℤ) :
    poissonCell M a s h = (1/(baseModulus Q R S:ℂ)) *
      ∫ u in transformWindow, ∫ v : ℝ,
        (columnDensity (u*columnScale Q R S a) 0 v *
          eC (v*((s:ℝ)/S))) * eC (-(h:ℝ)*M*u/baseModulus Q R S) := by
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  obtain ⟨hA,hB⟩ := columnScale_bounds hQ hR hS ha
  obtain ⟨hs₁,hs₂⟩ := dyad_ratio hS hs
  have hScale := modulus_scale hQ hR hS s (a := a)
  have hA' : (1/2:ℝ) ≤ localModulus a s / baseModulus Q R S := by
    rw [hScale]
    calc _ = (1/2:ℝ)*1 := by ring
         _ ≤ _ := by gcongr
  have hB' : localModulus a s / baseModulus Q R S ≤ 48 := by
    rw [hScale]
    calc _ ≤ (24:ℝ)*2 := by gcongr
         _ = _ := by norm_num
  have hd : 0 < localModulus a s :=
    (div_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hA')).elim And.left
      (fun hz => False.elim ((not_lt_of_ge hd₀.le) hz.2))
  have hp := poisson_kernel_separate hd hd₀ ((by norm_num : (0:ℝ)<1/2).trans_le hA)
    hScale hA' hB' (le_refl (0:ℝ)) (by norm_num) h (M := (M:ℝ))
  simpa only [poissonCell,transformWindow,zero_mul,eC_zero,mul_one] using hp

end
end Pascal.Outer

end SourceFourierKernel

section SourceFourierIntegral

/- The Fourier separation adapts DistributionSwitch DispIntegral (Apache-2.0). -/

open Finset MeasureTheory SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus columnDensity transformWindow bumpFourier_affine columnDensity_integrable)

def separated (a₀ N Q R S : ℕ) (freq : Finset ℤ) (w : DispLabel → ℂ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) : ℂ :=
  ∑ a ∈ DispLabel.window N Q R S, w a * shiftInner a₀ S freq v g a.f a.b a.c

private lemma sum_atoms {A : Type*} [AddCommMonoid A] (N Q R S : ℕ)
    (freq : Finset ℤ) (F : DispLabel → ℕ → ℤ → A) :
    (∑ p ∈ atomSet N Q R S freq, F p.1 p.2.1 p.2.2) =
      ∑ a ∈ DispLabel.window N Q R S, if a.b.Coprime a.c then
        ∑ s ∈ Icc S (2*S), if s.Coprime a.c then ∑ h ∈ freq,F a s h else 0
      else 0 := by
  simp only [atomSet,sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc]
      exact sum_congr rfl (fun _ _ => ite_eq_left (show a.b.Coprime a.c ∧ s.Coprime a.c from ⟨hb,hc⟩))
    · rw [ite_eq_right hc]
      exact sum_eq_zero (fun _ _ => ite_eq_right (show ¬ (a.b.Coprime a.c ∧ s.Coprime a.c) from fun h => hc h.2))
  · rw [ite_eq_right hb]
    exact sum_eq_zero (fun s _ => sum_eq_zero (fun _ _ => ite_eq_right
      (show ¬ (a.b.Coprime a.c ∧ s.Coprime a.c) from fun h => hb h.1)))

def atomWeight (a₀ N : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) : ℂ :=
  origWeight N γ ρ σ F a * σ s * cut h * phaseInv (a.b*s) a.c ((a₀:ℤ)*h*a.f)

def atomFourier (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) (u v : ℝ) : ℂ :=
  atomWeight a₀ N γ ρ σ F cut a s h *
    (columnDensity (u*columnScale Q R S a) 0 v * eC (v*((s:ℝ)/S))) *
    eC (-(h:ℝ)*M*u/baseModulus Q R S)

private lemma wordRaw_eq_atoms (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    wordRaw a₀ M N Q R S γ ρ σ F freq cut =
      ∑ p ∈ atomSet N Q R S freq, atomWeight a₀ N γ ρ σ F cut p.1 p.2.1 p.2.2 *
        poissonCell M p.1 p.2.1 p.2.2 := by
  rw [sum_atoms N Q R S freq (fun a s h => atomWeight a₀ N γ ρ σ F cut a s h * poissonCell M a s h),
    wordRaw]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb,ite_eq_left hb,mul_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      unfold atomWeight
      ring
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  · simp [hb]

private lemma integral_atomFourier_inner
    (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) {u : ℝ} (ha : 0 < u*columnScale Q R S a) :
    (∫ v : ℝ,atomFourier a₀ M N Q R S γ ρ σ F cut a s h u v) =
      atomWeight a₀ N γ ρ σ F cut a s h *
        bumpC ((u*columnScale Q R S a)*((s:ℝ)/S)) *
        eC (-(h:ℝ)*M*u/baseModulus Q R S) := by
  unfold atomFourier
  rw [integral_mul_const, integral_const_mul, ← bumpFourier_affine ha, add_zero]

private lemma atomFourier_integrable
    (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) {u : ℝ} (ha : 0 < u*columnScale Q R S a) :
    Integrable (fun v : ℝ => atomFourier a₀ M N Q R S γ ρ σ F cut a s h u v) :=
  ((columnDensity_integrable ha).const_mul _).mul_const _

def transformed (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) : ℂ :=
  separated a₀ N Q R S freq
    (fun a => origWeight N γ ρ σ F a *
      columnDensity (u*columnScale Q R S a) 0 v)
    (fun s => σ s * eC (v*((s:ℝ)/S)))
    (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S))

private lemma transformed_eq_atoms (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) :
    transformed a₀ M N Q R S γ ρ σ F freq cut u v =
      ∑ p ∈ atomSet N Q R S freq,
        atomFourier a₀ M N Q R S γ ρ σ F cut p.1 p.2.1 p.2.2 u v := by
  rw [sum_atoms N Q R S freq (fun a s h => atomFourier a₀ M N Q R S γ ρ σ F cut a s h u v),
    transformed,separated]
  apply sum_congr rfl
  intro a ha
  by_cases hz : origWeight N γ ρ σ F a = 0
  · simp [atomFourier,atomWeight,hz]
  have hodd := odd_of_origWeight hz
  by_cases hb : a.b.Coprime a.c
  · rw [shiftInner,ite_eq_left ⟨hodd.1,hodd.2,hb⟩,ite_eq_left hb,mul_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      unfold atomFourier atomWeight
      ring
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  · simp [shiftInner,hb]

 
theorem wordRaw_eq_transformed (a₀ : ℕ) (M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ)
    (freq : Finset ℤ) (cut : ℤ → ℂ)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) :
    wordRaw a₀ M N Q R S γ ρ σ F freq cut =
      (1/(baseModulus Q R S:ℂ)) * ∫ u in transformWindow, ∫ v : ℝ,
        transformed a₀ M N Q R S γ ρ σ F freq cut u v := by
  classical
  let A := atomSet N Q R S freq
  let atom (p : DispLabel × ℕ × ℤ) := atomFourier a₀ M N Q R S γ ρ σ F cut p.1 p.2.1 p.2.2
  have hsc (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      0 < u*columnScale Q R S p.1 := by
    have ha := (mem_atomSet.mp hp).1
    exact mul_pos ((by norm_num : (0:ℝ) < 1/200).trans_le hu.1)
      ((by norm_num : (0:ℝ) < 1/2).trans_le (columnScale_bounds hQ hR hS ha).1)
  have hi (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      Integrable (atom p u) :=
    atomFourier_integrable a₀ M N Q R S γ ρ σ F cut p.1 p.2.1 p.2.2 (hsc p hp u hu)
  have ho (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) :
      IntegrableOn (fun u => ∫ v : ℝ, atom p u v) transformWindow := by
    let G (u : ℝ) := atomWeight a₀ N γ ρ σ F cut p.1 p.2.1 p.2.2 *
        bumpC ((u*columnScale Q R S p.1)*((p.2.1:ℝ)/S)) *
        eC (-(p.2.2:ℝ)*M*u/baseModulus Q R S)
    have hc : Continuous G := by
      unfold G eC
      have hb : Continuous bumpC := bumpC_contDiff.continuous
      fun_prop
    exact hc.integrableOn_Icc.congr_fun (fun u hu =>
      (integral_atomFourier_inner a₀ M N Q R S γ ρ σ F cut p.1 p.2.1 p.2.2 (hsc p hp u hu)).symm)
      measurableSet_Icc
  have hsum :
      (∫ u in transformWindow, ∫ v : ℝ, transformed a₀ M N Q R S γ ρ σ F freq cut u v) =
        ∑ p ∈ A, ∫ u in transformWindow, ∫ v : ℝ, atom p u v := by
    calc
      _ = ∫ u in transformWindow, ∑ p ∈ A, ∫ v : ℝ, atom p u v := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        simp only [transformed_eq_atoms]
        exact integral_finsetSum _ (fun p hp => hi p hp u hu)
      _ = _ := integral_finsetSum _ ho
  rw [wordRaw_eq_atoms,hsum,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hs,_⟩ := mem_atomSet.mp hp
  rw [local_atom_separation hQ hR hS ha hs]
  simp only [atom,atomFourier, mul_assoc, integral_const_mul]
  ring

end
end Pascal.Outer

end SourceFourierIntegral

end PsLibPFourier049Scope

section PsLibPFourier051Scope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Fourier051
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of FourierBound, FourierBand, FourierCut, FourierPower, FourierScale.
section SourceFourierBound

/- The Fourier separation adapts DistributionSwitch DispWFour and DispWFourBridge (Apache-2.0). -/

open Finset MeasureTheory SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus columnDensity columnDensity_decay densityMajorant transformWindow)

private theorem separated_norm_sq_le {a₀ N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (freq : Finset ℤ) (w : DispLabel → ℂ) (v : ℕ → ℂ) (g : ℤ → ℂ) {A : ℝ}
    (hw : ∀ a ∈ DispLabel.window N Q R S, ‖w a‖ ≤ A)
    (hdiv : ∀ k ∈ DispLabel.keyWindow N Q R S,
      k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    ‖separated a₀ N Q R S freq w v g‖^2 ≤
      (96*(N:ℝ)^2*R^2*S) * A^2 * (K:ℝ)^3 * shiftFour a₀ N Q R S freq v g :=
  DispLabel.norm_sum_square_le hN hR hS w
    (fun k => shiftInner a₀ S freq v g k.1 k.2.1 k.2.2) hw hdiv

private lemma majorant_integrable : Integrable densityMajorant := by
  have hh := integrable_inv_one_add_sq
  refine hh.mono' (by unfold densityMajorant; fun_prop) ?_
  filter_upwards with v
  have h : 1+v^2 ≤ (1+|v|)^2 := by
    nlinarith only [sq_abs v, abs_nonneg v]
  have h' := inv_anti₀ (show 0 < 1+v^2 by positivity) h
  simpa [densityMajorant, Real.norm_of_nonneg (show 0 ≤ ((1+|v|)^2)⁻¹ by positivity)] using h'

private lemma transformed_norm_le {a₀ : ℕ} {M N Q R S K : ℕ}
    {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E C : ℝ}
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 0 ≤ D) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hweight : ∀ a ∈ DispLabel.window N Q R S, ‖origWeight N γ ρ σ F a‖ ≤ D)
    (hdiv : ∀ k ∈ DispLabel.keyWindow N Q R S,
      k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K)
    {u v : ℝ} (hden : ∀ a ∈ DispLabel.window N Q R S,
      ‖columnDensity (u*columnScale Q R S a) 0 v‖ ≤ C*densityMajorant v)
    (hw : shiftFour a₀ N Q R S freq (fun s => σ s * eC (v*((s:ℝ)/S)))
      (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) ≤ E) :
    ‖transformed a₀ M N Q R S γ ρ σ F freq cut u v‖ ≤
      (Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)*D*C)*densityMajorant v := by
  have hden₀ : 0 ≤ densityMajorant v := by unfold densityMajorant; positivity
  have h := separated_norm_sq_le (a₀:=a₀) hN hR hS freq
    (fun a => origWeight N γ ρ σ F a * columnDensity (u*columnScale Q R S a) 0 v)
    (fun s => σ s * eC (v*((s:ℝ)/S)))
    (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S))
    (A := D*(C*densityMajorant v))
    (fun a ha => by
      rw [norm_mul]
      exact mul_le_mul (hweight a ha) (hden a ha) (norm_nonneg _) (by positivity))
    hdiv
  have hle := h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold transformed
  convert hle using 1
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

 
theorem wordRaw_norm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a₀ : ℕ} {M N Q R S K : ℕ}
      {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E : ℝ},
      1 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ a ∈ DispLabel.window N Q R S, ‖origWeight N γ ρ σ F a‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        shiftFour a₀ N Q R S freq (fun s => σ s * eC (v*((s:ℝ)/S)))
          (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) ≤ E) →
      ‖wordRaw a₀ M N Q R S γ ρ σ F freq cut‖ ≤
        (C*D/baseModulus Q R S) * Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,hdec⟩ := columnDensity_decay (A := 1/400) (B := 144) (by norm_num) (by norm_num)
  let J := ∫ v : ℝ, densityMajorant v
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold densityMajorant; positivity
  refine ⟨6*C*(1+J),by positivity,?_⟩
  intro a₀ M N Q R S K γ ρ σ F freq cut D E hN hQ hR hS hD hE hweight hdiv hw
  let G : ℝ := Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)*D*C
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hi (u : ℝ) (hu : u ∈ transformWindow) : ‖∫ v : ℝ,
      transformed a₀ M N Q R S γ ρ σ F freq cut u v‖ ≤ G*J := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (majorant_integrable.const_mul G) ?_
    filter_upwards with v
    refine transformed_norm_le hN hR hS hD hE hC.le hweight hdiv ?_ (hw u hu v)
    intro a ha
    obtain ⟨hlo,hhi⟩ := columnScale_bounds hQ hR hS ha
    have hlo' : (1/400:ℝ) ≤ u*columnScale Q R S a := by
      exact (show (1/400:ℝ) = (1/200)*(1/2) by norm_num).trans_le
        (mul_le_mul hu.1 hlo (by norm_num) (by linarith [hu.1]))
    have hhi' : u*columnScale Q R S a ≤ 144 := by
      exact (mul_le_mul hu.2 hhi (by linarith) (by norm_num)).trans_eq (by norm_num)
    simpa only [densityMajorant,div_eq_mul_inv] using hdec hlo' hhi' 0 v
  have ho : ‖∫ u in transformWindow, ∫ v : ℝ, transformed a₀ M N Q R S γ ρ σ F freq cut u v‖ ≤
      (G*J)*(6-1/200) := by
    have hfinite : volume transformWindow < ⊤ := by
      unfold transformWindow
      rw [Real.volume_Icc]
      simp
    have hBound := norm_setIntegral_le_of_norm_le_const_ae'
      (f := fun u => ∫ v : ℝ, transformed a₀ M N Q R S γ ρ σ F freq cut u v)
      hfinite (Filter.Eventually.of_forall hi)
    simpa only [transformWindow, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : 0 ≤ (6:ℝ)-1/200)] using hBound
  rw [wordRaw_eq_transformed a₀ M N Q R S γ ρ σ F freq cut hQ hR hS,norm_mul]
  have hinv : ‖1/(baseModulus Q R S:ℂ)‖ = 1/baseModulus Q R S := by
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd₀.le]
  rw [hinv]
  refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans ?_
  calc
    _ ≤ (1/baseModulus Q R S)*(G*(1+J)*6) := by gcongr <;> linarith
    _ = _ := by unfold G; ring

end
end Pascal.Outer

end SourceFourierBound

section SourceFourierBand

/- The Fourier separation adapts DistributionSwitch DispFreqSum and DispWFourPower (Apache-2.0). -/

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus transformWindow positiveFreq positiveFreqWeight negFreq freqCut
  freqCut_even freq_partition freq_partition_disjoint phaseInv_neg)

private lemma conj_eC (x : ℝ) : conj (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

lemma shiftInner_negative (a₀ S H : ℕ) (σ : ℕ → ℂ) (ω : ℝ) (f b c : ℕ) :
    shiftInner a₀ S (negFreq H) σ (fun h => freqCut H h * eC ((h:ℝ)*ω)) f b c =
      conj (shiftInner a₀ S (positiveFreq H) (fun s => conj (σ s)) (positiveFreqWeight H ω) f b c) := by
  classical
  unfold shiftInner
  by_cases hc : Odd b ∧ Odd c ∧ b.Coprime c
  · rw [ite_eq_left hc, ite_eq_left hc, map_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hsc : s.Coprime c
    · rw [ite_eq_left hsc, ite_eq_left hsc,map_mul,starRingEnd_self_apply,map_sum]
      congr 1
      rw [negFreq,sum_image]
      · apply sum_congr rfl
        intro h hh
        dsimp only [positiveFreqWeight]
        rw [freqCut_even,Int.cast_neg,neg_mul,← conj_eC,
          show (a₀:ℤ)*(-h)*f = -((a₀:ℤ)*h*f) by ring,phaseInv_neg]
        simp [freqCut,map_mul]
      · intro x hx y hy h
        exact neg_injective h
    · simp [hsc]
  · simp [hc]

lemma shiftFour_negative (a₀ N Q R S H : ℕ) (σ : ℕ → ℂ) (ω : ℝ) :
    shiftFour a₀ N Q R S (negFreq H) σ (fun h => freqCut H h * eC ((h:ℝ)*ω)) =
      shiftFour a₀ N Q R S (positiveFreq H) (fun s => conj (σ s)) (positiveFreqWeight H ω) := by
  simp only [shiftFour,shiftInner_negative,RCLike.norm_conj]

lemma wordRaw_frequency_split (a₀ M N Q R S H : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (cut : ℤ → ℂ) :
    wordRaw a₀ M N Q R S γ ρ σ F (freqs (2*H)) cut =
      wordRaw a₀ M N Q R S γ ρ σ F (positiveFreq H) cut +
      wordRaw a₀ M N Q R S γ ρ σ F (negFreq H) cut := by
  rw [freq_partition,wordRaw,wordRaw,wordRaw,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · simp only [ite_eq_left hb,← mul_add,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · simp only [ite_eq_left hc,sum_union (freq_partition_disjoint H),mul_add]
    · simp only [ite_eq_right hc,zero_add]
  · simp only [ite_eq_right hb,zero_add]

 
theorem oneBand_wordRaw_norm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a₀ M N Q R S H K : ℕ} {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ} {D E : ℝ},
      1 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ a ∈ DispLabel.window N Q R S, ‖origWeight N γ ρ σ F a‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        shiftFour a₀ N Q R S (positiveFreq H) (fun s => σ s * eC (v*((s:ℝ)/S)))
          (positiveFreqWeight H (-M*u/baseModulus Q R S)) ≤ E ∧
        shiftFour a₀ N Q R S (positiveFreq H) (fun s => conj (σ s * eC (v*((s:ℝ)/S))))
          (positiveFreqWeight H (-M*u/baseModulus Q R S)) ≤ E) →
      ‖wordRaw a₀ M N Q R S γ ρ σ F (freqs (2*H)) (freqCut H)‖ ≤
        (C*D/baseModulus Q R S) * Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,h⟩ := wordRaw_norm_le
  refine ⟨2*C,by positivity,?_⟩
  intro a₀ M N Q R S H K γ ρ σ F D E hN hQ hR hS hD hE hweight hdiv hw
  have hpositive := h (a₀:=a₀) (freq:=positiveFreq H) (cut:=freqCut H) (E:=E)
    hN hQ hR hS hD hE hweight hdiv (fun u hu v => by
      have he : (fun h : ℤ => freqCut H h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) =
          positiveFreqWeight H (-M*u/baseModulus Q R S) := by
        funext h
        unfold freqCut positiveFreqWeight
        congr 2
        ring
      rw [he]
      exact (hw u hu v).1)
  have hnegative := h (a₀:=a₀) (M:=M) (freq:=negFreq H) (cut:=freqCut H) (E:=E)
    hN hQ hR hS hD hE hweight hdiv (fun u hu v => by
      simp only [show ∀ (h:ℤ), -(h:ℝ)*M*u/baseModulus Q R S =
        (h:ℝ)*(-M*u/baseModulus Q R S) from fun _ => by ring,shiftFour_negative]
      exact (hw u hu v).2)
  rw [wordRaw_frequency_split]
  exact (norm_add_le _ _).trans ((add_le_add hpositive hnegative).trans_eq (by ring))

end
end Pascal.Outer

end SourceFourierBand

section SourceFourierCut

/- The Fourier separation adapts DistributionSwitch DispFreqPartition (Apache-2.0). -/

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (cutoffWeight freqCut freqs_subset freq_abs_gt dyadPhi_zero_large cutoffWeight_eq_sum)

lemma wordRaw_cutoff_sum (a₀ M N Q R S : ℕ) (γ ρ σ : ℕ → ℂ) (F : ℕ → ℝ) (j : ℕ) :
    wordRaw a₀ M N Q R S γ ρ σ F (freqs (2*(2^j))) (cutoffWeight (2^j)) =
      ∑ k ∈ range (j+1), wordRaw a₀ M N Q R S γ ρ σ F (freqs (2*(2^k))) (freqCut (2^k)) := by
  simp only [wordRaw]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb]
    simp only [ite_eq_left hb, ← mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc]
      simp only [ite_eq_left hc, ← mul_sum]
      congr 1
      have he (k : ℕ) (hk : k ∈ range (j+1)) :
          ∑ h ∈ freqs (2*(2^k)), freqCut (2^k) h * poissonCell M a s h *
              phaseInv (a.b*s) a.c ((a₀:ℤ)*h*a.f) =
            ∑ h ∈ freqs (2*(2^j)), freqCut (2^k) h * poissonCell M a s h *
              phaseInv (a.b*s) a.c ((a₀:ℤ)*h*a.f) := by
        apply sum_subset (freqs_subset (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_lt_succ (mem_range.mp hk)))))
        intro h hh hn
        have h' := freq_abs_gt (mem_erase.mp hh).1 hn
        have hp : (0:ℝ) < (2^k : ℕ) := by positivity
        have hh' : (2:ℝ) ≤ |(h:ℝ)/(2^k:ℕ)| := by
          rw [abs_div,abs_of_pos hp]
          apply (le_div_iff₀ hp).mpr
          exact_mod_cast h'.le
        exact mul_eq_zero_of_left (mul_eq_zero_of_left (congrArg Complex.ofReal (dyadPhi_zero_large hh')) _) _
      rw [sum_congr rfl he]
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      rw [cutoffWeight_eq_sum j (mem_erase.mp hh).1]
      simp only [sum_mul]
    · simp only [ite_eq_right hc,sum_const_zero]
  · simp only [ite_eq_right hb,sum_const_zero]

end
end Pascal.Outer

end SourceFourierCut

section SourceFourierPower

open Finset SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus transformWindow positiveFreq positiveFreqWeight cutoffWeight freqCut)

private theorem band_absorb {N Q R S K : ℕ} {x μ W C D Z : ℝ}
    (hx : 0 < x) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hK : 1 ≤ K) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z) :
    (C*D/baseModulus Q R S) *
      Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*(W*Z^2*(N:ℝ)^2*R^2*S^3*x^(-(μ/10)))) ≤
    C*Real.sqrt (96*W)*D*Z*(K:ℝ)^2*((N:ℝ)^2/Q)*x^(-(μ/20)) := by
  let v := x^(-(μ/20))
  let T := (N:ℝ)^2*R^2*S^2
  have hv : 0 ≤ v := by unfold v; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hv₂ : v^2 = x^(-(μ/10)) := by
    unfold v
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    norm_num
    ring
  rw [← hv₂]
  have he : (96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*(W*Z^2*(N:ℝ)^2*R^2*S^3*v^2) =
      (96*W)*(T^2*((K:ℝ)^2*(K:ℝ))*Z^2)*v^2 := by unfold T; ring
  rw [he, Real.sqrt_mul (by positivity : 0 ≤ (96:ℝ)*W*(T^2*((K:ℝ)^2*(K:ℝ))*Z^2)),
    Real.sqrt_mul (by positivity : 0 ≤ (96:ℝ)*W),
    Real.sqrt_mul (by positivity : 0 ≤ T^2*((K:ℝ)^2*(K:ℝ))),
    Real.sqrt_mul (by positivity : 0 ≤ T^2),Real.sqrt_mul (by positivity : 0 ≤ (K:ℝ)^2),
    Real.sqrt_sq hT,Real.sqrt_sq (Nat.cast_nonneg K),Real.sqrt_sq hZ,Real.sqrt_sq hv]
  have hsq : Real.sqrt (K:ℝ) ≤ K := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) K)]⟩
  have hp : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  calc
    _ ≤ C*D/baseModulus Q R S*(Real.sqrt (96*W)*(T*((K:ℝ)*K)*Z)*v) := by gcongr
    _ = _ := by unfold T baseModulus v; field_simp

 
theorem wordRaw_cut_power :
    ∃ C : ℝ, 0 < C ∧
    ∀ {a M N Q R S K j : ℕ} {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ} {x μ W D Z : ℝ},
    0 < x → 1 ≤ N → 0 < Q → 0 < R → 0 < S → 1 ≤ K → 0 ≤ W → 0 ≤ D → 0 ≤ Z →
    (∀ l ∈ DispLabel.window N Q R S, ‖origWeight N γ ρ σ F l‖ ≤ D) →
    (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
    (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ Z) →
    (∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) →
    (∀ k ≤ j, ∀ u ∈ transformWindow, ∀ v : ℕ → ℂ,
      (∀ s ∈ Icc S (2*S), ‖v s‖ ≤ Z) → (∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) →
      shiftFour a N Q R S (positiveFreq (2^k)) v
        (positiveFreqWeight (2^k) (-M*u/baseModulus Q R S)) ≤
          W*Z^2*(N:ℝ)^2*R^2*S^3*x^(-(μ/10))) →
    ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*2^j)) (cutoffWeight (2^j))‖ ≤
      (j+1:ℕ)*C*Real.sqrt (96*W)*D*Z*(K:ℝ)^2*((N:ℝ)^2/Q)*x^(-(μ/20)) := by
  obtain ⟨C,hC,hband⟩ := oneBand_wordRaw_norm_le
  refine ⟨C,hC,?_⟩
  intro a M N Q R S K j γ ρ σ F x μ W D Z hx hN hQ hR hS hK hW hD hZ hweight hdiv hσ hσo hfour
  let E := W*Z^2*(N:ℝ)^2*R^2*S^3*x^(-(μ/10))
  have hE : 0 ≤ E := by unfold E; positivity
  rw [wordRaw_cutoff_sum]
  let B := C*Real.sqrt (96*W)*D*Z*(K:ℝ)^2*((N:ℝ)^2/Q)*x^(-(μ/20))
  have hB (k : ℕ) (hk : k ∈ range (j+1)) :
      ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*2^k)) (freqCut (2^k))‖ ≤ B := by
    refine (hband (H:=2^k) (E:=E) hN hQ hR hS hD hE hweight hdiv ?_).trans
      (band_absorb hx hQ hR hS hK hW hC.le hD hZ)
    intro u hu v
    let σ' (s : ℕ) := σ s * eC (v*((s:ℝ)/S))
    have hs (s : ℕ) (hs : s ∈ Icc S (2*S)) : ‖σ' s‖ ≤ Z := by
      simpa only [σ',norm_mul,norm_eC,mul_one] using hσ s hs
    have ho (s : ℕ) (hs : s ∈ Icc S (2*S)) (hn : σ' s ≠ 0) : Odd s :=
      hσo s hs (fun hz => hn (by simp [σ',hz]))
    have hb := hfour k (Nat.le_of_lt_succ (mem_range.mp hk)) u hu
    exact ⟨hb σ' hs ho,hb (fun s => conj (σ' s))
      (fun s hs' => by simpa only [RCLike.norm_conj] using hs s hs')
      (fun s hs' hn => ho s hs' (fun hz => hn (by rw [hz,map_zero])))⟩
  refine (norm_sum_le _ _).trans ((sum_le_sum hB).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_range]
  unfold B
  ring

end
end Pascal.Outer

end SourceFourierPower

section SourceFourierScale

open Filter Finset Real TwinSwitch.Disp TwinSwitch.ETwo SwitchSqrt
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus transformWindow cutoffWeight)

private theorem tau_cap (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ X^10 → (n.divisors.card:ℝ)^B ≤ (X:ℝ)^ε := by
  have hm : 0 < 5000*ε := by positivity
  have hd : 0 < ε/2 := by positivity
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_divisor_power_divK (j:=B) hm hm),
    (tendsto_rpow_atTop hd).comp ht |>.eventually_ge_atTop (2:ℝ)] with X hX hD hP
  intro n hn
  change 2 ≤ (X:ℝ)^(ε/2) at hP
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have he : dispDelta (5000*ε) (5000*ε) = ε/2 := by simp [dispDelta]; ring
  have hcap := hD n (by exact_mod_cast hn)
  unfold dispK at hcap
  rw [he] at hcap
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (X:ℝ)^(ε/2) by positivity)
  calc
    _ ≤ (⌈(X:ℝ)^(ε/2)⌉₊ : ℝ) := by exact_mod_cast hcap
    _ ≤ 2*(X:ℝ)^(ε/2) := by linarith
    _ ≤ (X:ℝ)^(ε/2)*(X:ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [← rpow_add hx]; congr 1; ring

private theorem dyadic_index_cap {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (X:ℝ)^8 → (j+1:ℕ) ≤ (X:ℝ)^ε := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let A : ℝ := 8/log 2 + 1
  filter_upwards [hlog.eventually_ge_atTop A,log_le_power 2 ε hε] with X hA hpow
  change A ≤ log X at hA
  have h₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hA₁ : 1 ≤ A := by unfold A; linarith [show 0 ≤ 8/log (2:ℝ) by positivity]
  rw [Real.rpow_ofNat] at hpow
  intro j hj
  have hh := log_le_log (show 0 < (2:ℝ)^j by positivity) hj
  rw [Real.log_pow,Real.log_pow] at hh
  have hj' : (j:ℝ) ≤ 8*log X/log 2 := (le_div_iff₀ h₂).mpr hh
  calc
    _ = (j:ℝ)+1 := by push_cast; rfl
    _ ≤ A*log X := by
      have he : 8*log X/log 2 = 8/log 2*log X := by ring
      have hl := hA₁.trans hA
      dsimp [A]
      nlinarith only [hj',hl,he]
    _ ≤ (log X)^2 := by
      have h₀ : 0 ≤ log X := by linarith [hA₁.trans hA]
      nlinarith only [mul_le_mul_of_nonneg_right hA h₀]
    _ ≤ _ := hpow

private theorem q_le_x {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 2 ≤ X)
    (g : Scales η P X M N Q R S) : Q ≤ X := by
  have hN := (Nat.le_mul_of_pos_left N g.Mpos).trans g.product
  have hl := log_pos (show (1:ℝ) < X by exact_mod_cast (show 1 < X by omega))
  have h₁ := log_le_log (Nat.cast_pos.mpr g.Npos : (0:ℝ) < N) (Nat.cast_le.mpr hN)
  have he := (div_le_one hl).mpr h₁
  exact Nat.cast_le.mp (g.Qle.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
      (show log (N:ℝ)/log (X:ℝ)-η/4 ≤ 1 by linarith)))

private theorem dyadic_frequency_poly {η : ℝ} {P X M N Q R S j : ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/10000) (hX : 2 ≤ X) (g : Scales η P X M N Q R S)
    (hf : ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M) :
    (2:ℝ)^j ≤ (X:ℝ)^8 := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hn : 1 ≤ (X:ℝ) := by linarith
  have hM : (1:ℝ) ≤ M := by exact_mod_cast g.Mpos
  have hR : (R:ℝ) ≤ X := by exact_mod_cast
    (show R ≤ X from (Nat.le_mul_of_pos_right R g.Spos).trans (by have := g.bulk; omega))
  have hS : (S:ℝ) ≤ X := by exact_mod_cast
    (show S ≤ X from (Nat.le_mul_of_pos_left S g.Rpos).trans (by have := g.bulk; omega))
  have hQ : (Q:ℝ) ≤ X := Nat.cast_le.mpr (q_le_x hη hX g)
  have hY : dispY X (η/100) ≤ (X:ℝ) := by
    unfold dispY
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn (show (η/100)/100 ≤ 1 by linarith)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hf
  calc
    _ ≤ 2*dispY X (η/100)*baseModulus Q R S/M := hf
    _ ≤ 2*(X:ℝ)*((X:ℝ)*(X:ℝ)^2*(X:ℝ)^2) := by
      unfold baseModulus
      have hu : 0 ≤ 2*dispY X (η/100)*((Q:ℝ)*R^2*S^2) := by unfold dispY; positivity
      exact (div_le_self hu hM).trans (by gcongr)
    _ ≤ (X:ℝ)*(X:ℝ)*((X:ℝ)*(X:ℝ)^2*(X:ℝ)^2) := by gcongr
    _ ≤ _ := by
      rw [show (X:ℝ)*(X:ℝ)*((X:ℝ)*(X:ℝ)^2*(X:ℝ)^2) = (X:ℝ)^7 by ring]
      exact pow_le_pow_right₀ hn (by decide)

private theorem weight_cap {X N Q R S K : ℕ} {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    {ε : ℝ} (hX : 2 ≤ X) (hN : N ≤ X) (hf : ShortWeight X N K F)
    (hτ : ∀ n : ℕ, n ≤ X^10 → (n.divisors.card:ℝ)^6 ≤ (X:ℝ)^ε)
    (hl : log X^6 ≤ (X:ℝ)^ε) (hγ : ∀ q, ‖γ q‖ ≤ 1)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) :
    ∀ l ∈ DispLabel.window N Q R S, ‖origWeight N γ ρ σ F l‖ ≤ (X:ℝ)^(4*ε) := by
  intro l hL
  obtain ⟨hq,_,_,hr,hr',hs,_⟩ := DispLabel.mem_window.mp hL
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hw (i : ℕ) (hi : i ∈ Ioc N (2*N)) : |F i| ≤ (X:ℝ)^ε*(X:ℝ)^ε := by
    refine (hf.size i hi).trans ?_
    rw [mul_pow]
    exact mul_le_mul hl (hτ i (by
      have h₂ : i ≤ 2*X := (mem_Ioc.mp hi).2.trans (Nat.mul_le_mul_left _ hN)
      have h₃ : 2*X ≤ X^2 := by nlinarith
      exact h₂.trans (h₃.trans (Nat.pow_le_pow_right (by omega) (by decide))))) (by positivity) (by positivity)
  unfold origWeight
  split
  · rename_i hp
    have hh : (X:ℝ)^(4*ε) = ((X:ℝ)^ε*(X:ℝ)^ε)*((X:ℝ)^ε*(X:ℝ)^ε) := by
      simp only [← rpow_add hx]
      congr 1
      ring
    rw [hh]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,RCLike.norm_conj]
    calc
      _ ≤ 1*((X:ℝ)^ε*(X:ℝ)^ε)*((X:ℝ)^ε*(X:ℝ)^ε)*1*1*1 := by
        gcongr
        · exact hγ _
        · exact hw _ hp.1
        · exact hw _ hp.2.1
        · exact hρ _ hr
        · exact hρ _ hr'
        · exact hσ _ hs
      _ = _ := by ring
  · simpa using rpow_nonneg hx.le (4*ε)

theorem eventually_wordRaw_power {a P : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/10000) (hshift : ShiftPower a P η) :
    ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S K j : ℕ}, Scales η P X M N Q R S →
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ {ρ σ : ℕ → ℂ} {F : ℕ → ℝ},
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) → ShortWeight X N K F →
      ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤
        (N:ℝ)^2/(Q*(X:ℝ)^(η/4000)) := by
  obtain ⟨W,hW,hshift⟩ := hshift
  obtain ⟨C,hC,hword⟩ := wordRaw_cut_power
  let ε : ℝ := η/100000
  let A : ℝ := 4*C*Real.sqrt (96*W)
  have hε : 0 < ε := by unfold ε; positivity
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hshift,eventually_ge_atTop (2:ℕ),tau_cap ε hε 1,tau_cap ε hε 6,
    log_le_power 6 ε hε,dyadic_index_cap hε,(tendsto_rpow_atTop hε).comp ht |>.eventually_ge_atTop A]
    with X hShift hX hτ₁ hτ₆ hlog hj hA
  rw [Real.rpow_ofNat] at hlog
  change A ≤ (X:ℝ)^ε at hA
  intro M N Q R S K j hg hfreq ρ σ F hρ hσ hσo hF γ hγ
  let B := ⌈(X:ℝ)^ε⌉₊
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : (0:ℝ) < X := by linarith
  have hε₁ := one_le_rpow hX₁ hε.le
  have hB₁ : 1 ≤ B := Nat.cast_le.mp (hε₁.trans (Nat.le_ceil _))
  have hBe : (B:ℝ) ≤ 2*(X:ℝ)^ε := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (X:ℝ)^ε by positivity)
    change (B:ℝ) < (X:ℝ)^ε+1 at h
    linarith
  have hN := (Nat.le_mul_of_pos_left N hg.Mpos).trans hg.product
  have hdiv (k : ℕ × ℕ × ℕ) (hk : k ∈ DispLabel.keyWindow N Q R S) :
      k.2.1.divisors.card ≤ B ∧ k.2.2.divisors.card ≤ B := by
    have hwin : k.2.1 ≤ 4*(N*R) ∧ k.2.2 ≤ 8*(N*R*S) := by
      change k ∈ DistributionSwitch.DispLabel.keyWindow .. at hk
      rw [DistributionSwitch.DispLabel.keyWindow,mem_product,mem_product] at hk
      exact ⟨(mem_Icc.mp hk.2.1).2,(mem_Icc.mp hk.2.2).2⟩
    have hp : 8*(N*R*S) ≤ X^10 := by
      have h₁ : 8*(N*R*S) ≤ 2*X^2 := by
        have h₁ := Nat.mul_le_mul hN hg.bulk
        nlinarith only [h₁]
      have h₂ : 2*X^2 ≤ X^3 := by
        simpa only [show (3:ℕ) = 1+2 by decide,pow_add,pow_one] using Nat.mul_le_mul_right (X^2) hX
      exact h₁.trans (h₂.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    have hb : 4*(N*R) ≤ 8*(N*R*S) := by
      have h := Nat.le_mul_of_pos_right (N*R) hg.Spos
      omega
    constructor
    · exact Nat.cast_le.mp ((by simpa only [pow_one] using hτ₁ _ ((hwin.1.trans hb).trans hp) :
        (k.2.1.divisors.card:ℝ) ≤ (X:ℝ)^ε).trans (Nat.le_ceil _))
    · exact Nat.cast_le.mp ((by simpa only [pow_one] using hτ₁ _ (hwin.2.trans hp) :
        (k.2.2.divisors.card:ℝ) ≤ (X:ℝ)^ε).trans (Nat.le_ceil _))
  have hj' := hj j (dyadic_frequency_poly hη hη' hX hg hfreq)
  have hω (u : ℝ) (hu : u ∈ transformWindow) (k : ℕ) (hk : k ≤ j) :
      |-M*u/baseModulus Q R S| * (((2^k:ℕ):ℝ)) ≤ 12*dispY X (η/100) := by
    have hQ := hg.Qpos
    have hR := hg.Rpos
    have hS := hg.Spos
    have hp : 0 < baseModulus Q R S := by unfold baseModulus; positivity
    have hM₀ : (0:ℝ) < M := Nat.cast_pos.mpr hg.Mpos
    have hu' : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/200).trans hu.1
    have hh : (((2^k:ℕ):ℝ)) ≤ 2*dispY X (η/100)*baseModulus Q R S/M :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)).trans hfreq
    rw [show -↑M*u/baseModulus Q R S = -((M:ℝ)*u/baseModulus Q R S) by ring,
      abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg hM₀.le hu') hp.le)]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    calc
      _ = 2*dispY X (η/100)*u := by field_simp [hM₀.ne']
      _ ≤ _ := by
        have h₀ : 0 ≤ dispY (X:ℝ) (η/100) := by unfold dispY; positivity
        nlinarith only [mul_le_mul_of_nonneg_left hu.2 h₀]
  have hb := hword (j:=j) (K:=B) (μ:=η/100) (W:=W) (Z:=1) hx hg.Npos hg.Qpos hg.Rpos hg.Spos
    hB₁ hW.le (by positivity) zero_le_one (weight_cap hX hN hF hτ₆ hlog hγ hρ hσ) hdiv hσ hσo
    (fun k hk u hu v hv ho => hShift hg (Nat.two_pow_pos k)
      ((Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)).trans hfreq)
      v 1 _ zero_le_one ho hv (hω u hu k hk))
  refine hb.trans ?_
  let xPow := (X:ℝ)^(-((η/100)/20))
  calc
    _ ≤ (X:ℝ)^ε*C*Real.sqrt (96*W)*(X:ℝ)^(4*ε)*1*(2*(X:ℝ)^ε)^2*((N:ℝ)^2/Q)*xPow := by
      dsimp only [xPow]
      gcongr
    _ = A*((N:ℝ)^2/Q)*(X:ℝ)^(7*ε-η/2000) := by
      unfold A xPow
      rw [mul_pow,← Real.rpow_mul_natCast hx.le]
      push_cast
      rw [show 7*ε-η/2000=(ε+4*ε+ε*2)+(-((η/100)/20)) by ring,
        rpow_add hx,rpow_add hx,rpow_add hx]
      ring
    _ ≤ (X:ℝ)^ε*((N:ℝ)^2/Q)*(X:ℝ)^(7*ε-η/2000) := by gcongr
    _ = ((N:ℝ)^2/Q)*(X:ℝ)^(8*ε-η/2000) := by
      rw [show 8*ε-η/2000 = ε+(7*ε-η/2000) by ring,rpow_add hx]
      ring
    _ ≤ ((N:ℝ)^2/Q)*(X:ℝ)^(-(η/4000)) := by
      gcongr
      unfold ε
      linarith
    _ = _ := by rw [rpow_neg hx.le]; ring

end
end Pascal.Outer

end SourceFourierScale

end PsLibPFourier051Scope
