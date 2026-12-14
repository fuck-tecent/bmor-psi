import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Outer037
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.SwitchDispIntegral
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base001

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
