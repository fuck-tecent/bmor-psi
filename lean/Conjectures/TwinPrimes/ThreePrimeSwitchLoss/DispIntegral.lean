import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.DispFourier
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkBound

section PartDispBoundsFourier

open SwitchSqrt MeasureTheory

namespace TripleSwitch

noncomputable section

private lemma eC_continuous' : Continuous eC := by
  unfold eC
  fun_prop

lemma columnDensity_continuous {a c : ℝ} : Continuous (columnDensity a c) := by
  unfold columnDensity
  exact ((eC_continuous'.comp ((continuous_id.mul_const _).div_const _)).mul
    (bumpHatSchwartz.continuous.comp (continuous_id.div_const _))).const_smul (a⁻¹:ℝ)

lemma columnDensity_integrable {a c x : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => columnDensity a c v * eC (v*x)) := by
  have hb : Integrable (fun v : ℝ => bumpHat (v/a)) :=
    bumpHatSchwartz.integrable.comp_div ha.ne'
  refine (hb.const_mul (((a⁻¹:ℝ):ℂ))).norm.mono' ((columnDensity_continuous.mul
    (eC_continuous'.comp (continuous_id.mul_const x))).aestronglyMeasurable) ?_
  filter_upwards with v
  simp [columnDensity,Complex.real_smul,norm_eC,Complex.norm_real]

lemma columnDensity_decay {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a : ℝ⦄, A ≤ a → a ≤ B → ∀ c v : ℝ,
      ‖columnDensity a c v‖ ≤ C / (1+|v|)^2 := by
  obtain ⟨C,hC,hdec⟩ := bumpHat_decay 2
  refine ⟨C*B^2/A,by positivity,?_⟩
  intro a ha hb c v
  have ha₀ := hA.trans_le ha
  have h1 : 1+|v| ≤ B*(1+|v/a|) := by
    rw [abs_div,abs_of_pos ha₀]
    have hh : |v| ≤ B*(|v|/a) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ ha₀).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg v)])
    linarith only [hh,hB]
  have hsq : (1+|v|)^2 ≤ B^2*(1+|v/a|)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hquot : C/(1+|v/a|)^2 ≤ C*B^2/(1+|v|)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq hC.le
  calc
    _ = a⁻¹ * ‖bumpHat (v/a)‖ := by
      simp [columnDensity, Complex.real_smul, norm_eC, Complex.norm_real, abs_of_pos ha₀]
    _ ≤ A⁻¹ * (C*B^2/(1+|v|)^2) :=
      mul_le_mul (inv_anti₀ hA ha) ((hdec _).trans hquot) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end TripleSwitch

end PartDispBoundsFourier

section PartDispAtoms

open Finset MeasureTheory SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TripleSwitch

noncomputable section

def baseModulus (Q R S : ℕ) : ℝ := (Q:ℝ)*R^2*S^2

def columnScale (Q R S : ℕ) (a : DispLabel) : ℝ :=
  ((a.q:ℝ)/Q) * ((a.r₁:ℝ)/R) * ((a.r₂:ℝ)/R) * ((a.s₂:ℝ)/S)

def reciprocalShift (M : ℕ) (a : DispLabel) : ℝ := 2/((M:ℝ)*a.i)

def transformWindow : Set ℝ := Set.Icc (1/200) 6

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
    have h : (Q:ℝ) ≤ 2*a.q := by exact_mod_cast (mem_filter.mp hq).2.1
    linarith only [h]
  have hqh : (a.q:ℝ)/Q ≤ 3 := by
    apply (div_le_iff₀ (show (0:ℝ) < Q by exact_mod_cast hQ)).mpr
    exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2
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

end
end TripleSwitch

end PartDispAtoms

section PartDispIntegral

open Finset MeasureTheory SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TripleSwitch

noncomputable section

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


def atomWeight (I : Finset ℕ) (Q : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) : ℂ :=
  origWeight I Q ρ σ a * σ s * cut h * phaseInv (a.b*s) a.c (2*h*a.f)

def atomFourier (I : Finset ℕ) (M Q R S : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) (u v : ℝ) : ℂ :=
  atomWeight I Q ρ σ cut a s h *
    (columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v * eC (v*((s:ℝ)/S))) *
    eC (-(h:ℝ)*M*u/baseModulus Q R S)

private lemma wordRaw_eq_atoms (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    wordRaw I M N Q R S ρ σ freq cut =
      ∑ p ∈ atomSet N Q R S freq, atomWeight I Q ρ σ cut p.1 p.2.1 p.2.2 *
        poissonCell M p.1 p.2.1 p.2.2 := by
  rw [sum_atoms N Q R S freq (fun a s h => atomWeight I Q ρ σ cut a s h * poissonCell M a s h),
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
    (I : Finset ℕ) (M Q R S : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) {u : ℝ} (ha : 0 < u*columnScale Q R S a) :
    (∫ v : ℝ,atomFourier I M Q R S ρ σ cut a s h u v) =
      atomWeight I Q ρ σ cut a s h *
        bumpC ((u*columnScale Q R S a)*((s:ℝ)/S) + reciprocalShift M a) *
        eC (-(h:ℝ)*M*u/baseModulus Q R S) := by
  unfold atomFourier
  rw [integral_mul_const, integral_const_mul, ← bumpFourier_affine ha]

private lemma atomFourier_integrable
    (I : Finset ℕ) (M Q R S : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) {u : ℝ} (ha : 0 < u*columnScale Q R S a) :
    Integrable (fun v : ℝ => atomFourier I M Q R S ρ σ cut a s h u v) :=
  ((columnDensity_integrable ha).const_mul _).mul_const _

def transformed (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) : ℂ :=
  separated N Q R S freq
    (fun a => origWeight I Q ρ σ a *
      columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v)
    (fun s => σ s * eC (v*((s:ℝ)/S)))
    (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S))

private lemma transformed_eq_atoms (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) :
    transformed I M N Q R S ρ σ freq cut u v =
      ∑ p ∈ atomSet N Q R S freq,
        atomFourier I M Q R S ρ σ cut p.1 p.2.1 p.2.2 u v := by
  rw [sum_atoms N Q R S freq (fun a s h => atomFourier I M Q R S ρ σ cut a s h u v),
    transformed,separated]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [wFourInner,ite_eq_left hb,ite_eq_left hb,mul_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      unfold atomFourier atomWeight
      ring
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  · simp [wFourInner,hb]

private lemma local_atom_separation {M N Q R S : ℕ} (hM : 3 ≤ M) (hN : 3 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) {a : DispLabel} {s : ℕ}
    (ha : a ∈ DispLabel.window N Q R S) (hs : s ∈ Icc S (2*S)) (h : ℤ) :
    poissonCell M a s h = (1/(baseModulus Q R S:ℂ)) *
      ∫ u in transformWindow, ∫ v : ℝ,
        (columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v *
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
  have hi := (mem_Icc.mp (DispLabel.mem_window.mp ha).2.2.1).1
  have hM' : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hi' : (3:ℝ) ≤ a.i := by exact_mod_cast hN.trans hi
  have hShift : reciprocalShift M a ≤ 1/4 := by
    unfold reciprocalShift
    apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    nlinarith only [mul_le_mul hM' hi' (by norm_num) (by linarith)]
  have hp := poisson_kernel_separate hd hd₀ ((by norm_num : (0:ℝ)<1/2).trans_le hA)
    hScale hA' hB' (by unfold reciprocalShift; positivity) hShift h (M := (M:ℝ))
  dsimp only [poissonCell,transformWindow]
  rw [show 2*(h:ℝ)/(localModulus a s*a.i) =
      reciprocalShift M a*((h:ℝ)*M/localModulus a s) by
    unfold reciprocalShift
    have hM₀ : (M:ℝ) ≠ 0 := by linarith
    have hi₀ : (a.i:ℝ) ≠ 0 := by linarith
    field_simp [hM₀,hi₀,hd.ne']]
  exact hp

/-- Convert the exact positive complementary-factor contribution to the
separated Fourier form bounded by the fourth moment. -/
theorem wordRaw_eq_transformed (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (hM : 3 ≤ M) (hN : 3 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) :
    wordRaw I M N Q R S ρ σ freq cut =
      (1/(baseModulus Q R S:ℂ)) * ∫ u in transformWindow, ∫ v : ℝ,
        transformed I M N Q R S ρ σ freq cut u v := by
  classical
  let A := atomSet N Q R S freq
  let F (p : DispLabel × ℕ × ℤ) := atomFourier I M Q R S ρ σ cut p.1 p.2.1 p.2.2
  have hsc (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      0 < u*columnScale Q R S p.1 := by
    have ha := (mem_atomSet.mp hp).1
    exact mul_pos ((by norm_num : (0:ℝ) < 1/200).trans_le hu.1)
      ((by norm_num : (0:ℝ) < 1/2).trans_le (columnScale_bounds hQ hR hS ha).1)
  have hi (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      Integrable (F p u) :=
    atomFourier_integrable I M Q R S ρ σ cut p.1 p.2.1 p.2.2 (hsc p hp u hu)
  have ho (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) :
      IntegrableOn (fun u => ∫ v : ℝ, F p u v) transformWindow := by
    let G (u : ℝ) := atomWeight I Q ρ σ cut p.1 p.2.1 p.2.2 *
        bumpC ((u*columnScale Q R S p.1)*((p.2.1:ℝ)/S) + reciprocalShift M p.1) *
        eC (-(p.2.2:ℝ)*M*u/baseModulus Q R S)
    have hc : Continuous G := by
      unfold G eC
      have hb : Continuous bumpC := bumpC_contDiff.continuous
      fun_prop
    exact hc.integrableOn_Icc.congr_fun (fun u hu =>
      (integral_atomFourier_inner I M Q R S ρ σ cut p.1 p.2.1 p.2.2 (hsc p hp u hu)).symm)
      measurableSet_Icc
  have hsum :
      (∫ u in transformWindow, ∫ v : ℝ, transformed I M N Q R S ρ σ freq cut u v) =
        ∑ p ∈ A, ∫ u in transformWindow, ∫ v : ℝ, F p u v := by
    calc
      _ = ∫ u in transformWindow, ∑ p ∈ A, ∫ v : ℝ, F p u v := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        simp only [transformed_eq_atoms]
        exact integral_finsetSum _ (fun p hp => hi p hp u hu)
      _ = _ := integral_finsetSum _ ho
  rw [wordRaw_eq_atoms,hsum,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hs,_⟩ := mem_atomSet.mp hp
  rw [local_atom_separation hM hN hQ hR hS ha hs]
  simp only [F,atomFourier, mul_assoc, integral_const_mul]
  ring

end
end TripleSwitch

end PartDispIntegral

section PartDispWFourBridge

open Finset MeasureTheory SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TripleSwitch

noncomputable section

def densityMajorant (v : ℝ) : ℝ := ((1+|v|)^2)⁻¹

private lemma majorant_integrable : Integrable densityMajorant := by
  have hh := integrable_inv_one_add_sq
  refine hh.mono' (by unfold densityMajorant; fun_prop) ?_
  filter_upwards with v
  have h : 1+v^2 ≤ (1+|v|)^2 := by
    nlinarith only [sq_abs v, abs_nonneg v]
  have h' := inv_anti₀ (show 0 < 1+v^2 by positivity) h
  simpa [densityMajorant, Real.norm_of_nonneg (show 0 ≤ ((1+|v|)^2)⁻¹ by positivity)] using h'

private lemma origWeight_le {I : Finset ℕ} {N Q R S : ℕ}
    {ρ σ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D)
    (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D)
    (a : DispLabel) (ha : a ∈ DispLabel.window N Q R S) :
    ‖origWeight I Q ρ σ a‖ ≤ D^3 := by
  have h₁ := hρ a.r₁ (DispLabel.mem_window.mp ha).2.2.2.1
  have h₂ := hρ a.r₂ (DispLabel.mem_window.mp ha).2.2.2.2.1
  have h₃ := hσ a.s₂ (DispLabel.mem_window.mp ha).2.2.2.2.2.1
  unfold origWeight
  split_ifs
  · simp only [norm_mul,RCLike.norm_conj,bumpC,Complex.norm_real,
      Real.norm_of_nonneg (bumpFun_nonneg _),pow_succ,pow_zero,one_mul]
    calc
      _ ≤ 1*D*D*D := by gcongr; exact bumpFun_le_one _
      _ = _ := by ring
  · simp [pow_nonneg hD]

private lemma transformed_norm_le {I : Finset ℕ} {M N Q R S K : ℕ}
    {ρ σ : ℕ → ℂ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E C : ℝ}
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 0 ≤ D) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D)
    (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D)
    (hdiv : ∀ k ∈ DispLabel.keyWindow N Q R S,
      k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K)
    {u v : ℝ} (hden : ∀ a ∈ DispLabel.window N Q R S,
      ‖columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v‖ ≤ C*densityMajorant v)
    (hw : wFour N Q R S freq (fun s => σ s * eC (v*((s:ℝ)/S)))
      (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) ≤ E) :
    ‖transformed I M N Q R S ρ σ freq cut u v‖ ≤
      (Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)*D^3*C)*densityMajorant v := by
  have hden₀ : 0 ≤ densityMajorant v := by unfold densityMajorant; positivity
  have h := separated_norm_sq_le hN hR hS freq
    (fun a => origWeight I Q ρ σ a * columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v)
    (fun s => σ s * eC (v*((s:ℝ)/S)))
    (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S))
    (A := D^3*(C*densityMajorant v))
    (fun a ha => by
      rw [norm_mul]
      exact mul_le_mul (origWeight_le hD hρ hσ a ha) (hden a ha) (norm_nonneg _) (by positivity))
    hdiv
  have hle := h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold transformed
  convert hle using 1
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- Uniform estimates on the fourth moment bound the original positive
Poisson contribution after integrating both separating variables. -/
theorem wordRaw_norm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Finset ℕ} {M N Q R S K : ℕ}
      {ρ σ : ℕ → ℂ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E : ℝ},
      3 ≤ M → 3 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D) → (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        wFour N Q R S freq (fun s => σ s * eC (v*((s:ℝ)/S)))
          (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) ≤ E) →
      ‖wordRaw I M N Q R S ρ σ freq cut‖ ≤
        (C*D^3/baseModulus Q R S) * Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,hdec⟩ := columnDensity_decay (A := 1/400) (B := 144) (by norm_num) (by norm_num)
  let J := ∫ v : ℝ, densityMajorant v
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold densityMajorant; positivity
  refine ⟨6*C*(1+J),by positivity,?_⟩
  intro I M N Q R S K ρ σ freq cut D E hM hN hQ hR hS hD hE hρ hσ hdiv hw
  let G : ℝ := Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)*D^3*C
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hi (u : ℝ) (hu : u ∈ transformWindow) : ‖∫ v : ℝ,
      transformed I M N Q R S ρ σ freq cut u v‖ ≤ G*J := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (majorant_integrable.const_mul G) ?_
    filter_upwards with v
    refine transformed_norm_le (by omega : 1 ≤ N) hR hS hD hE hC.le hρ hσ hdiv ?_ (hw u hu v)
    intro a ha
    obtain ⟨hlo,hhi⟩ := columnScale_bounds hQ hR hS ha
    have hlo' : (1/400:ℝ) ≤ u*columnScale Q R S a := by
      exact (show (1/400:ℝ) = (1/200)*(1/2) by norm_num).trans_le
        (mul_le_mul hu.1 hlo (by norm_num) (by linarith [hu.1]))
    have hhi' : u*columnScale Q R S a ≤ 144 := by
      exact (mul_le_mul hu.2 hhi (by linarith) (by norm_num)).trans_eq (by norm_num)
    simpa only [densityMajorant,div_eq_mul_inv] using hdec hlo' hhi' (reciprocalShift M a) v
  have ho : ‖∫ u in transformWindow, ∫ v : ℝ, transformed I M N Q R S ρ σ freq cut u v‖ ≤
      (G*J)*(6-1/200) := by
    have hfinite : volume transformWindow < ⊤ := by
      unfold transformWindow
      rw [Real.volume_Icc]
      simp
    have hBound := norm_setIntegral_le_of_norm_le_const_ae'
      (f := fun u => ∫ v : ℝ, transformed I M N Q R S ρ σ freq cut u v)
      hfinite (Filter.Eventually.of_forall hi)
    simpa only [transformWindow, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : 0 ≤ (6:ℝ)-1/200)] using hBound
  rw [wordRaw_eq_transformed I M N Q R S ρ σ freq cut hM hN hQ hR hS,norm_mul]
  have hinv : ‖1/(baseModulus Q R S:ℂ)‖ = 1/baseModulus Q R S := by
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd₀.le]
  rw [hinv]
  refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans ?_
  calc
    _ ≤ (1/baseModulus Q R S)*(G*(1+J)*6) := by gcongr <;> linarith
    _ = _ := by unfold G; ring

end
end TripleSwitch

end PartDispWFourBridge

section PartDispFreqSum

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace TripleSwitch

noncomputable section

def freqCut (H : ℕ) (h : ℤ) : ℂ := (dyadPhi ((h:ℝ)/H):ℂ)

def negFreq (H : ℕ) : Finset ℤ := (positiveFreq H).image Neg.neg

lemma dyadPhi_even (x : ℝ) : dyadPhi (-x) = dyadPhi x := by
  unfold dyadPhi
  rw [freqCutoff.neg, show 2*(-x) = -(2*x) by ring,freqCutoff.neg]

lemma freqCut_even (H : ℕ) (h : ℤ) : freqCut H (-h) = freqCut H h := by
  unfold freqCut
  rw [Int.cast_neg,neg_div,dyadPhi_even]

private lemma conj_eC (x : ℝ) : conj (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

lemma phaseInv_neg (b c : ℕ) (a : ℤ) : phaseInv b c (-a) = conj (phaseInv b c a) := by
  unfold phaseInv
  rw [conj_eC]
  congr 1
  push_cast
  ring

lemma wFourInner_negative (S H : ℕ) (σ : ℕ → ℂ) (ω : ℝ) (f b c : ℕ) :
    wFourInner S (negFreq H) σ (fun h => freqCut H h * eC ((h:ℝ)*ω)) f b c =
      conj (wFourInner S (positiveFreq H) (fun s => conj (σ s)) (positiveFreqWeight H ω) f b c) := by
  classical
  unfold wFourInner
  by_cases hc : b.Coprime c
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
          show 2*(-h)*f = -(2*h*f) by ring,phaseInv_neg]
        simp [freqCut,map_mul]
      · intro x hx y hy h
        exact neg_injective h
    · simp [hsc]
  · simp [hc]

lemma wFour_negative (N Q R S H : ℕ) (σ : ℕ → ℂ) (ω : ℝ) :
    wFour N Q R S (negFreq H) σ (fun h => freqCut H h * eC ((h:ℝ)*ω)) =
      wFour N Q R S (positiveFreq H) (fun s => conj (σ s)) (positiveFreqWeight H ω) := by
  simp only [wFour,wFourInner_negative,RCLike.norm_conj]

lemma freq_partition {H : ℕ} :
    freqs (2*H) = positiveFreq H ∪ negFreq H := by
  ext h
  simp only [freqs,positiveFreq,negFreq,mem_erase,mem_Icc,mem_union,mem_image,Nat.cast_mul,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨hn,hlo,hhi⟩
    by_cases ht : 0 < h
    · exact Or.inl ⟨by omega,hhi⟩
    · exact Or.inr ⟨-h,⟨by omega,by omega⟩,neg_neg h⟩
  · rintro (⟨hlo,hhi⟩|⟨v,⟨hv,hv'⟩,rfl⟩) <;> exact ⟨by omega,by omega,by omega⟩

lemma freq_partition_disjoint (H : ℕ) : Disjoint (positiveFreq H) (negFreq H) := by
  rw [Finset.disjoint_left]
  intro h hp hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
  have h₁ := (mem_Icc.mp hv).1
  have h₂ := (mem_Icc.mp hp).1
  omega

lemma wordRaw_frequency_split (I : Finset ℕ) (M N Q R S H : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ) :
    wordRaw I M N Q R S ρ σ (freqs (2*H)) cut =
      wordRaw I M N Q R S ρ σ (positiveFreq H) cut +
      wordRaw I M N Q R S ρ σ (negFreq H) cut := by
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

end
end TripleSwitch

end PartDispFreqSum

section PartDispThirdPoisson

open Finset SwitchSqrt TwinSwitch.ETwo TwinSwitch.Disp
open scoped Classical ComplexConjugate

namespace Tri

noncomputable section

private lemma norm_sum_budget {I : Finset ℕ} {f : ℕ → ℂ} {B D : ℝ}
    (hD : (I.card:ℝ) ≤ D) (hB : 0 ≤ B) (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    ‖∑ i ∈ I, f i‖ ≤ D*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hD hB

lemma bulkSum_norm_on {I : Finset ℕ} {N Q R S : ℕ} {β : ℕ → ℂ} {B E : ℝ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (hsub : I ⊆ Icc N (2*N)) (hn : 0 < N) (ht0 : 1 ≤ R*S) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B)
    (hg : ∀ q ∈ qWindow Q, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i ≡ j [MOD q] →
      ∀ t ∈ bulkT R S, ∀ u ∈ bulkT R S, t.Coprime u →
      β t ≠ 0 → β u ≠ 0 → ‖g q t u i j‖ ≤ E) :
    ‖bulkSum I β Q R S g‖ ≤ 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E := by
  have hi : (I.card:ℝ) ≤ 2*(N:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
      rw [Nat.card_Icc]; omega)
  have ht : ((bulkT R S).card:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have hm := ht0
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc (R*S) (4*(R*S))).card ≤ 4*(R*S) by rw [Nat.card_Icc]; omega)
  have hq : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  let E₁ := 4*((R*S:ℕ):ℝ) * (4*((R*S:ℕ):ℝ) * (B*B*E))
  let E₂ := 2*(N:ℝ) * (2*N*E₁)
  have h₁ : 0 ≤ E₁ := by unfold E₁; positivity
  have h₂ : 0 ≤ E₂ := by unfold E₂; positivity
  have he : 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E = 3*Q*E₂ := by
    unfold E₂ E₁
    ring
  rw [he, bulkSum]
  refine norm_sum_budget hq h₂ fun q hq' => ?_
  rw [norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  refine norm_sum_budget hi (by positivity : 0 ≤ 2*(N:ℝ)*E₁) fun i hi' => ?_
  refine norm_sum_budget hi h₁ fun j hj' => ?_
  split_ifs with h
  · refine norm_sum_budget ht (by positivity : 0 ≤ 4*((R*S:ℕ):ℝ) * (B*B*E)) fun t ht' => ?_
    refine norm_sum_budget ht (by positivity : 0 ≤ B*B*E) fun u hu' => ?_
    split_ifs with hc
    · by_cases ht0' : β t = 0
      · simp [ht0']
        positivity
      by_cases hu0' : β u = 0
      · simp [hu0']
        positivity
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (mul_le_mul (hβ t ht') (hβ u hu') (norm_nonneg _) hB)
        (hg q hq' i hi' j hj' h.1 h.2 t ht' u hu' hc ht0' hu0') (norm_nonneg _) (by positivity)
    · rw [norm_zero]
      positivity
  · rwa [norm_zero]

/-- Uniform truncation in the common modulus and both product moduli. -/
theorem bulk3_poisson_on (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Finset ℕ} {N Q R S K M H : ℕ} {β : ℕ → ℂ} {B : ℝ},
      I ⊆ Icc N (2*N) → (∀ i ∈ I, i.Prime) → 3*Q < N → 1 ≤ R*S →
      (∀ i ∈ I, ∀ t ∈ bulkT R S, β t ≠ 0 → i.Coprime t) →
      1 ≤ M → 3*M ≤ K → 0 ≤ B →
      (∀ t ∈ bulkT R S, ‖β t‖ ≤ B) →
      ‖bulk3 I β K M Q R S - (zero3bulk I β M Q R S +
        (M:ℂ)*bulkSum I β Q R S (jointNZ M H))‖ ≤
        C*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2 * (bulkModulus Q R S/M) *
          (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hP⟩ := joint_poisson_bump P
  refine ⟨192*C,by positivity,?_⟩
  intro I N Q R S K M H β B hsub hprime hq_lt ht0 hcop hM hK hB hβ
  rw [bulk3, zero3bulk, bulk_sum_sub]
  have hqcop {i q : ℕ} (hi : i ∈ I) (hq : q ∈ qWindow Q) : i.Coprime q := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact (hprime i hi).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hlo (hhi.trans_lt (hq_lt.trans_le (mem_Icc.mp (hsub hi)).1)))
  let E := C * (bulkModulus Q R S/M) * (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P
  have hD : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine le_trans (bulkSum_norm_on hsub (by omega) ht0 hB hE hβ ?_) (le_of_eq ?_)
  · intro q hq i hi j hj hne he t ht u hu htu hnt hnu
    have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have ht' : 0 < t := ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu' : 0 < u := ht0.trans (mem_Icc.mp (mem_filter.mp hu).1).1
    have hi' := Nat.coprime_mul_iff_right.mpr ⟨hqcop hi hq,
      hcop i hi t ht hnt⟩
    have hj' := Nat.coprime_mul_iff_right.mpr ⟨hqcop hj hq,
      hcop j hj u hu hnu⟩
    have hi₀ : 0 < i := (hprime i hi).pos
    have hj₀ : 0 < j := (hprime j hj).pos
    have h := hP q t u i j K H 0 M hq' ht' hu' hi₀ hj₀ (((hprime i hi).coprime_iff_not_dvd.mpr (fun hd => hne (((Nat.dvd_prime (hprime j hj)).mp hd).resolve_left (hprime i hi).ne_one))))
      htu hi' hj' he le_rfl (by exact_mod_cast hM) (by rw [zero_add]; exact_mod_cast hK)
    rw [← joint_poisson_split]
    simp only [sub_zero] at h
    refine h.trans ?_
    have hd := le_bulkModulus hq ht hu
    unfold E
    gcongr
  · unfold E
    ring


end

end Tri

end PartDispThirdPoisson

section PartDispTruncate

open Finset SwitchSqrt TwinSwitch.ETwo TwinSwitch.Disp
open scoped Classical ComplexConjugate

namespace TripleSwitch

noncomputable section

def freqTop (L : ℕ) : ℕ := 2^(Nat.log 2 L+1)

def cutoffWeight (H : ℕ) (h : ℤ) : ℂ := (freqCutoff ((h:ℝ)/H):ℂ)

lemma freqTop_bounds {L : ℕ} (hL : 0 < L) : L < freqTop L ∧ freqTop L ≤ 2*L := by
  exact ⟨Nat.lt_pow_succ_log_self (by decide) L, by
    unfold freqTop
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hL.ne')⟩

lemma cutoffWeight_one {H : ℕ} (hH : 0 < H) {h : ℤ} (hh : h ∈ freqs H) :
    cutoffWeight H h = 1 := by
  have hb := mem_Icc.mp (mem_erase.mp hh).2
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have hr : |(h:ℝ)| ≤ H := abs_le.mpr
    ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
  unfold cutoffWeight
  rw [freqCutoff_eq_one (by rwa [abs_div,abs_of_pos hp,div_le_one hp]),Complex.ofReal_one]

lemma cutoffWeight_norm_le (H : ℕ) (h : ℤ) : ‖cutoffWeight H h‖ ≤ 1 := by
  rw [cutoffWeight,Complex.norm_real,Real.norm_eq_abs]
  exact abs_freqCutoff_le_one _

lemma freqs_subset {H K : ℕ} (hHK : H ≤ K) : freqs H ⊆ freqs K := by
  intro h hh
  obtain ⟨hn,hmem⟩ := mem_erase.mp hh
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hmem
  exact mem_erase.mpr ⟨hn,mem_Icc.mpr ⟨by omega,by omega⟩⟩

lemma freq_abs_gt {H : ℕ} {h : ℤ} (hn : h ≠ 0) (hh : h ∉ freqs H) :
    (H:ℝ) < |(h:ℝ)| := by
  by_contra! hg
  obtain ⟨hlo,hhi⟩ := abs_le.mp hg
  exact hh (mem_erase.mpr ⟨hn,mem_Icc.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩⟩)

/-- Between the hard and soft cutoffs there are at most (4H) points, all
with Fourier argument at least (HM/d). -/
theorem cutJointNZ_replace (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M q t u i j : ℕ}, 0 < H → 0 < M → 0 < q → 0 < t → 0 < u →
      ‖cutJointNZ M (freqs (2*H)) (cutoffWeight H) q t u i j - jointNZ M H q t u i j‖ ≤
        C/(M:ℝ) * (((q:ℝ)*t*u)/((H:ℝ)*M))^P := by
  obtain ⟨C,hC,hdec⟩ := bumpHat_decay (P+1)
  refine ⟨4*C,by positivity,?_⟩
  intro H M q t u i j hH hM hq ht hu
  let d : ℝ := (q:ℝ)*t*u
  have hd : 0 < d := by dsimp [d]; positivity
  have hM' : 0 < (M:ℝ) := by positivity
  have hH' : 0 < (H:ℝ) := by positivity
  let F (h : ℤ) := cutoffWeight H h * bumpHat ((h:ℝ)*M/d) / (d:ℂ) * jointPhase q t u i j h
  have hF : jointNZ M H q t u i j = ∑ h ∈ freqs H,F h := by
    rw [← cutJointNZ_one]
    refine sum_congr rfl fun h hh => ?_
    simp only [F,cutoffWeight_one hH hh,d,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hmem := freqs_subset (show H ≤ 2*H by omega)
  have hbig : cutJointNZ M (freqs (2*H)) (cutoffWeight H) q t u i j =
      ∑ h ∈ freqs (2*H), F h := by
    simp [cutJointNZ,F,d]
  rw [hF,hbig,← sum_sdiff_eq_sub hmem]
  have hCard' : (((freqs (2*H) \ freqs H).card : ℕ) : ℝ) ≤ 4*H := by
    have hh := card_le_card ((sdiff_subset : freqs (2*H) \ freqs H ⊆ freqs (2*H)))
    have hz : (0:ℤ) ∈ Icc (-((2*H:ℕ):ℤ)) ((2*H:ℕ):ℤ) := by simp
    have hb : (freqs (2*H)).card = 4*H := by
      rw [freqs,card_erase_of_mem hz,Int.card_Icc]
      push_cast
      omega
    exact_mod_cast (hh.trans_eq hb)
  have hFle (h : ℤ) (hh : h ∈ freqs (2*H) \ freqs H) :
      ‖F h‖ ≤ C/(d*(H*M/d)^(P+1)) := by
    have hn := (mem_erase.mp (mem_sdiff.mp hh).1).1
    have hlow := freq_abs_gt hn (mem_sdiff.mp hh).2
    have hArg : H*M/d ≤ 1+|(h:ℝ)*M/d| := by
      rw [abs_div,abs_mul,abs_of_pos hM',abs_of_pos hd]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hM'.le) hd.le).trans
        (le_add_of_nonneg_left zero_le_one)
    have hphase : ‖jointPhase q t u i j h‖ = 1 := by
      simp [jointPhase,phaseInv,norm_eC]
    have hbound := hdec ((h:ℝ)*M/d)
    have hB : ‖bumpHat ((h:ℝ)*M/d)‖ ≤ C/(H*M/d)^(P+1) :=
      hbound.trans (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hArg _))
    unfold F
    rw [norm_mul,hphase,mul_one,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,norm_mul]
    rw [show C/(d*(H*M/d)^(P+1)) = (C/(H*M/d)^(P+1))/d by ring]
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using
        mul_le_mul (cutoffWeight_norm_le _ _) hB (norm_nonneg _) (by norm_num)) hd.le
  calc
    _ ≤ ∑ h ∈ freqs (2*H) \ freqs H, ‖F h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ freqs (2*H) \ freqs H, C/(d*(H*M/d)^(P+1)) := sum_le_sum hFle
    _ ≤ 4*H*(C/(d*(H*M/d)^(P+1))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard' (by positivity)
    _ = _ := by
      rw [pow_succ]
      have hr : (H*M/d : ℝ)⁻¹ = d/(H*M) := inv_div _ _
      rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← inv_pow, hr]
      change 4*(H:ℝ)*(C*((d/((H:ℝ)*M))*(d/((H:ℝ)*M))^P*d⁻¹)) =
        4*C/(M:ℝ)*(d/((H:ℝ)*M))^P
      field_simp

end
end TripleSwitch

end PartDispTruncate

section PartDispFreqPartition

open Finset SwitchSqrt TwinSwitch.ETwo
open scoped Classical

namespace TripleSwitch

noncomputable section

lemma cutoffWeight_eq_sum (j : ℕ) {h : ℤ} (hn : h ≠ 0) :
    cutoffWeight (2^j) h = ∑ k ∈ range (j+1), freqCut (2^k) h := by
  have hr : (1:ℝ) ≤ |(h:ℝ)| := by
    have h₁ : 1 ≤ |h| := by by_contra! hv; obtain ⟨hl,hh⟩ := abs_lt.mp hv; exact hn (by omega)
    exact_mod_cast h₁
  simp only [cutoffWeight,freqCut,Nat.cast_pow,Nat.cast_ofNat,← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (sum_dyadPhi j hr).symm

lemma wordRaw_cutoff_sum (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ) (j : ℕ) :
    wordRaw I M N Q R S ρ σ (freqs (2*(2^j))) (cutoffWeight (2^j)) =
      ∑ k ∈ range (j+1), wordRaw I M N Q R S ρ σ (freqs (2*(2^k))) (freqCut (2^k)) := by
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
              phaseInv (a.b*s) a.c (2*h*a.f) =
            ∑ h ∈ freqs (2*(2^j)), freqCut (2^k) h * poissonCell M a s h *
              phaseInv (a.b*s) a.c (2*h*a.f) := by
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
end TripleSwitch

end PartDispFreqPartition
