import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedLogSliceIdentity
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.ImportedLogSliceLipschitz
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDyadicAssembly

open MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
namespace StepWindowPhysicalSlice

open StepWindowDyadicAssembly
open scoped Classical

set_option maxHeartbeats 2500000 in
def originalCDF {k : ℕ} (z : ℝ) (l u : Fin k → ℝ) (x : ℝ) : ℝ :=
  ∫ p in rawBox z l u x, ∏ i, (Real.log (p i))⁻¹

set_option maxHeartbeats 2500000 in
def profile (k : ℕ) (I : Fin (k+1) → Set ℝ) (s : ℝ) : ℝ :=
  let a := fun i (x : ℝ) => if x ∈ I i then x⁻¹ else 0
  ∫ p : Fin k → ℝ, a (Fin.last k) (s-∑ i,p i)*∏ i,a i.castSucc (p i)

set_option maxHeartbeats 2500000 in
private theorem box_cont_integrable {k : ℕ} (z : ℝ) (l u : Fin k → ℝ) (x : ℝ)
    (hz : 2 ≤ z) :
    IntegrableOn (fun p : Fin k → ℝ => ∏ i, (Real.log (p i))⁻¹) (rawBox z l u x) := by
  let B (i : Fin k) := max z (u i)
  let S := Set.Icc (fun _ : Fin k => z) B
  have hsub : rawBox z l u x ⊆ S := by
    intro p hp
    exact ⟨fun i => (hp.1 i).1,fun i => (hp.1 i).2.2.le.trans (le_max_right _ _)⟩
  have hcont : ContinuousOn (fun p : Fin k → ℝ => ∏ i, (Real.log (p i))⁻¹) S := by
    refine continuousOn_finsetProd _ fun i _ => ?_
    have hp (p : Fin k → ℝ) (hp : p ∈ S) : 1 < p i := by linarith [hp.1 i]
    refine (Real.continuousOn_log.comp (continuous_apply i).continuousOn
      (fun p hpS => (zero_lt_one.trans (hp p hpS)).ne')).inv₀ ?_
    exact fun p hpS => (Real.log_pos (hp p hpS)).ne'
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set hsub

set_option maxHeartbeats 2500000 in
private theorem rawBox_meas {k : ℕ} (z : ℝ) (l u : Fin k → ℝ) (x : ℝ) :
    MeasurableSet (rawBox z l u x) := by
  have he : rawBox z l u x =
      (Set.univ.pi fun i => Ici z ∩ Ico (l i) (u i)) ∩
        ((fun p : Fin k → ℝ => ∏ i, p i) ⁻¹' Iic x) := by
    ext p
    constructor
    · intro hp
      exact ⟨Set.mem_univ_pi.mpr fun i => (hp.1 i),hp.2⟩
    · intro hp
      exact ⟨fun i => Set.mem_univ_pi.mp hp.1 i,hp.2⟩
  rw [he]
  exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ici.inter measurableSet_Ico)).inter
    (measurableSet_Iic.preimage (by fun_prop))

set_option maxHeartbeats 2500000 in
theorem volume_profile (k : ℕ) (Z : ℝ) (l u : Fin (k+1) → ℝ)
    (I : Fin (k+1) → Set ℝ) (U : ℝ) (hZ : 2 ≤ Z)
    (hU : Real.log 2 < U)
    (hI : ∀ i, MeasurableSet (I i) ∧ I i ⊆ Icc (Real.log 2) U)
    (hEq : ∀ i p, Z ≤ p ∧ p ∈ Ico (l i) (u i) ↔ 0 < p ∧ Real.log p ∈ I i) :
    ∀ (x y : ℝ), 0 < x → x ≤ y →
      originalCDF Z l u y-originalCDF Z l u x =
        ∫ v in Ioc x y, profile k I (Real.log v) := by
  intro x y hx hxy
  let F (p : Fin (k+1) → ℝ) := ∏ i, (Real.log (p i))⁻¹
  have hb := integral_inter_add_sdiff (rawBox_meas Z l u x) (box_cont_integrable Z l u y hZ)
  have hs : rawBox Z l u x ⊆ rawBox Z l u y := fun p hp => ⟨hp.1,hp.2.trans hxy⟩
  rw [Set.inter_eq_right.mpr hs] at hb
  have he :
      originalCDF Z l u y-originalCDF Z l u x =
      ∫ p in rawBox Z l u y \ rawBox Z l u x, F p := by
    unfold originalCDF
    rw [← hb]
    abel
  have hd : rawBox Z l u y \ rawBox Z l u x =
      {p : Fin (k+1) → ℝ | (∀ i, 0 < p i ∧ Real.log (p i) ∈ I i) ∧ (∏ i,p i) ∈ Ioc x y} := by
    ext p
    change ((∀ i, Z ≤ p i ∧ p i ∈ Set.Ico (l i) (u i)) ∧ (∏ i,p i) ≤ y) ∧
        ¬((∀ i, Z ≤ p i ∧ p i ∈ Set.Ico (l i) (u i)) ∧ (∏ i,p i) ≤ x) ↔ _
    simp only [Set.mem_setOf_eq, Set.mem_Ioc, hEq]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,lt_of_not_ge (fun hh => h3 ⟨h1,hh⟩),h2⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨h1,h3⟩,fun hp => h2.not_ge hp.2⟩
  have h := Conjectures.Goldbach.StepWindowOwnedLogSliceIdentity k
    (Real.log 2) U (Real.exp 1) x y I (Real.log_pos one_lt_two) hU
    (Real.one_lt_exp_iff.mpr one_pos) hx hxy hI
  simp only [Real.log_exp,div_one,one_mul] at h
  rw [he,hd]
  simpa only [profile,F,Real.log_exp,div_one] using h

set_option maxHeartbeats 2500000 in
theorem smooth_profile (k : ℕ) (lo hi : ℝ) (l u : Fin (k+2) → ℝ)
    (hlo : 0 < lo) (hhi : lo < hi) (h : ∀ i, lo ≤ l i ∧ l i ≤ u i ∧ u i ≤ hi) :
    let G := profile (k+1) (fun i => Ico (l i) (u i))
    (∀ s, 0 ≤ G s ∧ G s ≤ lo⁻¹*((hi-lo)/lo)^(k+1)) ∧
      (∀ s t, |G s-G t| ≤ (2/lo^2)*((hi-lo)/lo)^k*|s-t|) := by
  have he (i : Fin (k+2)) (x : ℝ) (d : Decidable (x ∈ Ico (l i) (u i))) :
      @ite ℝ (x ∈ Ico (l i) (u i)) d x⁻¹ 0 =
        (Ico (l i) (u i)).indicator (fun y => y⁻¹) x := by
    by_cases hx : x ∈ Ico (l i) (u i)
    · simp only [ite_eq_left hx,Set.indicator_of_mem hx]
    · simp only [ite_eq_right hx,Set.indicator_of_notMem hx]
  simpa only [profile,he] using
    Conjectures.Goldbach.StepWindowOwnedLogSliceLipschitz k lo hi l u hlo hhi h

set_option maxHeartbeats 2500000 in
theorem single_profile (I : Set ℝ) (s : ℝ) :
    profile 0 (fun _ => I) s = (if s ∈ I then s⁻¹ else 0) := by
  unfold profile
  simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,Finset.prod_empty,mul_one]
  rw [integral_const]
  have hvol : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    have he : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
      ext p
      simp
    rw [he,volume_pi_pi]
    simp
  simp [measureReal_def,hvol]

set_option maxHeartbeats 2500000 in
theorem normalized_interval {Z l u p : ℝ}
    (hZ : 2 ≤ Z) (hl : 0 < l) (hu : 0 < u)
    (L U : ℝ) (hU : U = max (Real.log 2) (Real.log u))
    (hL : L = min U (max (Real.log Z) (Real.log l))) :
    Z ≤ p ∧ p ∈ Ico l u ↔ 0 < p ∧ Real.log p ∈ Ico L U := by
  subst L U
  constructor
  · rintro ⟨hpZ,hp⟩
    have h0 : 0 < p := (by norm_num : (0 : ℝ)<2).trans_le (hZ.trans hpZ)
    refine ⟨h0,?_⟩
    have hp0 : 0 < Z := (by norm_num : (0 : ℝ)<2).trans_le hZ
    exact ⟨(min_le_right _ _).trans (max_le (Real.log_le_log hp0 hpZ) (Real.log_le_log hl hp.1)),
      (Real.log_lt_log h0 hp.2).trans_le (le_max_right _ _)⟩
  · rintro ⟨hp0,hp⟩
    have hLo : Real.log Z ≤ Real.log p ∧ Real.log l ≤ Real.log p := by
      have hh : max (Real.log Z) (Real.log l) ≤ Real.log p := by
        by_contra! hh
        have hrr := lt_min hp.2 hh
        exact hrr.not_ge hp.1
      exact max_le_iff.mp hh
    have hZp : Z ≤ p := (Real.log_le_log_iff ((by norm_num : (0:ℝ)<2).trans_le hZ) hp0).mp hLo.1
    have hlp : l ≤ p := (Real.log_le_log_iff hl hp0).mp hLo.2
    have hlog2 := Real.log_le_log (by norm_num : (0:ℝ)<2) (hZ.trans hZp)
    have hpu : Real.log p < Real.log u := by
      have ht := lt_max_iff.mp hp.2
      exact ht.resolve_left hlog2.not_gt
    exact ⟨hZp,hlp,(Real.log_lt_log_iff hp0 hu).mp hpu⟩

end StepWindowPhysicalSlice
end
