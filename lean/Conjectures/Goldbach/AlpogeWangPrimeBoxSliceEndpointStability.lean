import Mathlib
open MeasureTheory Set Finset
namespace PrimeSliceEndpoints
private def coord (k : ℕ) (s : ℝ) (z : Fin (k+1) → ℝ) : Fin (k+2) → ℝ :=
  Fin.snoc z (s-∑ j,z j)
private lemma ccoord (k : ℕ) (s : ℝ) (i : Fin (k+2)) :
    Continuous (fun z => coord k s z i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coord,Fin.snoc_last]; fun_prop
  · simp only [coord,Fin.snoc_castSucc]; fun_prop
private def cube (n : ℕ) (lo hi : ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => lo) (fun _ => hi)
private lemma cubeVol (n : ℕ) (lo hi : ℝ) : volume (cube n lo hi) = ENNReal.ofReal (hi-lo)^n := by
  simp [cube,Real.volume_Icc_pi]
private def slab (k : ℕ) (s lo hi : ℝ) (i : Fin (k+2)) (a b : ℝ) :=
  cube (k+1) lo hi ∩ (fun z => coord k s z i) ⁻¹' Set.Icc a b
private lemma slabMeas (k : ℕ) (s lo hi : ℝ) (i : Fin (k+2)) (a b : ℝ) :
    MeasurableSet (slab k s lo hi i a b) := measurableSet_Icc.inter ((ccoord k s i).measurable measurableSet_Icc)
private lemma slabVol (k : ℕ) (s lo hi : ℝ) (i : Fin (k+2)) (a b : ℝ) :
    volume (slab k s lo hi i a b) ≤ ENNReal.ofReal (b-a)*ENNReal.ofReal (hi-lo)^k := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : Fin (k+1), i = j.castSucc ∨ i = Fin.last (k+1) := by
    exact Fin.lastCases ⟨0,Or.inr rfl⟩ (fun j => ⟨j,Or.inl rfl⟩) i
  let R := slab k s lo hi i a b
  let D := cube k lo hi
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) j).symm
  have hem : MeasurePreserving e := (volume_preserving_piFinSuccAbove _ j).symm _
  have hm : MeasurableSet R := slabMeas .. 
  let v := ENNReal.ofReal (b-a)
  have sec (y : Fin k → ℝ) : volume ((fun x : ℝ => (x,y)) ⁻¹' (e ⁻¹' R)) ≤
      D.indicator (fun _ => v) y := by
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
      rcases hj with hj|hj
      · calc
          _ ≤ volume (Set.Icc a b) := by
            apply measure_mono
            intro x hx
            have h := hx.2
            change coord k s (j.insertNth (α:=fun _ => ℝ) x y) i ∈ Set.Icc a b at h
            simpa only [hj,coord,Fin.snoc_castSucc,Fin.insertNth_apply_same] using h
          _ = v := Real.volume_Icc
      · let off := s - ∑ t,y t
        calc
          _ ≤ volume (Set.Icc (off-b) (off-a)) := by
            apply measure_mono
            intro x hx
            have h := hx.2
            change coord k s (j.insertNth (α:=fun _ => ℝ) x y) i ∈ Set.Icc a b at h
            rw [hj,coord,Fin.snoc_last,j.sum_univ_succAbove] at h
            simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at h
            exact ⟨by dsimp only [off]; linarith [h.2],by dsimp only [off]; linarith [h.1]⟩
          _ = v := by rw [Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hy]
      suffices h : (fun x : ℝ => (x,y)) ⁻¹' (e ⁻¹' R) = ∅ by simp [h]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hy
      have h := hx.1
      change (j.insertNth (α:=fun _ => ℝ) x y) ∈ cube (k+1) lo hi at h
      exact ⟨fun t => by simpa only [Fin.insertNth_apply_succAbove] using h.1 (j.succAbove t),
        fun t => by simpa only [Fin.insertNth_apply_succAbove] using h.2 (j.succAbove t)⟩
  calc
    volume R = volume (e ⁻¹' R) := (hem.measure_preimage hm.nullMeasurableSet).symm
    _ = ∫⁻ y, volume ((fun x : ℝ => (x,y)) ⁻¹' (e ⁻¹' R)) := by
      rw [Measure.volume_eq_prod,Measure.prod_apply_symm (hem.measurable hm)]
    _ ≤ ∫⁻ y, D.indicator (fun _ => v) y := lintegral_mono sec
    _ = _ := by rw [lintegral_indicator_const (show MeasurableSet D from measurableSet_Icc),cubeVol]
private lemma crosses {a b c d y : ℝ} (h : y ∈ Ico a b) (h' : y ∉ Ico c d) :
    y ∈ Icc (min a c) (max a c) ∨ y ∈ Icc (min b d) (max b d) := by
  by_cases hc : c ≤ y
  · have hd : d ≤ y := le_of_not_gt (fun hy => h' ⟨hc,hy⟩)
    exact Or.inr ⟨(min_le_right _ _).trans hd,h.2.le.trans (le_max_left _ _)⟩
  · exact Or.inl ⟨(min_le_left _ _).trans h.1,(le_of_not_ge hc).trans (le_max_right _ _)⟩
end PrimeSliceEndpoints

open PrimeSliceEndpoints
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxSliceEndpointStability : (by
  classical
  exact
    ∀ (k : ℕ) (lo hi : ℝ) (l u l' u' : Fin (k+2) → ℝ),
      0 < lo → lo < hi →
      (∀ i, lo ≤ l i ∧ l i ≤ u i ∧ u i ≤ hi) →
      (∀ i, lo ≤ l' i ∧ l' i ≤ u' i ∧ u' i ≤ hi) →
      let G := fun (A B : Fin (k+2) → ℝ) (s : ℝ) =>
        let f := fun i (x : ℝ) => if x ∈ Set.Ico (A i) (B i) then x⁻¹ else 0
        ∫ z : (Fin (k+1) → ℝ),
          f (Fin.last (k+1)) (s-∑ i, z i) * ∏ i : Fin (k+1), f i.castSucc (z i)
      ∀ s : ℝ, |G l u s-G l' u' s| ≤
        (1/lo^2)*((hi-lo)/lo)^k * ∑ i, (|l i-l' i|+|u i-u' i|)) := by
  classical
  intro k lo hi l u l' u' hlo hhi h1 h2 G s
  let X := coord k s
  let D := cube (k+1) lo hi
  let C : ℝ := lo⁻¹^(k+2)
  let w := fun z : Fin (k+1) → ℝ => ∏ i, (X z i)⁻¹
  let on := fun (A B : Fin (k+2) → ℝ) => {z : Fin (k+1) → ℝ | ∀ i, X z i ∈ Set.Ico (A i) (B i)}
  let f := fun A B => (on A B).indicator w
  have hnC : 0 ≤ C := by dsimp only [C]; positivity
  have hmOn (A B) : MeasurableSet (on A B) := by
    dsimp only [on]; rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (ccoord k s i).measurable measurableSet_Ico
  have hmW : Measurable w := by
    dsimp only [w]; exact Finset.measurable_prod _ (fun i _ => (ccoord k s i).measurable.inv)
  have repr (A B) : G A B s = ∫ z, f A B z := by
    apply integral_congr_ae
    filter_upwards with z
    let g := fun i : Fin (k+2) => if X z i ∈ Set.Ico (A i) (B i) then (X z i)⁻¹ else 0
    calc
      _ = ∏ i, g i := by rw [Fin.prod_univ_castSucc g]; simp only [g,X,coord,Fin.snoc_last,Fin.snoc_castSucc,mul_comm]
      _ = _ := by
        by_cases h : z ∈ on A B
        · rw [show f A B z = w z from Set.indicator_of_mem h _]
          exact Finset.prod_congr rfl fun i _ => if_pos (h i)
        · obtain ⟨i,hi'⟩ := Classical.not_forall.mp h
          rw [show f A B z = 0 from Set.indicator_of_notMem h _]
          exact Finset.prod_eq_zero (mem_univ i) (show g i = 0 from if_neg hi')
  have hvalid (A B) (h : ∀ i, lo ≤ A i ∧ A i ≤ B i ∧ B i ≤ hi) (z) (hz : z ∈ on A B) :
      z ∈ D ∧ |w z| ≤ C := by
    have hv (i) : lo ≤ X z i ∧ X z i ≤ hi :=
      ⟨(h i).1.trans (hz i).1,(hz i).2.le.trans (h i).2.2⟩
    constructor
    · exact ⟨fun j => by simpa only [X,coord,Fin.snoc_castSucc] using (hv j.castSucc).1,
        fun j => by simpa only [X,coord,Fin.snoc_castSucc] using (hv j.castSucc).2⟩
    · calc
        |w z| = ∏ i, |(X z i)⁻¹| := Finset.abs_prod ..
        _ ≤ ∏ _i : Fin (k+2), lo⁻¹ := by
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro i _
          rw [abs_of_nonneg (inv_nonneg.mpr (hlo.le.trans (hv i).1))]
          exact inv_anti₀ hlo (hv i).1
        _ = C := by simp [C]
  have hfiniteD : volume D ≠ ⊤ := by rw [show D = _ from rfl,cubeVol]; finiteness
  have hiD : Integrable (D.indicator (fun _ => C)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const hfiniteD)
  have hint (A B) (h : ∀ i, lo ≤ A i ∧ A i ≤ B i ∧ B i ≤ hi) : Integrable (f A B) := by
    apply hiD.mono' (hmW.indicator (hmOn A B)).aestronglyMeasurable
    filter_upwards with z
    by_cases hz : z ∈ on A B
    · have step := hvalid A B h z hz
      simpa [f,Set.indicator_of_mem hz,Set.indicator_of_mem step.1,Real.norm_eq_abs] using step.2
    · simp [f,Set.indicator_of_notMem hz]
      exact Set.indicator_nonneg (fun _ _ => hnC) _
  let strip := fun (i : Fin (k+2)) (p q : ℝ) => slab k s lo hi i (min p q) (max p q)
  let cut := fun i => strip i (l i) (l' i) ∪ strip i (u i) (u' i)
  let bad := ⋃ i, cut i
  let delta := fun i => |l i-l' i|+|u i-u' i|
  have hside : 0 ≤ hi-lo := sub_nonneg.mpr hhi.le
  have hdelta (i) : 0 ≤ delta i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hmBad : MeasurableSet bad := MeasurableSet.iUnion fun i => (slabMeas ..).union (slabMeas ..)
  have vol (i) (p q : ℝ) : volume (strip i p q) ≤ ENNReal.ofReal |p-q| * ENNReal.ofReal (hi-lo)^k := by
    simpa only [strip,max_sub_min_eq_abs,abs_sub_comm q p] using slabVol k s lo hi i (min p q) (max p q)
  have vBad : volume bad ≤ ENNReal.ofReal ((hi-lo)^k * ∑ i,delta i) := calc
    _ ≤ ∑ i,volume (cut i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, ENNReal.ofReal ((hi-lo)^k*delta i) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ volume (strip i (l i) (l' i)) + volume (strip i (u i) (u' i)) := measure_union_le _ _
        _ ≤ _ := add_le_add (vol ..) (vol ..)
        _ = _ := by
          rw [←add_mul,←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
            ←ENNReal.ofReal_pow hside,←ENNReal.ofReal_mul (hdelta i),mul_comm]
    _ = _ := by rw [mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (pow_nonneg hside _) (hdelta i))]
  have hfv : volume bad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top vBad
  have hreal : volume.real bad ≤ (hi-lo)^k * ∑ i,delta i := by
    simpa [measureReal_def,ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hside _) (sum_nonneg fun i _ => hdelta i))]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top vBad
  have inclusion (z) (hz : z ∈ D) (i) (hc :
      X z i ∈ Icc (min (l i) (l' i)) (max (l i) (l' i)) ∨
      X z i ∈ Icc (min (u i) (u' i)) (max (u i) (u' i))) : z ∈ bad :=
    Set.mem_iUnion.mpr ⟨i,hc.elim (fun hl => Or.inl ⟨hz,hl⟩) (fun hu => Or.inr ⟨hz,hu⟩)⟩
  have major (z) : |f l u z-f l' u' z| ≤ bad.indicator (fun _ => C) z := by
    have nn : 0 ≤ bad.indicator (fun _ => C) z := Set.indicator_nonneg (fun _ _ => hnC) _
    by_cases hz : z ∈ on l u <;> by_cases hz' : z ∈ on l' u'
    · simpa [f,Set.indicator_of_mem hz,Set.indicator_of_mem hz'] using nn
    · have step := hvalid l u h1 z hz
      obtain ⟨i,hi'⟩ := Classical.not_forall.mp hz'
      have hx := inclusion z step.1 i (crosses (hz i) hi')
      simpa [f,Set.indicator_of_mem hz,Set.indicator_of_notMem hz',Set.indicator_of_mem hx] using step.2
    · have step := hvalid l' u' h2 z hz'
      obtain ⟨i,hi'⟩ := Classical.not_forall.mp hz
      have hx := inclusion z step.1 i (by simpa only [min_comm,max_comm] using crosses (hz' i) hi')
      simpa [f,Set.indicator_of_notMem hz,Set.indicator_of_mem hz',Set.indicator_of_mem hx] using step.2
    · simpa [f,Set.indicator_of_notMem hz,Set.indicator_of_notMem hz'] using nn
  have hmaj : Integrable (bad.indicator (fun _ => C)) := (integrable_indicator_iff hmBad).2 (integrableOn_const hfv)
  rw [repr,repr,←integral_sub (hint l u h1) (hint l' u' h2)]
  calc
    _ ≤ ∫ z, |f l u z - f l' u' z| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun z => f l u z - f l' u' z))
    _ ≤ ∫ z, bad.indicator (fun _ => C) z := integral_mono ((hint l u h1).sub (hint l' u' h2)).abs hmaj major
    _ = volume.real bad*C := integral_indicator_const C hmBad
    _ ≤ ((hi-lo)^k*(∑ i,delta i))*C := mul_le_mul_of_nonneg_right hreal hnC
    _ = _ := by dsimp only [C,delta]; rw [pow_add,div_pow]; simp only [div_eq_mul_inv,inv_pow]; ring

