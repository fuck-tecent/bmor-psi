import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart091

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHCoarseEnvelope

namespace Wu2008DoubleSieve.SingleUpperHCoarseEnvelope

open Finset Set Real MeasureTheory SingleUpperHSource SingleUpperHIntegral

open SingleUpperHPacking SingleUpperHDarboux

open scoped Classical Topology

theorem le_sample_of_mem {Q : Finset ℝ} {q a : ℝ} (hq : q ∈ Q) (hqa : q ≤ a) :
    q ≤ sample Q a := by
  have hm : q ∈ Q.filter (fun t => t ≤ a) := mem_filter.mpr ⟨hq,hqa⟩
  have hn : (Q.filter (fun t => t ≤ a)).Nonempty := ⟨q,hm⟩
  unfold sample
  rw [dite_eq_left hn]
  exact le_max' _ _ hm

noncomputable def point (a h : ℝ) (i : ℕ) : ℝ := a+(i : ℝ)*h

@[simp] theorem point_zero (a h : ℝ) : point a h 0 = a := by simp [point]

theorem point_succ (a h : ℝ) (i : ℕ) : point a h (i+1) = point a h i+h := by
  simp only [point,Nat.cast_add,Nat.cast_one]
  ring

theorem point_mono {a h : ℝ} (hh : 0 ≤ h) : Monotone (point a h) := by
  intro i j hij
  change a+(i : ℝ)*h ≤ a+(j : ℝ)*h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh)

theorem point_cover {a h t : ℝ} {n : ℕ} (_hh : 0 < h) (hn : 0 < n)
    (ht : a ≤ t) (htn : t ≤ point a h n) :
    ∃ i ∈ range n, point a h i ≤ t ∧ t ≤ point a h (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      exact ⟨0,by simp,by simpa using ht,htn⟩
    · by_cases htn' : t ≤ point a h n
      · obtain ⟨i,hi,hlo,hhi⟩ := ih (by omega) htn'
        exact ⟨i,mem_range.mpr (by have := mem_range.mp hi; omega),hlo,hhi⟩
      · exact ⟨n,mem_range.mpr (by omega),(le_of_not_ge htn'),htn⟩

theorem lagged_sample_le {δ h a t : ℝ} {n i : ℕ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hh : 0 < h)
    (hn : point (truncatedSixthLowerAlpha/2) h n ≤ (1/2-δ)/2)
    (hi : i < n) (ha : truncatedSixthLowerAlpha/2 ≤ a)
    (hat : a ≤ t) (hstep : t-a ≤ h)
    (hti : point (truncatedSixthLowerAlpha/2) h i ≤ t)
    (hti1 : t ≤ point (truncatedSixthLowerAlpha/2) h (i+1)) :
    effective δ (argument δ (sample
      ((range (n+1)).image (point (truncatedSixthLowerAlpha/2) h)) a)) ≤
      effective δ (argument δ (point (truncatedSixthLowerAlpha/2) h (i-1))) := by
  let Q := (range (n+1)).image (point (truncatedSixthLowerAlpha/2) h)
  have hm := point_mono (a := truncatedSixthLowerAlpha/2) hh.le
  have hmem (j : ℕ) (hj : j ≤ n) : point (truncatedSixthLowerAlpha/2) h j ∈ Q :=
    mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  have hanchor : truncatedSixthLowerAlpha/2 ∈ Q := by simpa using hmem 0 (Nat.zero_le n)
  have hs := sample_mem_le hanchor ha
  have hq : point (truncatedSixthLowerAlpha/2) h (i-1) ≤ a := by
    by_cases hi0 : i = 0
    · subst i
      simpa using ha
    · have he := point_succ (truncatedSixthLowerAlpha/2) h (i-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at he
      linarith
  have hqs := le_sample_of_mem (hmem (i-1) (by omega)) hq
  have hl : truncatedSixthLowerAlpha/2 ≤ point (truncatedSixthLowerAlpha/2) h (i-1) := by
    simpa using hm (Nat.zero_le (i-1))
  have hu : point (truncatedSixthLowerAlpha/2) h (i-1) ≤ (1/2-δ)/2 :=
    (hm (by omega)).trans hn
  have hsl : truncatedSixthLowerAlpha/2 ≤ sample Q a :=
    le_sample_of_mem hanchor ha
  have hsu : sample Q a ≤ (1/2-δ)/2 :=
    hs.2.trans (hat.trans (hti1.trans ((hm (by omega)).trans hn)))
  exact effective_argument_antitone hδ hδhi ⟨hl,hu⟩ ⟨hsl,hsu⟩ hqs

theorem lag_variation_sum {v : ℕ → ℝ} {n : ℕ} (hv : v n ≤ v (n-1)) :
    (∑ i ∈ range n, (v (i-1)-v (i+1))) ≤ 2*(v 0-v n) := by
  have hs : (∑ i ∈ range n, (v (i-1)-v (i+1))) =
      (∑ i ∈ range n, (v (i-1)-v i)) + (v 0-v n) := by
    calc
      _ = (∑ i ∈ range n, ((v (i-1)-v i)+(v i-v (i+1)))) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [sum_add_distrib,sum_range_sub']
  rw [hs]
  have ht : (∑ i ∈ range n, (v (i-1)-v i)) = v 0-v (n-1) := by
    clear hs hv
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [ht]
  linarith only [hv]

theorem sampled_weighted_cell {f w : ℝ → ℝ} {u a b v W : ℝ}
    (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (hf : AntitoneOn f (Icc u v)) (hw : ContinuousOn w (Icc u v))
    (hw0 : ∀ t ∈ Icc u v, 0 ≤ w t) (hwW : ∀ t ∈ Icc u v, w t ≤ W) :
    f u*(∫ t in a..b, w t) - (∫ t in a..b, f t*w t) ≤
      W*(b-a)*(f u-f v) := by
  have huv := hua.trans (hab.trans hbv)
  have hs : uIcc a b ⊆ Icc u v := by
    rw [uIcc_of_le hab]
    exact Icc_subset_Icc hua hbv
  have hwi := (hw.mono hs).intervalIntegrable (μ := volume)
  have hfi := (hf.mono hs).intervalIntegrable (μ := volume)
  have hei := ((intervalIntegrable_const (c := f u)).sub hfi).mul_continuousOn (hw.mono hs)
  have heq : f u*(∫ t in a..b, w t) - (∫ t in a..b, f t*w t) =
      ∫ t in a..b, (f u-f t)*w t := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hwi.const_mul _) (hfi.mul_continuousOn (hw.mono hs)),
      intervalIntegral.integral_const_mul]
  rw [heq]
  have hd := sub_nonneg.mpr (hf ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv)
  have hm := intervalIntegral.integral_mono_on hab hei
    (intervalIntegrable_const (c := (f u-f v)*W)) (fun t ht => by
      have ht' : t ∈ Icc u v := ⟨hua.trans ht.1,ht.2.trans hbv⟩
      have hfuv := hf ht' ⟨huv,le_rfl⟩ ht'.2
      exact mul_le_mul (by linarith : f u-f t ≤ f u-f v) (hwW t ht') (hw0 t ht') hd)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hm
  nlinarith only [hm]

theorem clipped_lag_darboux {f w : ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} {d W h : ℝ}
    (hx : Monotone x) (hd : x 0 ≤ d) (hdn : d ≤ x n)
    (hf : AntitoneOn f (Icc (x 0) (x n)))
    (hw : ContinuousOn w (Icc (x 0) (x n)))
    (hw0 : ∀ t ∈ Icc (x 0) (x n), 0 ≤ w t)
    (hwW : ∀ t ∈ Icc (x 0) (x n), w t ≤ W)
    (hW : 0 ≤ W) (hh : 0 ≤ h) (hmesh : ∀ i < n, x (i+1)-x i ≤ h) :
    (∑ i ∈ range n, f (x (i-1)) * ∫ t in max d (x i)..max d (x (i+1)), w t) -
      (∫ t in d..x n, f t*w t) ≤ 2*W*h*(f (x 0)-f (x n)) := by
  let z := fun i => max d (x i)
  have hz : Monotone z := fun i j hij => max_le_max le_rfl (hx hij)
  have hz0 : z 0 = d := max_eq_left hd
  have hzn : z n = x n := max_eq_right hdn
  have hzi (i : ℕ) (hi : i ≤ n) : z i ∈ Icc (x 0) (x n) :=
    ⟨hd.trans (le_max_left _ _),max_le hdn (hx hi)⟩
  have hxi (i : ℕ) (hi : i ≤ n) : x i ∈ Icc (x 0) (x n) :=
    ⟨hx (Nat.zero_le _),hx hi⟩
  have hwi (i : ℕ) (hi : i < n) : IntervalIntegrable (fun t => f t*w t) volume (z i) (z (i+1)) := by
    have hs : uIcc (z i) (z (i+1)) ⊆ Icc (x 0) (x n) := by
      rw [uIcc_of_le (hz (by omega))]
      exact Icc_subset_Icc (hzi i (by omega)).1 (hzi (i+1) (by omega)).2
    exact ((hf.mono hs).intervalIntegrable).mul_continuousOn (hw.mono hs)
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals hwi
  rw [hz0,hzn] at hsplit
  change (∑ i ∈ range n, f (x (i-1)) * ∫ t in z i..z (i+1), w t) - _ ≤ _
  rw [← hsplit,← sum_sub_distrib]
  have hb : (∑ i ∈ range n, (f (x (i-1)) * (∫ t in z i..z (i+1), w t) -
      (∫ t in z i..z (i+1), f t*w t))) ≤
      ∑ i ∈ range n, W*h*(f (x (i-1))-f (x (i+1))) := by
    apply sum_le_sum
    intro i hi
    have hin := mem_range.mp hi
    have hdiff : 0 ≤ f (x (i-1))-f (x (i+1)) := sub_nonneg.mpr
      (hf (hxi (i-1) (by omega)) (hxi (i+1) (by omega)) (hx (by omega)))
    by_cases hdi : x (i+1) ≤ d
    · have hzj : z (i+1) = d := max_eq_left hdi
      have hzi' : z i = d := max_eq_left ((hx (by omega)).trans hdi)
      rw [hzi',hzj]
      simp only [intervalIntegral.integral_same,mul_zero,sub_self]
      exact mul_nonneg (mul_nonneg hW hh) hdiff
    · have hdj : d ≤ x (i+1) := (lt_of_not_ge hdi).le
      have hsub : Icc (x (i-1)) (x (i+1)) ⊆ Icc (x 0) (x n) :=
        Icc_subset_Icc (hx (Nat.zero_le _)) (hx (by omega))
      have hc := sampled_weighted_cell ((hx (by omega : i-1 ≤ i)).trans (le_max_right d (x i)))
        (hz (by omega : i ≤ i+1)) (max_le hdj le_rfl)
        (hf.mono hsub) (hw.mono hsub) (fun t ht => hw0 t (hsub ht))
        (fun t ht => hwW t (hsub ht))
      have hwidth : z (i+1)-z i ≤ h := by
        have hzj : z (i+1) = x (i+1) := max_eq_right hdj
        rw [hzj]
        have hzlo : x i ≤ z i := le_max_right _ _
        linarith [hmesh i hin]
      exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth hW) hdiff)
  apply hb.trans
  rw [← mul_sum]
  have hl := lag_variation_sum (v := fun i => f (x i))
    (hf (hxi (n-1) (by omega)) (hxi n le_rfl) (hx (by omega)))
  have hp := mul_le_mul_of_nonneg_left hl (mul_nonneg hW hh)
  nlinarith only [hp]

end Wu2008DoubleSieve.SingleUpperHCoarseEnvelope

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHCoarseLimit

namespace Wu2008DoubleSieve.SingleUpperHCoarseLimit

open Finset Set Real Filter MeasureTheory LiLiuPrereqBuchstab

open SingleUpperHSource SingleUpperHIntegral SingleUpperHDarboux

open SingleUpperHPrimeQuadrature SingleUpperHCoarseEnvelope

open scoped Classical Topology

noncomputable def coarseMesh (δ : ℝ) (n : ℕ) : ℝ :=
  (((1/2-δ)/2)-truncatedSixthLowerAlpha/2)/(n+1)

noncomputable def coarseNode (δ : ℝ) (n i : ℕ) : ℝ :=
  point (truncatedSixthLowerAlpha/2) (coarseMesh δ n) i

noncomputable def clippedNode (δ : ℝ) (n i : ℕ) : ℝ :=
  max (truncatedSixthLowerAlpha-coarseMesh δ n) (coarseNode δ n i)

noncomputable def coarsePrimeMass (δ η : ℝ) (n N : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (effective δ (argument δ (coarseNode δ n (i-1)))+η) *
    ∑ p ∈ primesIcc ((N : ℝ)^(clippedNode δ n i)) ((N : ℝ)^(clippedNode δ n (i+1))),
      1/((p : ℝ)*((1/2-δ)-log p/log N))

noncomputable def coarseIntegral (δ η : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (effective δ (argument δ (coarseNode δ n (i-1)))+η) *
    ∫ t in clippedNode δ n i..clippedNode δ n (i+1), (t*((1/2-δ)-t))⁻¹

theorem mesh_pos {δ : ℝ} (hδhi : δ ≤ 1/100) (n : ℕ) : 0 < coarseMesh δ n := by
  apply div_pos _ (by positivity)
  norm_num [truncatedSixthLowerAlpha] at *
  linarith

@[simp] theorem node_zero (δ : ℝ) (n : ℕ) : coarseNode δ n 0 = truncatedSixthLowerAlpha/2 := by
  simp [coarseNode]

@[simp] theorem node_end (δ : ℝ) (n : ℕ) : coarseNode δ n (n+1) = (1/2-δ)/2 := by
  unfold coarseNode point coarseMesh
  push_cast
  rw [mul_div_cancel₀ _ (by positivity : (n : ℝ)+1 ≠ 0)]
  ring

theorem node_mono {δ : ℝ} (hδhi : δ ≤ 1/100) (n : ℕ) : Monotone (coarseNode δ n) :=
  point_mono (mesh_pos hδhi n).le

theorem node_mem {δ : ℝ} (hδhi : δ ≤ 1/100) {n i : ℕ} (hi : i ≤ n+1) :
    coarseNode δ n i ∈ Icc (truncatedSixthLowerAlpha/2) ((1/2-δ)/2) := by
  have hm := node_mono hδhi n
  constructor
  · simpa using hm (Nat.zero_le i)
  · simpa using hm hi

theorem effective_slab_nonneg {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc (truncatedSixthLowerAlpha/2) ((1/2-δ)/2)) :
    0 ≤ effective δ (argument δ t) := by
  have hs := argument_bounds hδ hδhi ht.1 ht.2
  exact effective_nonneg hδ (by linarith) hs.1 hs.2

theorem effective_slab_bound {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc (truncatedSixthLowerAlpha/2) ((1/2-δ)/2)) :
    effective δ (argument δ t) ≤ effective δ (argument δ (truncatedSixthLowerAlpha/2)) :=
  effective_argument_antitone hδ hδhi ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1

theorem effective_overhang {δ d : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hd : truncatedSixthLowerAlpha/2 ≤ d) (hda : d ≤ truncatedSixthLowerAlpha) :
    (∫ t in d..((1/2-δ)/2), effectiveKernel δ t) ≤
      (∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t) +
      200*(truncatedSixthLowerAlpha-d)*
        effective δ (argument δ (truncatedSixthLowerAlpha/2)) := by
  have hab : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hid := effective_integrable hδ hδhi hd hda hab
  have hia := effective_integrable hδ hδhi
    (by norm_num [truncatedSixthLowerAlpha]) hab le_rfl
  have hsum := intervalIntegral.integral_add_adjacent_intervals hid hia
  have hm := intervalIntegral.integral_mono_on hda hid
    (intervalIntegrable_const (c := 200*effective δ (argument δ (truncatedSixthLowerAlpha/2))))
    (fun t ht => by
      have hs : t ∈ Icc (truncatedSixthLowerAlpha/2) ((1/2-δ)/2) := ⟨hd.trans ht.1,ht.2.trans hab⟩
      have hf := effective_slab_bound hδ hδhi hs
      have hb := reciprocal_bounds hδhi hs.1 hs.2
      have hM := effective_slab_nonneg hδ hδhi ⟨le_rfl,hs.1.trans hs.2⟩
      have hp := mul_le_mul hf hb.2 hb.1 hM
      simpa only [effectiveKernel,div_eq_mul_inv,mul_comm] using hp)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hm
  linarith only [hsum,hm]

theorem coarse_integral_upper {δ η : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 ≤ η)
    (hsmall : coarseMesh δ n ≤ truncatedSixthLowerAlpha/2) :
    coarseIntegral δ η n ≤
      (∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t) +
      600*coarseMesh δ n*effective δ (argument δ (truncatedSixthLowerAlpha/2)) + 200*η := by
  let d := truncatedSixthLowerAlpha-coarseMesh δ n
  let f := fun t => effective δ (argument δ t)
  let w := fun t => (t*((1/2-δ)-t))⁻¹
  have hh := mesh_pos hδhi n
  have hd : truncatedSixthLowerAlpha/2 ≤ d := by dsimp [d]; linarith
  have hda : d ≤ truncatedSixthLowerAlpha := by dsimp [d]; linarith
  have hab : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hm := node_mono hδhi n
  have hf := effective_argument_antitone hδ hδhi
  have hc := reciprocal_continuous hδhi (a := truncatedSixthLowerAlpha/2) le_rfl
    (hd.trans (hda.trans hab)) (b := (1/2-δ)/2) le_rfl
  rw [uIcc_of_le (hd.trans (hda.trans hab))] at hc
  have hlag := clipped_lag_darboux (f := f) (w := w) (x := coarseNode δ n) (n := n+1)
    hm (by simpa using hd) (by simpa using hda.trans hab)
    (by simpa only [node_zero,node_end] using hf) (by simpa only [node_zero,node_end] using hc)
    (fun t ht => (reciprocal_bounds hδhi (by simpa using ht.1) (by simpa using ht.2)).1)
    (fun t ht => (reciprocal_bounds hδhi (by simpa using ht.1) (by simpa using ht.2)).2)
    (by norm_num : (0 : ℝ) ≤ 200) hh.le (fun i _ => by
      change point _ _ (i+1)-point _ _ i ≤ coarseMesh δ n
      rw [point_succ]
      linarith)
  simp only [node_zero,node_end] at hlag
  have hwi (i : ℕ) (hi : i < n+1) :
      IntervalIntegrable w volume (clippedNode δ n i) (clippedNode δ n (i+1)) := by
    have hlo : truncatedSixthLowerAlpha/2 ≤ clippedNode δ n i := hd.trans (le_max_left _ _)
    have hhi : clippedNode δ n (i+1) ≤ (1/2-δ)/2 :=
      max_le (hda.trans hab) (node_mem hδhi (by omega)).2
    have hord : clippedNode δ n i ≤ clippedNode δ n (i+1) := max_le_max le_rfl (hm (by omega))
    exact ((hc.mono (by rw [uIcc_of_le hord]; exact Icc_subset_Icc hlo hhi))).intervalIntegrable
  have hs := intervalIntegral.sum_integral_adjacent_intervals hwi
  have hz0 : clippedNode δ n 0 = d := by simp only [clippedNode,node_zero]; exact max_eq_left hd
  have hzn : clippedNode δ n (n+1) = (1/2-δ)/2 := by
    simp only [clippedNode,node_end]
    exact max_eq_right (hda.trans hab)
  rw [hz0,hzn] at hs
  have hmass : (∫ t in d..((1/2-δ)/2), w t) ≤ 200 := by
    have hwi' := (hc.mono (by rw [uIcc_of_le (hda.trans hab)]; exact Icc_subset_Icc hd le_rfl)).intervalIntegrable (μ := volume)
    have h := intervalIntegral.integral_mono_on (hda.trans hab) hwi'
      (intervalIntegrable_const (c := (200 : ℝ))) (fun t ht =>
        (reciprocal_bounds hδhi (hd.trans ht.1) ht.2).2)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at h
    have hd0 : 0 < d := lt_of_lt_of_le (by norm_num [truncatedSixthLowerAlpha]) hd
    linarith
  have heq : coarseIntegral δ η n =
      (∑ i ∈ range (n+1), f (coarseNode δ n (i-1)) * ∫ t in clippedNode δ n i..clippedNode δ n (i+1), w t) +
      η*(∫ t in d..((1/2-δ)/2), w t) := by
    unfold coarseIntegral
    simp_rw [add_mul]
    rw [sum_add_distrib,← mul_sum,hs]
  have hover := effective_overhang hδ hδhi hd hda
  have hlast := effective_slab_nonneg hδ hδhi
    (node_mem hδhi (n := n) (i := n+1) le_rfl)
  simp only [node_end] at hlast
  have hp := mul_nonneg hh.le hlast
  have hpay := mul_le_mul_of_nonneg_left hmass hη
  change coarseIntegral δ η n ≤ _
  rw [heq]
  change (∑ i ∈ range (n+1), f (coarseNode δ n (i-1)) *
    ∫ t in max d (coarseNode δ n i)..max d (coarseNode δ n (i+1)), w t) -
    (∫ t in d..((1/2-δ)/2), f t*w t) ≤ _ at hlag
  have hi : (∫ t in d..((1/2-δ)/2), f t*w t) =
      ∫ t in d..((1/2-δ)/2), effectiveKernel δ t := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [f,w,effectiveKernel,div_eq_mul_inv]
  rw [hi] at hlag
  dsimp [d,f,clippedNode] at hlag hover hp hpay ⊢
  linarith only [hlag,hover,hp,hpay]

end Wu2008DoubleSieve.SingleUpperHCoarseLimit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHCoarseChoice

namespace Wu2008DoubleSieve.SingleUpperHCoarseChoice

open Finset Set Real Filter MeasureTheory

open SingleUpperHSource SingleUpperHIntegral SingleUpperHPrimeQuadrature SingleUpperHCoarseLimit

open scoped Classical Topology

theorem exists_small_mesh {δ h : ℝ} (hh : 0 < h) :
    ∃ n : ℕ, coarseMesh δ n < h := by
  let W : ℝ := ((1/2-δ)/2)-truncatedSixthLowerAlpha/2
  obtain ⟨n,hn⟩ := exists_nat_gt (W/h)
  refine ⟨n,?_⟩
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr
  have he := (div_lt_iff₀ hh).mp hn
  change W < h*((n : ℝ)+1)
  nlinarith only [he,hh]

theorem coarse_prime_upper {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧
      coarseMesh δ n ≤ truncatedSixthLowerAlpha/2 ∧
      coarseMesh δ n ≤ truncatedSixthLowerAlpha-1/15 ∧
      ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
        coarsePrimeMass δ η n N ≤
          (∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t)+ε := by
  let M := effective δ (argument δ (truncatedSixthLowerAlpha/2))
  have hab : truncatedSixthLowerAlpha/2 ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hM : 0 ≤ M := effective_slab_nonneg hδ hδhi ⟨le_rfl,hab⟩
  let h := min (truncatedSixthLowerAlpha/2)
    (min (truncatedSixthLowerAlpha-1/15) (ε/(2400*(M+1))))
  have hh : 0 < h := by
    dsimp [h]
    apply lt_min (by norm_num [truncatedSixthLowerAlpha])
    apply lt_min (by norm_num [truncatedSixthLowerAlpha])
    exact div_pos hε (by positivity)
  obtain ⟨n,hn⟩ := exists_small_mesh (δ := δ) hh
  have hma : coarseMesh δ n ≤ truncatedSixthLowerAlpha/2 :=
    hn.le.trans (min_le_left _ _)
  have hrest : coarseMesh δ n ≤ min (truncatedSixthLowerAlpha-1/15) (ε/(2400*(M+1))) :=
    hn.le.trans (min_le_right _ _)
  have hmb := hrest.trans (min_le_left _ _)
  have hme := hrest.trans (min_le_right _ _)
  let η := ε/800
  have hη : 0 < η := by dsimp [η]; positivity
  have hbudget : 600*coarseMesh δ n*M + 200*η ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2400*(M+1))).mp hme
    have hp := mesh_pos hδhi n
    dsimp [η]
    nlinarith only [h,hp]
  let C : ℕ → ℝ := fun i => effective δ (argument δ (coarseNode δ n (i-1)))+η
  obtain ⟨T,hT,hQ⟩ := finite_coarse_prime_quadrature (range (n+1)) C (half_pos hε)
  refine ⟨n,η,hη,hma,hmb,T,hT,?_⟩
  intro N hN
  have hquad := hQ N hN δ hδhi (clippedNode δ n) (fun i => clippedNode δ n (i+1)) (by
    intro i hi
    have hin := mem_range.mp hi
    refine ⟨?_,?_,?_⟩
    · exact (show (1/15 : ℝ) ≤ truncatedSixthLowerAlpha-coarseMesh δ n by linarith).trans
        (le_max_left _ _)
    · exact max_le_max le_rfl ((node_mono hδhi n) (by omega))
    · have hb : (1/2-δ)/2 ≤ (1/3 : ℝ) := by linarith
      apply le_trans _ hb
      apply max_le
      · have hp := mesh_pos hδhi n
        norm_num [truncatedSixthLowerAlpha] at *
        linarith
      · exact (node_mem hδhi (by omega)).2)
  have hi := coarse_integral_upper hδ hδhi hη.le hma
  change |coarsePrimeMass δ η n N-coarseIntegral δ η n| < ε/2 at hquad
  have hq := (abs_lt.mp hquad).2
  change coarseIntegral δ η n ≤ _+600*coarseMesh δ n*M+200*η at hi
  linarith only [hq,hi,hbudget]

end Wu2008DoubleSieve.SingleUpperHCoarseChoice

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHFineCoarse

namespace Wu2008DoubleSieve.SingleUpperHFineCoarse

open Finset Set Real LiLiuPrereqBuchstab

open SingleUpperHSource SingleUpperHPacking SingleUpperHCoarseEnvelope

open SingleUpperHCoarseLimit SingleUpperLowQuadrature

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def fullGrid (δ : ℝ) (n : ℕ) : Finset ℝ :=
  (range (n+2)).image (coarseNode δ n)

theorem fullGrid_anchor (δ : ℝ) (n : ℕ) :
    truncatedSixthLowerAlpha/2 ∈ fullGrid δ n := by
  exact mem_image.mpr ⟨0,mem_range.mpr (by omega),node_zero δ n⟩

theorem fullGrid_legal {δ : ℝ} (hδhi : δ ≤ 1/100) (n : ℕ) :
    ∀ q ∈ fullGrid δ n, truncatedSixthLowerAlpha/2 ≤ q ∧ q ≤ (1/2-δ)/2 := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  exact node_mem hδhi (by have := mem_range.mp hi; omega)

theorem fine_sum_le {δ η Δ a : ℝ} {n m N : ℕ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 ≤ η)
    (hN : 2 ≤ N) (hΔ : 1 < Δ)
    (ha : truncatedSixthLowerAlpha/2 ≤ a)
    (had : truncatedSixthLowerAlpha-coarseMesh δ n ≤ a)
    (hend : gamma5GainPoint N Δ a m ≤ (1/2-δ)/2)
    (hstep : gamma5GainStep N Δ ≤ coarseMesh δ n) :
    (∑ j ∈ range m, ∑ p ∈ primeWindow N
      ((N : ℝ)^gamma5GainPoint N Δ a j)
      ((N : ℝ)^gamma5GainPoint N Δ a (j+1)),
      (effective δ (argument δ (sample (fullGrid δ n) (gamma5GainPoint N Δ a j)))+η) *
        (1/((p : ℝ)*((1/2-δ)-log p/log N)))) ≤ coarsePrimeMass δ η n N := by
  let P := fun i => primesIcc ((N : ℝ)^(clippedNode δ n i))
    ((N : ℝ)^(clippedNode δ n (i+1)))
  let c := fun i => effective δ (argument δ (coarseNode δ n (i-1)))+η
  let w := fun p : ℕ => 1/((p : ℝ)*((1/2-δ)-log p/log N))
  let g := fun p => ∑ i ∈ range (n+1), if p ∈ P i then c i*w p else 0
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hm := (gamma5Gain_point_strictMono hNr hΔ a).monotone
  have haj (j : ℕ) : a ≤ gamma5GainPoint N Δ a j := by
    simpa only [gamma5GainPoint,Nat.cast_zero,zero_mul,add_zero] using hm (Nat.zero_le j)
  have hc (i : ℕ) (hi : i ∈ range (n+1)) : 0 ≤ c i := by
    exact add_nonneg (effective_slab_nonneg hδ hδhi (node_mem hδhi
      (by have := mem_range.mp hi; omega))) hη
  have hpw (i : ℕ) (hi : i ∈ range (n+1)) (p : ℕ) (hp : p ∈ P i) : 0 ≤ w p := by
    have ht := closed_coordinate hN hp
    have htop : clippedNode δ n (i+1) ≤ (1/2-δ)/2 := by
      apply max_le _ (node_mem hδhi (by have := mem_range.mp hi; omega)).2
      exact had.trans ((haj m).trans hend)
    have hpp := (mem_primesIcc (rpow_nonneg hN0.le _)).mp hp
    dsimp [w]
    apply div_nonneg (by norm_num)
    exact mul_nonneg (Nat.cast_nonneg p) (by linarith [ht.2])
  have hterm (i : ℕ) (hi : i ∈ range (n+1)) (p : ℕ) :
      0 ≤ (if p ∈ P i then c i*w p else 0) := by
    split_ifs with hp
    · exact mul_nonneg (hc i hi) (hpw i hi p hp)
    · exact le_rfl
  have hpoint (j : ℕ) (hj : j ∈ range m) (p : ℕ)
      (hp : p ∈ primeWindow N ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) :
      (effective δ (argument δ (sample (fullGrid δ n) (gamma5GainPoint N Δ a j)))+η)*w p ≤ g p := by
    have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
    have ht := closed_coordinate hN (window_subset_closed hp)
    have htlo := ha.trans ((haj j).trans ht.1)
    have hthi := ht.2.trans ((hm hjm).trans hend)
    obtain ⟨i,hi,hlo,hhi⟩ := point_cover (mesh_pos hδhi n) (by omega : 0 < n+1)
      htlo (by change log (p : ℝ)/log N ≤ coarseNode δ n (n+1); simpa only [node_end] using hthi)
    have hlag := lagged_sample_le hδ hδhi (mesh_pos hδhi n)
      (by change coarseNode δ n (n+1) ≤ (1/2-δ)/2; rw [node_end])
      (mem_range.mp hi) (ha.trans (haj j)) ht.1
      (show log (p : ℝ)/log N-gamma5GainPoint N Δ a j ≤ coarseMesh δ n by
        have he : gamma5GainPoint N Δ a (j+1) = gamma5GainPoint N Δ a j + gamma5GainStep N Δ := by
          simp only [gamma5GainPoint,Nat.cast_add,Nat.cast_one]; ring
        linarith [ht.2]) hlo hhi
    have hpi : p ∈ P i := by
      apply (mem_primesIcc (rpow_nonneg hN0.le _)).mpr
      refine ⟨(mem_primeWindow.mp hp).1,?_,?_⟩
      · have htclip : clippedNode δ n i ≤ log (p : ℝ)/log N :=
          max_le (had.trans ((haj j).trans ht.1)) hlo
        have hlog := (le_div_iff₀ (log_pos hNr)).mp htclip
        rw [← log_rpow hN0] at hlog
        exact (log_le_log_iff (rpow_pos_of_pos hN0 _) (by exact_mod_cast (mem_primeWindow.mp hp).1.pos)).mp hlog
      · have htclip : log (p : ℝ)/log N ≤ clippedNode δ n (i+1) :=
          hhi.trans (le_max_right _ _)
        have hlog := (div_le_iff₀ (log_pos hNr)).mp htclip
        rw [← log_rpow hN0] at hlog
        exact (log_le_log_iff (by exact_mod_cast (mem_primeWindow.mp hp).1.pos) (rpow_pos_of_pos hN0 _)).mp hlog
    have hh : (effective δ (argument δ (sample (fullGrid δ n) (gamma5GainPoint N Δ a j)))+η)*w p ≤ c i*w p :=
      mul_le_mul_of_nonneg_right (by
        change effective δ (argument δ (sample (fullGrid δ n) (gamma5GainPoint N Δ a j))) ≤
          effective δ (argument δ (coarseNode δ n (i-1))) at hlag
        exact add_le_add hlag (le_refl η)) (hpw i hi p hpi)
    apply hh.trans
    have hs := single_le_sum (fun k hk => hterm k hk p) hi
    simpa only [ite_eq_left hpi] using hs
  calc
    _ ≤ ∑ j ∈ range m, ∑ p ∈ primeWindow N
        ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1)), g p :=
      sum_le_sum (fun j hj => sum_le_sum (fun p hp => hpoint j hj p hp))
    _ = ∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a m), g p :=
      (SingleUpperLowPacking.grid_sum hN hΔ a m g).symm
    _ ≤ coarsePrimeMass δ η n N := by
      dsimp only [g]
      rw [sum_comm]
      unfold coarsePrimeMass
      apply sum_le_sum
      intro i hi
      rw [mul_sum]
      change (∑ p ∈ _, if p ∈ P i then c i*w p else 0) ≤ ∑ p ∈ P i, c i*w p
      rw [← sum_filter]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact (mem_filter.mp hp).2
      · intro p hp _
        exact mul_nonneg (hc i hi) (hpw i hi p hp)

end Wu2008DoubleSieve.SingleUpperHFineCoarse

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHPackingEndpoint

namespace Wu2008DoubleSieve.SingleUpperHPackingEndpoint

open Finset Set Real MeasureTheory

open SingleUpperHSource SingleUpperHIntegral SingleUpperHPacking SingleUpperHFineCoarse

open SingleUpperHCoarseLimit SingleUpperHCoarseChoice SingleUpperLowQuadrature

open SingleUpperPrimePayment SingleUpperLowPacking

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem effective_integral_nonneg {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    0 ≤ ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t := by
  have hab : truncatedSixthLowerAlpha ≤ (1/2-δ)/2 := by
    norm_num [truncatedSixthLowerAlpha] at *; linarith
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  have ht' : t ∈ Icc (truncatedSixthLowerAlpha/2) ((1/2-δ)/2) :=
    ⟨(by norm_num [truncatedSixthLowerAlpha] : truncatedSixthLowerAlpha/2 ≤ truncatedSixthLowerAlpha).trans ht.1,ht.2⟩
  exact div_nonneg (effective_slab_nonneg hδ hδhi ht')
    (mul_nonneg (by norm_num [truncatedSixthLowerAlpha] at *; linarith [ht.1]) (by linarith [ht.2]))

theorem packing_prime_upper {δ η ρ : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 ≤ η) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ a : ℝ, ∀ m : ℕ,
      1 < Δ → truncatedSixthLowerAlpha/2 ≤ a → 1/15 ≤ a →
      truncatedSixthLowerAlpha-coarseMesh δ n ≤ a →
      gamma5GainPoint N Δ a m ≤ (1/2-δ)/2 →
      gamma5GainStep N Δ ≤ coarseMesh δ n →
      SingleUpperHPacking.packingMass (fullGrid δ n) N δ η Δ a m ≤
        (4*logarithmicIntegral N*wuSingularSeries N/log N)*(1+ρ)*coarsePrimeMass δ η n N := by
  obtain ⟨T,hT,hpay⟩ := denominator_payment hρ
  refine ⟨T,hT,?_⟩
  intro N hN Δ a m hΔ ha ha15 had hend hstep
  have hN2 : 2 ≤ N := by have := hT.trans hN; omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN2
  have hm := (gamma5Gain_point_strictMono hNr hΔ a).monotone
  have haj (j : ℕ) : a ≤ gamma5GainPoint N Δ a j := by
    simpa only [gamma5GainPoint,Nat.cast_zero,zero_mul,add_zero] using hm (Nat.zero_le j)
  have hpay' (j : ℕ) (p : ℕ) (hp : p ∈ primeWindow N
      ((N : ℝ)^gamma5GainPoint N Δ a j) ((N : ℝ)^gamma5GainPoint N Δ a (j+1))) :=
    hpay N hN p (mem_primeWindow.mp hp).1
      ((rpow_le_rpow_of_exponent_le hNr.le (ha15.trans (haj j))).trans (mem_primeWindow.mp hp).2.2.1)
  rw [SingleUpperHPacking.packing_exact hN2 hΔ (fun j _ p hp => (hpay' j p hp).1)]
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl (by exact_mod_cast hN2)
  have hnorm : 0 ≤ 4*logarithmicIntegral N*wuSingularSeries N/log N := by positivity
  rw [mul_assoc (4*logarithmicIntegral N*wuSingularSeries N/log N) (1+ρ)]
  apply mul_le_mul_of_nonneg_left _ hnorm
  calc
    _ ≤ (1+ρ)*(∑ j ∈ range m, ∑ p ∈ primeWindow N
        ((N : ℝ)^gamma5GainPoint N Δ a j) ((N : ℝ)^gamma5GainPoint N Δ a (j+1)),
        (effective δ (argument δ (sample (fullGrid δ n) (gamma5GainPoint N Δ a j)))+η)*
          (1/((p : ℝ)*((1/2-δ)-log p/log N)))) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have ht := closed_coordinate hN2 (window_subset_closed hp)
      have hjm : j+1 ≤ m := by have := mem_range.mp hj; omega
      have htend := ht.2.trans ((hm hjm).trans hend)
      have hs := sample_mem_le (fullGrid_anchor δ n) (ha.trans (haj j))
      have hcoef := add_nonneg (effective_slab_nonneg hδ hδhi
        (fullGrid_legal hδhi n _ hs.1)) hη
      have hd : 0 ≤ (1/2-δ)-log (p : ℝ)/log N := by linarith
      have h := mul_le_mul_of_nonneg_right (hpay' j p hp).2.1 (div_nonneg hcoef hd)
      convert h using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fine_sum_le hδ hδhi hη hN2 hΔ ha had hend hstep) (by positivity)

theorem packing_integral_upper {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      SingleUpperHPacking.packingMass (fullGrid δ n) N δ η Δ
        (packingStart N δ Δ) (packingSize N δ Δ) ≤
      (4*(∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t)+ε)*
        truncatedSixthMassScale N := by
  let I := ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t
  have hI : 0 ≤ I := effective_integral_nonneg hδ hδhi
  obtain ⟨ρ,hρ,hbudget⟩ := SingleUpperLowEndpoint.scalar_budget I 1 ε hε
  obtain ⟨n,η,hη,hma,hmb,TC,hTC,hCoarse⟩ := coarse_prime_upper hδ hδhi hρ
  obtain ⟨TP,_,hPrime⟩ := packing_prime_upper (n := n) hδ hδhi hη.le hρ
  obtain ⟨TM,_,hMesh⟩ := mesh_small (mesh_pos hδhi n)
  obtain ⟨TI,_,hLi⟩ := trueLi_upper hρ
  refine ⟨n,η,hη,max TC (max TP (max TM TI)),hTC.trans (le_max_left _ _),?_⟩
  intro N hN Δ hΔlo hΔhi
  have hNC : TC ≤ N := (le_max_left _ _).trans hN
  have htail := (le_max_right TC (max TP (max TM TI))).trans hN
  have hNP : TP ≤ N := (le_max_left _ _).trans htail
  have htail' := (le_max_right TP (max TM TI)).trans htail
  have hNM : TM ≤ N := (le_max_left _ _).trans htail'
  have hNI : TI ≤ N := (le_max_right _ _).trans htail'
  have hN2 : 2 ≤ N := by have := hTC.trans hNC; omega
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlog := log_pos hNr
  have hΔ : 1 < Δ := by have := rpow_pos_of_pos hlog (-4 : ℝ); linarith
  have hmesh := hMesh N hNM Δ hΔlo hΔhi
  have hstart := packing_start_bounds hN2 hδhi hΔ
  have had : truncatedSixthLowerAlpha-coarseMesh δ n ≤ packingStart N δ Δ := by linarith [hstart.1]
  have ha : truncatedSixthLowerAlpha/2 ≤ packingStart N δ Δ := by linarith
  have ha15 : 1/15 ≤ packingStart N δ Δ := by linarith
  have hp := hPrime N hNP Δ (packingStart N δ Δ) (packingSize N δ Δ)
    hΔ ha ha15 had (by rw [packing_endpoint]) hmesh
  have hC : 0 ≤ wuSingularSeries N := (wuSingularSeries_pos N (by omega)).le
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl (by exact_mod_cast hN2)
  have hnorm0 : 0 ≤ 4*logarithmicIntegral N*wuSingularSeries N/log N := by positivity
  have hscale : 0 ≤ truncatedSixthMassScale N := by unfold truncatedSixthMassScale; positivity
  have hnorm : 4*logarithmicIntegral N*wuSingularSeries N/log N ≤
      4*(1+ρ)*truncatedSixthMassScale N := by
    calc
      _ = logarithmicIntegral N*(4*wuSingularSeries N/log N) := by ring
      _ ≤ ((1+ρ)*(N : ℝ)/log N)*(4*wuSingularSeries N/log N) :=
        mul_le_mul_of_nonneg_right (hLi N hNI) (by positivity)
      _ = _ := by unfold truncatedSixthMassScale; ring
  calc
    _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*(1+ρ)*coarsePrimeMass δ η n N := hp
    _ ≤ (4*logarithmicIntegral N*wuSingularSeries N/log N)*(1+ρ)*(I+ρ) :=
      mul_le_mul_of_nonneg_left (hCoarse N hNC) (by positivity)
    _ ≤ (4*(1+ρ)*truncatedSixthMassScale N)*(1+ρ)*(I+ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (by positivity)) (by positivity)
    _ = (4*(1+ρ)^2*(I+1*ρ))*truncatedSixthMassScale N := by ring
    _ ≤ (4*I+ε)*truncatedSixthMassScale N := mul_le_mul_of_nonneg_right hbudget hscale

end Wu2008DoubleSieve.SingleUpperHPackingEndpoint

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedElevenHIntegralCount

namespace Wu2008DoubleSieve.TruncatedElevenHIntegralCount

open Finset Set Real MeasureTheory

open SingleUpperHIntegral SingleUpperHPackingEndpoint SingleUpperHFineCoarse

open SingleUpperHAssembly SingleUpperClassicalAssembly SingleUpperClassicalLimit

open SingleUpperLowPacking SingleUpperCounts TruncatedElevenHPackedCount

open scoped Classical

theorem pair_coefficient {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    8*(∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), effectiveKernel δ t)+highCoefficient δ =
      Gdelta δ (1/3)+Gdelta δ truncatedSixthLowerSigma-gainH34 δ := by
  have hb := original_endpoint_bounds hδ.le
  have h1 := classical_integral_split hδ.le hδhi hb.1 le_rfl
  have h2 := classical_integral_split hδ.le hδhi hb.2.1 hb.2.2
  have hl := low_integral_split hδ hδhi
  dsimp [highCoefficient,gainH34]
  linarith only [h1,h2,hl]

theorem packed_pair_integral_upper {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ n : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ T : ℕ, 4 ≤ T ∧
      ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      packed34 (fullGrid δ n) N δ η Δ ≤
        (Gdelta δ (1/3)+Gdelta δ truncatedSixthLowerSigma-gainH34 δ+ε)*truncatedSixthMassScale N := by
  obtain ⟨n,η,hη,T,hT,hP⟩ := packing_integral_upper hδ hδhi (half_pos hε)
  refine ⟨n,η,hη,T,hT,?_⟩
  intro N hN Δ hΔlo hΔhi
  have hp := hP N hN Δ hΔlo hΔhi
  have hc := pair_coefficient hδ hδhi
  unfold packed34
  rw [← hc]
  linarith only [hp]

end Wu2008DoubleSieve.TruncatedElevenHIntegralCount

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixLowHJoin

namespace Wu2008DoubleSieve.HighSixLowHJoin

open Real SingleUpperCounts SingleUpperSplice SingleUpperLowPacking

open SingleUpperQuadrature SingleUpperHighQuadrature SingleUpperHAssembly

open SingleUpperClassicalLimit SingleUpperHPackingEndpoint SingleUpperHIntegral

open SingleUpperHFineCoarse

open scoped Classical

theorem actual_packed_pair_psi_upper {δ η ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (hε : 0 < ε) (Q : Finset ℝ)
    (hanchor : truncatedSixthLowerAlpha/2 ∈ Q)
    (hQ : ∀ q ∈ Q, truncatedSixthLowerAlpha/2 ≤ q ∧ q ≤ (1/2-δ)/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1+log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      (U N (1/3) : ℝ) + (U N truncatedSixthLowerSigma : ℝ) ≤
        packed34 Q N δ η Δ +
          (-4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ+ε)*
            truncatedSixthMassScale N := by
  obtain ⟨TL,hTL,hL⟩ := SingleUpperHPacking.low_packing_upper hδ hδhi hη Q hanchor hQ
  obtain ⟨T3,_,h3⟩ := HighSix.U3_high_psi_integral_upper hδ hδhi (half_pos hε)
  obtain ⟨T4,_,h4⟩ := actual_high_classical_upper hδ hδhi (half_pos hε)
  refine ⟨max TL (max T3 T4),hTL.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hΔlo hΔhi
  have hl1 := hL N (by omega) he Δ hΔlo hΔhi (1/3)
  have hl2 := hL N (by omega) he Δ hΔlo hΔhi truncatedSixthLowerSigma
  have hh3 := h3 N (by omega) he
  have hb := SingleUpperClassicalAssembly.original_endpoint_bounds hδ.le
  have hh4 := h4 N (by omega) he truncatedSixthLowerSigma hb.2.1 hb.2.2
  rw [count_split (δ := δ),count_split (δ := δ)]
  change lowCount N δ (1/3) + highCount N δ (1/3) +
    (lowCount N δ truncatedSixthLowerSigma + highCount N δ truncatedSixthLowerSigma) ≤ _
  unfold packed34 highCoefficient
  nlinarith only [hl1,hl2,hh3,hh4]

theorem actual_pair_integral_psi_upper {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (U N (1/3) : ℝ)+(U N truncatedSixthLowerSigma : ℝ) ≤
        (Gdelta δ (1/3)+Gdelta δ truncatedSixthLowerSigma-gainH34 δ-
          4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ+ε)*
            truncatedSixthMassScale N := by
  obtain ⟨n,η,hη,TP,hTP,hP⟩ :=
    TruncatedElevenHIntegralCount.packed_pair_integral_upper hδ hδhi (half_pos hε)
  obtain ⟨TU,_,hU⟩ := actual_packed_pair_psi_upper hδ hδhi hη (half_pos hε)
    (fullGrid δ n) (fullGrid_anchor δ n) (fullGrid_legal hδhi n)
  refine ⟨max TP TU,hTP.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hNP := (le_max_left TP TU).trans hN
  have hNU := (le_max_right TP TU).trans hN
  have hlog : 0 < log (N : ℝ) := log_pos (by
    exact_mod_cast (show 1 < N by have := hTP.trans hNP; omega))
  have hpΔ := rpow_pos_of_pos hlog (-4 : ℝ)
  have hp := hP N hNP (1+log (N : ℝ)^(-4 : ℝ)) le_rfl (by linarith)
  have hu := hU N hNU he (1+log (N : ℝ)^(-4 : ℝ)) le_rfl (by linarith)
  linarith only [hp,hu]

end Wu2008DoubleSieve.HighSixLowHJoin

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixLowHMother

namespace Wu2008DoubleSieve.HighSixLowHMother

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open TruncatedElevenSignedLower SingleUpperHIntegral

open scoped Classical

theorem first_six_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) := by
  obtain ⟨TP, hTP, hP⟩ := first_second_fifth_sixth_actual_lower (half_pos hε)
  obtain ⟨TS, _hTS, hS⟩ :=
    HighSixLowHJoin.actual_pair_integral_psi_upper hδ hδhi (half_pos hε)
  refine ⟨max TP TS, hTP.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hp := hP N ((le_max_left _ _).trans hN) he
  have hs := hS N ((le_max_right _ _).trans hN) he
  unfold truncatedSixthMassScale at hs
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (Gdelta δ (1/3) + Gdelta δ truncatedSixthLowerSigma - gainH34 δ -
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ + ε/2)*
          (wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ _ := by linarith only [hp, hs]

theorem first_six_sub_ninth_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) -
        (variableS3Main N ((N : ℝ)^truncatedSixthLowerBeta)
          ((N : ℝ)^truncatedSixthLowerSigma) : ℝ) := by
  obtain ⟨T6, _hT6, h6⟩ := first_six_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T9, hT9, h9⟩ := original_ninth_upper (half_pos hε)
  refine ⟨max T6 T9, hT9.trans (le_max_right _ _), ?_⟩
  intro N hN he
  have hs := h6 N ((le_max_left _ _).trans hN) he
  have hn := h9 N ((le_max_right _ _).trans hN) he
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (8*J9 + ε/2)*wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := sub_le_sub hs hn

theorem truncated_fixed_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let u := (N : ℝ)^truncatedSixthLowerSigma
      let v := (N : ℝ)^(1/3 : ℝ)
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*(lowerS2 N w u : ℝ) - (lowerS3 N z v : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T, hT, h⟩ := first_six_sub_ninth_actual_lower hδ hδhi hε
  refine ⟨T, hT, ?_⟩
  intro N hN he
  dsimp only
  rw [fixed_expression_literal]
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
    (sub_le_sub_right (h N hN he) _) _) _) _

theorem truncated_fixed_physical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ :=
    SeventhEighth.fixed_weighted_switching_epsilon (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  dsimp only
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  dsimp only at ha
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  have hz : SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha := rfl
  have hw : SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta := rfl
  have hu : SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma := rfl
  have hv : SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) := rfl
  rw [hz, hw, hu, hv] at hb
  push_cast at hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_all_physical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_physical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ := TruncatedFourPhysical.original_sums_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  dsimp only at ha hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_seventh_eighth_classical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
        16*SeventhEighth.J7 - 8*SeventhEighth.J8 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_all_physical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ := SeventhEighth.seventh_eighth_weighted_classical_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_classical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
        16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
        8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_seventh_eighth_classical_lower hδ hδhi
      (half_pos hε)
  obtain ⟨T2, _, h2⟩ := FourClassical.physical10_physical11_sum_classical_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

end Wu2008DoubleSieve.HighSixLowHMother

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixLowHActualCount

namespace Wu2008DoubleSieve.HighSixLowHMother

open Real SingleUpperClassicalLimit SingleUpperHIntegral

open TruncatedElevenClassicalCountLower

noncomputable def psiCoefficient (δ : ℝ) : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
    truncatedSixthLowerF6lin + 47/481250 -
    Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
    4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

theorem actual_count_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (psiCoefficient δ - ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
        4 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨T1, hT1, hmain⟩ :=
    truncated_fixed_classical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, herror⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨T3, _, hcutoff⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hN1 : T1 ≤ N := (le_max_left _ _).trans hN
  have hN23 : max T2 T3 ≤ N := (le_max_right _ _).trans hN
  have hN2 : T2 ≤ N := (le_max_left _ _).trans hN23
  have hN3 : T3 ≤ N := (le_max_right _ _).trans hN23
  have hm := hmain N hN1 he
  change (psiCoefficient δ - ε / 2) * wuSingularSeries N * N /
    log N ^ (2 : ℕ) ≤ (truncatedSixthFixedExpression N : ℝ) at hm
  have hp := herror N hN2
  have hf := truncatedSixth_fixed_le_count (by omega : 4 ≤ N) he (hcutoff N hN3)
  ring_nf at hm hp ⊢
  linarith only [hm, hp, hf]

end Wu2008DoubleSieve.HighSixLowHMother

end

section

-- Source: JointHMother

namespace Wu2008DoubleSieve.JointHMother

open Finset Real SingleUpperCounts SingleUpperClassicalLimit

open TruncatedElevenSignedLower SingleUpperHIntegral

open scoped Classical

theorem first_six_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) := by
  obtain ⟨TP, hTP, hP⟩ := JointHPositive.first_second_fifth_sixth_actual_lower (half_pos hε)
  obtain ⟨TS, _hTS, hS⟩ :=
    HighSixLowHJoin.actual_pair_integral_psi_upper hδ hδhi (half_pos hε)
  refine ⟨max TP TS, hTP.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hp := hP N ((le_max_left _ _).trans hN) he
  have hs := hS N ((le_max_right _ _).trans hN) he
  unfold truncatedSixthMassScale at hs
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (Gdelta δ (1/3) + Gdelta δ truncatedSixthLowerSigma - gainH34 δ -
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ + ε/2)*
          (wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ _ := by linarith only [hp, hs]

theorem first_six_sub_ninth_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (fifthPairCount N : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) -
        (U N (1/3) : ℝ) - (U N truncatedSixthLowerSigma : ℝ) -
        (variableS3Main N ((N : ℝ)^truncatedSixthLowerBeta)
          ((N : ℝ)^truncatedSixthLowerSigma) : ℝ) := by
  obtain ⟨T6, _hT6, h6⟩ := first_six_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T9, hT9, h9⟩ := original_ninth_upper (half_pos hε)
  refine ⟨max T6 T9, hT9.trans (le_max_right _ _), ?_⟩
  intro N hN he
  have hs := h6 N ((le_max_left _ _).trans hN) he
  have hn := h9 N ((le_max_right _ _).trans hN) he
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - ε/2)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        (8*J9 + ε/2)*wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := sub_le_sub hs hn

theorem truncated_fixed_actual_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let u := (N : ℝ)^truncatedSixthLowerSigma
      let v := (N : ℝ)^(1/3 : ℝ)
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*(lowerS2 N w u : ℝ) - (lowerS3 N z v : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T, hT, h⟩ := first_six_sub_ninth_actual_lower hδ hδhi hε
  refine ⟨T, hT, ?_⟩
  intro N hN he
  dsimp only
  rw [fixed_expression_literal]
  exact sub_le_sub_right (sub_le_sub_right (sub_le_sub_right
    (sub_le_sub_right (h N hN he) _) _) _) _

theorem truncated_fixed_physical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      let z := (N : ℝ)^truncatedSixthLowerAlpha
      let w := (N : ℝ)^truncatedSixthLowerBeta
      let V := (N : ℝ)^truncatedSixthLowerLambda
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((∑ t ∈ s3DistinctQuadruples N (orderedTriples (primeWindow N z w)),
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) -
        ((∑ t ∈ s3Upsilon11Range N z w V,
          sieveCount N (t.1*t.2.1*t.2.2.1*t.2.2.2) N (t.2.1 : ℝ)) : ℤ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_actual_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ :=
    SeventhEighth.fixed_weighted_switching_epsilon (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  dsimp only
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  dsimp only at ha
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  have hz : SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha := rfl
  have hw : SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta := rfl
  have hu : SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma := rfl
  have hv : SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) := rfl
  rw [hz, hw, hu, hv] at hb
  push_cast at hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_all_physical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        2*((SeventhEighth.physicalT7 N).card : ℝ) -
        ((SeventhEighth.physicalT8 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_physical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ := TruncatedFourPhysical.original_sums_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  dsimp only at ha hb
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_seventh_eighth_classical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
        16*SeventhEighth.J7 - 8*SeventhEighth.J8 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) -
        ((TruncatedFourPhysical.Physical10 N).card : ℝ) -
        ((TruncatedFourPhysical.Physical11 N).card : ℝ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_all_physical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, h2⟩ := SeventhEighth.seventh_eighth_weighted_classical_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

theorem truncated_fixed_classical_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
        truncatedSixthLowerF6lin + 47/481250 -
        Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
        4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
        16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
        8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11 - ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
      (truncatedSixthFixedExpression N : ℝ) := by
  obtain ⟨T1, hT1, h1⟩ :=
    truncated_fixed_seventh_eighth_classical_lower hδ hδhi
      (half_pos hε)
  obtain ⟨T2, _, h2⟩ := FourClassical.physical10_physical11_sum_classical_upper (half_pos hε)
  refine ⟨max T1 T2, hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have ha := h1 N ((le_max_left T1 T2).trans hN) he
  have hb := h2 N ((le_max_right T1 T2).trans hN) he
  ring_nf at ha hb ⊢
  linarith only [ha, hb]

end Wu2008DoubleSieve.JointHMother

end

section

-- Source: JointHMotherCount

namespace Wu2008DoubleSieve.JointHMother

open Real SingleUpperClassicalLimit SingleUpperHIntegral

open TruncatedElevenClassicalCountLower

noncomputable def psiCoefficient (δ : ℝ) : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + (8*BaseHGain.originalGain+fifthHGain) + fifthPairFlin +
    truncatedSixthLowerF6lin + 47/481250 -
    Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma + gainH34 δ +
    4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

theorem actual_count_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (psiCoefficient δ - ε) * wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
        4 * ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨T1, hT1, hmain⟩ :=
    truncated_fixed_classical_lower hδ hδhi (half_pos hε)
  obtain ⟨T2, _, herror⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨T3, _, hcutoff⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max T1 (max T2 T3), hT1.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hN1 : T1 ≤ N := (le_max_left _ _).trans hN
  have hN23 : max T2 T3 ≤ N := (le_max_right _ _).trans hN
  have hN2 : T2 ≤ N := (le_max_left _ _).trans hN23
  have hN3 : T3 ≤ N := (le_max_right _ _).trans hN23
  have hm := hmain N hN1 he
  change (psiCoefficient δ - ε / 2) * wuSingularSeries N * N /
    log N ^ (2 : ℕ) ≤ (truncatedSixthFixedExpression N : ℝ) at hm
  have hp := herror N hN2
  have hf := truncatedSixth_fixed_le_count (by omega : 4 ≤ N) he (hcutoff N hN3)
  ring_nf at hm hp ⊢
  linarith only [hm, hp, hf]

end Wu2008DoubleSieve.JointHMother

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPrimeDeltaLimit

namespace Wu2008DoubleSieve.HighSixDeltaLimit

open Set Real Filter MeasureTheory

open scoped Topology

noncomputable def regularPrimeKernel (δ t : ℝ) : ℝ :=
  1 / (max (1/10 : ℝ) t * max (1/10 : ℝ) (1/2-δ-t))

theorem regularPrimeKernel_continuous :
    Continuous (Function.uncurry regularPrimeKernel) := by
  have hfirst : Continuous (fun x : ℝ × ℝ => max (1 / 10 : ℝ) x.2) :=
    continuous_const.max continuous_snd
  have hsecond : Continuous (fun x : ℝ × ℝ => max (1 / 10 : ℝ) (1 / 2 - x.1 - x.2)) :=
    continuous_const.max ((continuous_const.sub continuous_fst).sub continuous_snd)
  change Continuous (fun x : ℝ × ℝ => 1 / (max (1 / 10 : ℝ) x.2 *
    max (1 / 10 : ℝ) (1 / 2 - x.1 - x.2)))
  refine continuous_const.div (hfirst.mul hsecond) (fun x => ?_)
  have hpos : (0 : ℝ) < 1 / 10 := by norm_num
  exact (mul_pos (hpos.trans_le (le_max_left _ _)) (hpos.trans_le (le_max_left _ _))).ne'

theorem regularPrimeKernel_eq {δ t : ℝ} (hδ : δ ≤ 1/100)
    (ht : t ∈ Icc HighSix.left HighSix.right) :
    regularPrimeKernel δ t = 1/(t*(1/2-δ-t)) := by
  have h1 : (1/10 : ℝ) ≤ t := by norm_num [HighSix.left] at ht; linarith [ht.1]
  have h2 : (1/10 : ℝ) ≤ 1/2-δ-t := by
    norm_num [HighSix.right] at ht; linarith [ht.2]
  simp only [regularPrimeKernel, max_eq_right h1, max_eq_right h2]

theorem prime_kernel_integrable {δ : ℝ} (hδ : δ ≤ 1/100) :
    IntervalIntegrable (fun t : ℝ => 1/(t*(1/2-δ-t))) volume
      HighSix.left HighSix.right := by
  have hle : HighSix.left ≤ HighSix.right := by
    norm_num [HighSix.left, HighSix.right]
  have htcont : ContinuousOn (fun t : ℝ => (1 / 2 - δ) - t) (uIcc HighSix.left HighSix.right) :=
    (continuousOn_const (c := (1 / 2 : ℝ) - δ)).sub continuousOn_id
  have hden : ContinuousOn (fun t : ℝ => t * ((1 / 2 - δ) - t))
      (uIcc HighSix.left HighSix.right) :=
    continuousOn_id.mul htcont
  apply ContinuousOn.intervalIntegrable
  refine continuousOn_const.div hden (fun t ht => ?_)
  rw [uIcc_of_le hle] at ht
  have ht₀ : 0 < t := (show 0 < HighSix.left by norm_num [HighSix.left]).trans_le ht.1
  have ht₁ : 0 < (1 / 2 - δ) - t := by
    have hright := ht.2
    norm_num [HighSix.right] at hright
    linarith
  exact (mul_pos ht₀ ht₁).ne'

noncomputable def primeExtension (δ : ℝ) : ℝ :=
  ∫ t in HighSix.left..HighSix.right, regularPrimeKernel δ t

theorem primeExtension_continuous : Continuous primeExtension :=
  gamma5Gain_moving_integral regularPrimeKernel_continuous continuous_const continuous_const

theorem primeExtension_eq {δ : ℝ} (hδ : δ ≤ 1/100) :
    primeExtension δ = HighSix.primeIntegral δ := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num [HighSix.left, HighSix.right])] at ht
  exact regularPrimeKernel_eq hδ ht

theorem primeIntegral_right_limit :
    Tendsto HighSix.primeIntegral (𝓝[>] (0 : ℝ)) (𝓝 (HighSix.primeIntegral 0)) := by
  have h := primeExtension_continuous.continuousAt.tendsto (x := (0 : ℝ))
  rw [primeExtension_eq (by norm_num)] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1/100 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/100)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with δ hδ
  exact primeExtension_eq hδ.le

theorem primeIntegral_close {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ ∀ δ : ℝ,
      0 < δ → δ < a → |HighSix.primeIntegral δ-HighSix.primeIntegral 0| < ε := by
  obtain ⟨a, ha, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp primeIntegral_right_limit ε hε
  refine ⟨min a (1/100), lt_min ha (by norm_num), min_le_right _ _, ?_⟩
  intro δ hδ hδa
  apply hb hδ
  simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using
    hδa.trans_le (min_le_left a (1/100))

end Wu2008DoubleSieve.HighSixDeltaLimit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPsiDeltaLimit

namespace Wu2008DoubleSieve.HighSixDeltaLimit

open Real Set Filter SingleUpperClassicalLimit

open scoped Topology

noncomputable def localGain (δ : ℝ) : ℝ :=
  4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ

noncomputable def localGainOne : ℝ :=
  4*firstFunctionalGainPsiOne HighSix.s HighSix.S*HighSix.primeIntegral 0

noncomputable def sourcePenalty (δ : ℝ) : ℝ :=
  4*(2*δ/(1-2*δ))*omega3XIntegralEnvelope HighSix.s HighSix.S*HighSix.primeIntegral δ

noncomputable def limitCoefficient : ℝ :=
  TruncatedElevenClassicalCountLower.classicalCoefficient+localGainOne

theorem penalty_factor_right_limit :
    Tendsto (fun δ : ℝ => 2*δ/(1-2*δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun δ : ℝ => 2*δ/(1-2*δ)) 0 :=
    (by fun_prop : ContinuousAt (fun δ : ℝ => 2*δ) 0).div
      (by fun_prop) (by norm_num)
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [mul_zero, sub_zero, zero_div] using h

theorem sourcePenalty_right_limit :
    Tendsto sourcePenalty (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := ((penalty_factor_right_limit.const_mul 4).mul_const
    (omega3XIntegralEnvelope HighSix.s HighSix.S)).mul primeIntegral_right_limit
  change Tendsto (fun δ => 4*(2*δ/(1-2*δ))*omega3XIntegralEnvelope HighSix.s HighSix.S*
    HighSix.primeIntegral δ) (𝓝[>] (0 : ℝ)) (𝓝 0)
  simpa only [mul_zero, zero_mul] using h

theorem sourcePenalty_close {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 0 < δ → δ < a → |sourcePenalty δ| < ε := by
  obtain ⟨a, ha, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp sourcePenalty_right_limit ε hε
  refine ⟨a, ha, ?_⟩
  intro δ hδ hδa
  simpa only [Real.dist_eq, sub_zero] using
    hb hδ (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hδ] using hδa)

theorem localGain_abs_budget {δ : ℝ} (hδhi : δ ≤ 1/100) :
    |localGain δ-localGainOne| ≤
      4*|firstFunctionalGainPsiOne HighSix.s HighSix.S| *
        |HighSix.primeIntegral δ-HighSix.primeIntegral 0| + |sourcePenalty δ| := by
  have he : localGain δ-localGainOne =
      (4*firstFunctionalGainPsiOne HighSix.s HighSix.S)*
        (HighSix.primeIntegral δ-HighSix.primeIntegral 0)-sourcePenalty δ := by
    unfold localGain localGainOne sourcePenalty
    rw [HighSix.psi_source_penalty hδhi]
    ring
  rw [he]
  calc
    _ ≤ |(4*firstFunctionalGainPsiOne HighSix.s HighSix.S)*
        (HighSix.primeIntegral δ-HighSix.primeIntegral 0)|+|sourcePenalty δ| := abs_sub _ _
    _ = _ := by rw [abs_mul, abs_mul]; norm_num

theorem localGain_close {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ ∀ δ : ℝ,
      0 < δ → δ < a → |localGain δ-localGainOne| < ε := by
  let η := ε/(8*(|firstFunctionalGainPsiOne HighSix.s HighSix.S|+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨a, ha, ha1, hA⟩ := primeIntegral_close hη
  obtain ⟨b, hb, hB⟩ := sourcePenalty_close (half_pos hε)
  refine ⟨min a b, lt_min ha hb, (min_le_left _ _).trans ha1, ?_⟩
  intro δ hδ hδab
  have hδa := hδab.trans_le (min_le_left a b)
  have hδb := hδab.trans_le (min_le_right a b)
  have hp := hA δ hδ hδa
  have hq := hB δ hδ hδb
  have hηeq : 8*(|firstFunctionalGainPsiOne HighSix.s HighSix.S|+1)*η = ε := by
    dsimp [η]; field_simp
  have hpay := mul_le_mul_of_nonneg_left hp.le
    (show 0 ≤ 4*|firstFunctionalGainPsiOne HighSix.s HighSix.S| by positivity)
  have hbudget := localGain_abs_budget (hδa.le.trans ha1)
  nlinarith only [hbudget, hpay, hq, hηeq, hη.le]

theorem coefficient_difference (δ : ℝ) :
    HighSixPsiMother.psiCoefficient δ-limitCoefficient =
      -(Gdelta δ (1/3)-Glin (1/3))-
      (Gdelta δ truncatedSixthLowerSigma-Glin truncatedSixthLowerSigma)+
      (localGain δ-localGainOne) := by
  unfold HighSixPsiMother.psiCoefficient limitCoefficient
    TruncatedElevenClassicalCountLower.classicalCoefficient localGain
  ring

theorem coefficient_close {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ ∀ δ : ℝ,
      0 < δ → δ < a → |HighSixPsiMother.psiCoefficient δ-limitCoefficient| < ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨a, ha, ha1, hA⟩ := Gdelta_close
    (by norm_num [truncatedSixthLowerAlpha] : truncatedSixthLowerAlpha ≤ (1/3 : ℝ)) le_rfl he
  obtain ⟨b, hb, _, hB⟩ := Gdelta_close
    (by norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerSigma] :
      truncatedSixthLowerAlpha ≤ truncatedSixthLowerSigma)
    (by norm_num [truncatedSixthLowerSigma, truncatedSixthLowerAlpha] : truncatedSixthLowerSigma ≤ (1/3 : ℝ)) he
  obtain ⟨c, hc, _, hC⟩ := localGain_close he
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), (min_le_left _ _).trans ha1, ?_⟩
  intro δ hδ hδabc
  have hδa := hδabc.trans_le (min_le_left a (min b c))
  have hδbc := hδabc.trans_le (min_le_right a (min b c))
  have h1 := hA δ hδ hδa
  have h2 := hB δ hδ (hδbc.trans_le (min_le_left b c))
  have h3 := hC δ hδ (hδbc.trans_le (min_le_right b c))
  rw [coefficient_difference]
  apply lt_of_le_of_lt (abs_add_le _ _)
  have hsub := abs_sub (-(Gdelta δ (1/3)-Glin (1/3)))
    (Gdelta δ truncatedSixthLowerSigma-Glin truncatedSixthLowerSigma)
  rw [abs_neg] at hsub
  linarith only [hsub, h1, h2, h3]

end Wu2008DoubleSieve.HighSixDeltaLimit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GCurvatureIntegral

namespace Wu2008DoubleSieve.GCurvatureChord

open Real Set MeasureTheory SharpLogRecurrence

open scoped Interval

open VariableGIntegral (a s c logCoefficient linearCoefficient)

open GConvexChord (geometry endpoint)

noncomputable def deficitPrimitive (t : ℝ) : ℝ :=
  (-t^3/3+(c 4+c 5)*t^2/2-c 4*c 5*t)/(9*a^2)

theorem deficit_derivative (t : ℝ) : HasDerivAt deficitPrimitive (deficit t) t := by
  convert (((((hasDerivAt_id t).pow 3).neg.div_const 3).add
    (((hasDerivAt_id t).pow 2).const_mul (c 4+c 5) |>.div_const 2)).sub
    ((hasDerivAt_id t).const_mul (c 4*c 5))).div_const (9*a^2) using 1 <;>
    first | rfl | (dsimp [deficit]; ring)

theorem deficit_integrable (x y : ℝ) : IntervalIntegrable deficit volume x y := by
  apply Continuous.intervalIntegrable
  unfold deficit
  fun_prop

theorem deficit_integral_eq : (∫ t in c 5..c 4, deficit t) = a/54 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deficit_derivative t)
    (deficit_integrable _ _)]
  norm_num [deficitPrimitive,c,a,SharpSingleBalance.c,SharpSingleBalance.a,
    truncatedSixthLowerAlpha]

theorem integral_joint_upper :
    (∫ t in c 5..c 4, ClassicalSingleBounds.g t)+a/54 ≤ endpoint := by
  have hg := ClassicalSingleBounds.g_integrable geometry.2.1
    (geometry.2.2.2.1.trans geometry.2.2.2.2) geometry.2.2.1
  have h := intervalIntegral.integral_mono_on geometry.2.2.1
    (hg.add (deficit_integrable _ _)) GConvexChord.majorant_integrable
    (fun _ ht => pointwise_joint ht)
  rw [intervalIntegral.integral_add hg (deficit_integrable _ _),
    deficit_integral_eq,GConvexChord.majorant_integral_eq] at h
  exact h

noncomputable def deltaG : ℝ := 4*a/27

theorem full_G_upper :
    SingleUpperClassicalLimit.Glin (1/3)+SingleUpperClassicalLimit.Glin s ≤
      (8/a)*(42823/151875)*log (c 5/a)+8*endpoint+
      8*(VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4))+8*log (6*a/s)-deltaG := by
  have ha := geometry.1
  have h5 := geometry.2.1
  have h54 := geometry.2.2.1
  have h4s := geometry.2.2.2.1
  have hs := geometry.2.2.2.2
  have ha4 := h5.trans h54
  have hseg5 := SharpSingleBalance.g_segment (by norm_num : (0 : ℝ) < 5) le_rfl le_rfl
    (h54.trans (h4s.trans hs)) h5
  have hl5 : 0 ≤ log (c 5)-log a := sub_nonneg.mpr (log_le_log ha h5)
  have hq5 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right upper_five_div ha.le) hl5
  have hi5 := ClassicalSingleBounds.g_integrable h5 (h4s.trans hs) h54
  have hi0 := ClassicalSingleBounds.g_integrable le_rfl (h54.trans (h4s.trans hs)) h5
  have hi4 := ClassicalSingleBounds.g_integrable ha4 hs h4s
  have his := hi0.trans (hi5.trans hi4)
  have hih := ClassicalSingleBounds.g_integrable (ha4.trans h4s) le_rfl hs
  have he54 := intervalIntegral.integral_add_adjacent_intervals hi0 hi5
  have he43 := intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi5) hi4
  have hesh := intervalIntegral.integral_add_adjacent_intervals his hih
  have heh := ClassicalSingleBounds.high_integral_eq
  have hchord := integral_joint_upper
  have hcubic := VariableGIntegral.integral_upper
  have he1 : SingleUpperClassicalLimit.Glin (1/3) =
      4*∫ t in a..(1/3 : ℝ), ClassicalSingleBounds.g t := by
    simp only [SingleUpperClassicalLimit.Glin,SingleUpperClassicalLimit.Gdelta,sub_zero,
      ClassicalSingleBounds.g,a,ClassicalSingleBounds.a]
  have he2 : SingleUpperClassicalLimit.Glin s =
      4*∫ t in a..s, ClassicalSingleBounds.g t := by
    simp only [SingleUpperClassicalLimit.Glin,SingleUpperClassicalLimit.Gdelta,sub_zero,
      ClassicalSingleBounds.g,a,ClassicalSingleBounds.a]
  rw [he1,he2,log_div (ha.trans_le h5).ne' ha.ne']
  change (∫ t in s..(1/3 : ℝ), ClassicalSingleBounds.g t) = 2*log (6*a/s) at heh
  change (∫ t in a..c 5, ClassicalSingleBounds.g t) ≤
    (wuUpperCoefficient 5/5)/a*(log (c 5)-log a) at hseg5
  norm_num [a,ClassicalSingleBounds.a,truncatedSixthLowerAlpha] at hq5 hseg5 he54 he43 hesh heh ⊢
  dsimp [deltaG]
  linarith

theorem full_G_rational :
    SingleUpperClassicalLimit.Glin (1/3)+SingleUpperClassicalLimit.Glin s ≤ GConvexChord.rationalG-deltaG := by
  have h := full_G_upper
  rw [VariableGIntegral.endpoint] at h
  have h1 := log_upper (t := c 5/a)
    (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,a,truncatedSixthLowerAlpha])
  have h2 := log_upper (t := c 4/c 5)
    (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha])
  have h3 := log_upper (t := s/c 4)
    (by norm_num [s,c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha,truncatedSixthLowerSigma])
  have h4 := log_upper (t := (4/3 : ℝ)) (by norm_num)
  have h5 := log_upper (t := 6*a/s)
    (by norm_num [s,a,truncatedSixthLowerAlpha,truncatedSixthLowerSigma])
  have h6 := log_upper (t := (5/4 : ℝ)) (by norm_num)
  unfold GConvexChord.rationalG GConvexChord.endpoint at *
  norm_num [GConvexChord.m,GConvexChord.C,GConvexChord.r4,GConvexChord.r5,logCoefficient,linearCoefficient,a,truncatedSixthLowerAlpha] at h h1 h5 ⊢
  linarith

end Wu2008DoubleSieve.GCurvatureChord

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GCurvatureCount

namespace Wu2008DoubleSieve.GCurvatureChord

open Real SharpLogRecurrence

noncomputable def exactBalance : ℝ := SixthLogCubicCorrection.exactBalance+400/35829

noncomputable def exactQuarter : ℝ := exactBalance/4

end Wu2008DoubleSieve.GCurvatureChord

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase6ExactCount

namespace Wu2008DoubleSieve.HighSixPhase6

open Real

theorem original_scale_positive {N : ℕ} (hN : 512 ≤ N) :
    0 < wuSingularSeries N*N/log N^(2 : ℕ) := by
  have hs := wuSingularSeries_pos N (by omega : 0 < N)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  positivity

end Wu2008DoubleSieve.HighSixPhase6

end

section

-- Source: ParentPhase9HalfWeightCount

namespace Wu2008DoubleSieve.ParentPhase9HalfWeightCount

open Real SingleUpperHIntegral HighSixDeltaLimit ParentPhase9HalfWeight

noncomputable section

theorem same_mother_identity (δ : ℝ) :
    HighSixLowHMother.psiCoefficient δ = HighSixPsiMother.psiCoefficient δ + gainH34 δ := by
  unfold HighSixLowHMother.psiCoefficient HighSixPsiMother.psiCoefficient
  ring

end

end Wu2008DoubleSieve.ParentPhase9HalfWeightCount

end

section

-- Source: Phase10LogCount

namespace Wu2008DoubleSieve.Phase10

open Real SingleUpperHIntegral HighSixDeltaLimit

noncomputable section

theorem same_mother_delta_payment (g error : ℝ) (herror : 0 < error)
    (hH : ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → g-error*δ ≤ gainH34 δ/4)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (limitCoefficient+4*g-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
          4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha,ha1,hclose⟩ := coefficient_close he
  let δ : ℝ := min (a/2) (ε/(12*(error+1)))
  have hδ : 0 < δ := lt_min (half_pos ha) (div_pos hε (by positivity))
  have hδa : δ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hδhi : δ ≤ 1/100 := hδa.le.trans ha1
  have hδb : δ ≤ ε/(12*(error+1)) := min_le_right _ _
  have hpay : 12*(error+1)*δ ≤ ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 12*(error+1))).mp hδb
    nlinarith only [hh]
  have hbudget : 4*error*δ ≤ ε/3 := by nlinarith only [hpay,hδ]
  have hcoef := (abs_lt.mp (hclose δ hδ hδa)).1
  have hh := hH δ hδ hδhi
  obtain ⟨T,hT,hcount⟩ := HighSixLowHMother.actual_count_lower hδ hδhi he
  refine ⟨δ,hδ,hδhi,T,hT,?_⟩
  intro N hN heven
  have hm := hcount N hN heven
  rw [ParentPhase9HalfWeightCount.same_mother_identity] at hm
  have hc : limitCoefficient+4*g-ε ≤
      HighSixPsiMother.psiCoefficient δ+gainH34 δ-ε/3 := by
    linarith only [hcoef,hh,hbudget]
  have hs := (HighSixPhase6.original_scale_positive (show 512 ≤ N by omega)).le
  have hp := mul_le_mul_of_nonneg_right hc hs
  calc
    _ = (limitCoefficient+4*g-ε)*(wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ (HighSixPsiMother.psiCoefficient δ+gainH34 δ-ε/3)*
        (wuSingularSeries N*N/log N^(2 : ℕ)) := hp
    _ = (HighSixPsiMother.psiCoefficient δ+gainH34 δ-ε/3)*
        wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := hm

end

end Wu2008DoubleSieve.Phase10

end

section

-- Source: SecondCrossShapes

namespace Wu2008DoubleSieve.Phase11

open Real Set MeasureTheory HighSixPhase9

noncomputable section

def k3 : ℝ := 125/32292

def k4 : ℝ := 625/3616704

theorem square_reverse_integral (a b k : ℝ) :
    (∫ u in a..b, k*(b-u)^2) = k/3*(b-a)^3 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -(k/3)*(b-x)^3)
      (k*(b-u)^2) u := by
    intro u
    have hh := (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 3).const_mul (-(k/3))
    convert hh using 1 <;> first | rfl | (norm_num; ring)
  have hi : IntervalIntegrable (fun u : ℝ => k*(b-u)^2) volume a b :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable a b
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  calc
    _ = -(k/3)*(b-b)^3-(-(k/3)*(b-a)^3) := hf
    _ = _ := by ring

theorem cube_reverse_integral (a b k : ℝ) :
    (∫ u in a..b, k*(b-u)^3) = k/4*(b-a)^4 := by
  have hd : ∀ u : ℝ, HasDerivAt (fun x : ℝ => -(k/4)*(b-x)^4)
      (k*(b-u)^3) u := by
    intro u
    have hh := (((hasDerivAt_const u b).sub (hasDerivAt_id u)).pow 4).const_mul (-(k/4))
    convert hh using 1 <;> first | rfl | (norm_num; ring)
  have hi : IntervalIntegrable (fun u : ℝ => k*(b-u)^3) volume a b :=
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).intervalIntegrable a b
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  calc
    _ = -(k/4)*(b-b)^4-(-(k/4)*(b-a)^4) := hf
    _ = _ := by ring

theorem h_cubic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (4 : ℝ) (28/5)) :
    amplitude δ*k3*(28/5-s)^3 ≤ wuImprovementLimit false δ s := by
  have hc := wuImprovementLimit_lower_cross (s := s) (t := (28/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hn := wuImprovementLimit_nonneg false hδ (by linarith : δ < 1/2)
    (s := (28/5 : ℝ)) (by norm_num) (by norm_num)
  have hm : (∫ u in (s-1)..(23/5 : ℝ), (amplitude δ*(25/468)*(1/(23/5)))*(23/5-u)^2) ≤
      ∫ u in (s-1)..(23/5 : ℝ), wuImprovementLimit true δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable _ _)
      (wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := H_quadratic hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hp : 0 ≤ amplitude δ*(25/468)*(23/5-u)^2 :=
      mul_nonneg (mul_nonneg (amplitude_nonneg hδ hδhi) (by norm_num [k3]))
        (pow_nonneg (by linarith [hu.2]) _)
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    nlinarith only [hl,hh]
  rw [square_reverse_integral] at hm
  dsimp [k3,k4] at *
  nlinarith only [hc,hn,hm]

theorem H_quartic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (5 : ℝ) (33/5)) :
    amplitude δ*k4*(33/5-s)^4 ≤ wuImprovementLimit true δ s := by
  have hc := wuImprovementLimit_upper_cross (s := s) (t := (33/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hn := wuImprovementLimit_nonneg true hδ (by linarith : δ < 1/2)
    (s := (33/5 : ℝ)) (by norm_num) (by norm_num)
  have hm : (∫ u in (s-1)..(28/5 : ℝ), (amplitude δ*k3*(1/(28/5)))*(28/5-u)^3) ≤
      ∫ u in (s-1)..(28/5 : ℝ), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).intervalIntegrable _ _)
      (wuImprovementLimit_div_intervalIntegrable false hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := h_cubic hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hp : 0 ≤ amplitude δ*k3*(28/5-u)^3 :=
      mul_nonneg (mul_nonneg (amplitude_nonneg hδ hδhi) (by norm_num [k3]))
        (pow_nonneg (by linarith [hu.2]) _)
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    nlinarith only [hl,hh]
  rw [cube_reverse_integral] at hm
  dsimp [k3,k4] at *
  nlinarith only [hc,hn,hm]

end

end Wu2008DoubleSieve.Phase11

end

section

-- Source: DisjointTailGain

namespace Wu2008DoubleSieve.Phase11

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral

noncomputable section

def a0 : ℝ := 1/2-(33/5)*truncatedSixthLowerAlpha

def b0 : ℝ := 49/100-5*truncatedSixthLowerAlpha

def tailCoefficient (δ : ℝ) : ℝ := 16*amplitude δ*k4/truncatedSixthLowerAlpha^4

def Ctail : ℝ := 2*(16*k4/truncatedSixthLowerAlpha^4)*
  ((b0-a0)^5-(truncatedSixthLowerAlpha-a0)^5)/5

theorem Ctail_exact : Ctail =
    (596451289474909364593/1199841552000000000000000 : ℝ) := by
  norm_num [Ctail,k4,a0,b0,truncatedSixthLowerAlpha]

theorem Ctail_pos : 0 < Ctail := by rw [Ctail_exact]; norm_num

theorem tail_geometry {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    a0 < truncatedSixthLowerAlpha ∧ truncatedSixthLowerAlpha < b0 ∧
    b0 < shapeLeft δ ∧ shapeLeft δ ≤ (1/2-δ)/2 := by
  have hg := shape_geometry hδ hδhi
  refine ⟨by norm_num [a0,truncatedSixthLowerAlpha],
    by norm_num [b0,truncatedSixthLowerAlpha], ?_, hg.2.1⟩
  dsimp [b0,shapeLeft,truncatedSixthLowerAlpha]
  linarith

theorem tail_argument {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc truncatedSixthLowerAlpha b0) :
    argument δ t ∈ Icc (5 : ℝ) (33/5) := by
  constructor
  · apply (le_div_iff₀ (by norm_num [truncatedSixthLowerAlpha])).2
    dsimp [b0] at ht
    linarith [ht.2]
  · apply (div_le_iff₀ (by norm_num [truncatedSixthLowerAlpha])).2
    dsimp [truncatedSixthLowerAlpha] at *
    linarith [ht.1]

theorem kernel_tail_lower {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc truncatedSixthLowerAlpha b0) :
    tailCoefficient δ*(t-a0)^4 ≤ kernel δ t := by
  have hg := tail_geometry hδ hδhi
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num [truncatedSixthLowerAlpha]) ht.1
  have htHi : t ≤ (1/2-δ)/2 := ht.2.trans (hg.2.2.1.le.trans hg.2.2.2)
  have hct : 0 < (1/2-δ)-t := by linarith
  have hd : t*((1/2-δ)-t) ≤ (1/16 : ℝ) := by
    have hc : (1/2-δ)^2 ≤ (1/2 : ℝ)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith only [hc,sq_nonneg (t-(1/2-δ)/2)]
  have hH := H_quartic hδ hδhi (tail_argument hδ hδhi ht)
  have hp : 0 ≤ amplitude δ*k4*(33/5-argument δ t)^4 :=
    mul_nonneg (mul_nonneg (amplitude_nonneg hδ hδhi) (by norm_num [k4]))
      (pow_nonneg (by linarith [(tail_argument hδ hδhi ht).2]) _)
  have hk : 16*(amplitude δ*k4*(33/5-argument δ t)^4) ≤ kernel δ t := by
    unfold kernel
    apply (le_div_iff₀ (mul_pos ht0 hct)).2
    have hh := mul_le_mul_of_nonneg_left hd hp
    nlinarith only [hH,hh]
  have hid : 16*(amplitude δ*k4*(33/5-argument δ t)^4) =
      tailCoefficient δ*(t-((1/2-δ)-(33/5)*truncatedSixthLowerAlpha))^4 := by
    unfold argument tailCoefficient truncatedSixthLowerAlpha
    ring
  rw [hid] at hk
  have hc0 : 0 ≤ tailCoefficient δ := by
    unfold tailCoefficient k4
    have ha := amplitude_nonneg hδ hδhi
    positivity
  have hpow : (t-a0)^4 ≤ (t-((1/2-δ)-(33/5)*truncatedSixthLowerAlpha))^4 := by
    apply pow_le_pow_left₀ (by linarith [hg.1,ht.1])
    dsimp [a0]
    linarith
  exact (mul_le_mul_of_nonneg_left hpow hc0).trans hk

theorem quartic_integral (a b d k : ℝ) :
    (∫ t in a..b, k*(t-d)^4) = k/5*((b-d)^5-(a-d)^5) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (k/5)*(x-d)^5) (k*(t-d)^4) t := by
    intro t
    have hh := (((hasDerivAt_id t).sub (hasDerivAt_const t d)).pow 5).const_mul (k/5)
    convert hh using 1 <;> first | rfl | (norm_num; ring)
  have hi : IntervalIntegrable (fun t : ℝ => k*(t-d)^4) volume a b :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 4)).intervalIntegrable a b
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi
  calc
    _ = (k/5)*(b-d)^5-(k/5)*(a-d)^5 := hf
    _ = _ := by ring

theorem Ctail_identity (δ : ℝ) :
    Ctail*amplitude δ = 2*(tailCoefficient δ/5*
      ((b0-a0)^5-(truncatedSixthLowerAlpha-a0)^5)) := by
  unfold Ctail tailCoefficient
  ring

end

end Wu2008DoubleSieve.Phase11

end

section

-- Source: MiddleWindowGain

namespace Wu2008DoubleSieve.Phase12

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11

noncomputable section

def sB : ℝ := 51327/10000

def middleMass : ℝ := k4*(33/5-sB)^4

def Cmid : ℝ := 2*16*middleMass*(2/5)*truncatedSixthLowerAlpha

def Cfull : ℝ := Cgeo+Ctail+Cmid

theorem sB_domain : sB ∈ Icc (5 : ℝ) (33/5) := by norm_num [sB]

theorem middleMass_exact : middleMass =
    (1716769171734483/2143232000000000000 : ℝ) := by
  norm_num [middleMass,k4,sB]

theorem middleMass_pos : 0 < middleMass := by rw [middleMass_exact]; norm_num

theorem Cmid_exact : Cmid = (1716769171734483/2221928800000000000 : ℝ) := by
  norm_num [Cmid,middleMass,k4,sB,truncatedSixthLowerAlpha]

theorem Cmid_pos : 0 < Cmid := by rw [Cmid_exact]; norm_num

theorem Cfull_pos : 0 < Cfull := add_pos (add_pos Cgeo_pos Ctail_pos) Cmid_pos

theorem H_quartic_antitone {δ s r : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : 1 ≤ s) (hsr : s ≤ r) (hr : r ∈ Icc (5 : ℝ) (33/5)) :
    amplitude δ*k4*(33/5-r)^4 ≤ wuImprovementLimit true δ s := by
  exact (H_quartic hδ hδhi hr).trans
    (wuImprovementLimit_upper_antitone hδ (by linarith)
      ⟨hs,by linarith [hr.2]⟩ ⟨by linarith [hr.1],by linarith [hr.2]⟩ hsr)

theorem middle_argument {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc b0 (shapeLeft δ)) :
    argument δ t ∈ Icc (23/5 : ℝ) sB := by
  constructor
  · apply (le_div_iff₀ (by norm_num [truncatedSixthLowerAlpha])).2
    dsimp [shapeLeft] at ht
    linarith [ht.2]
  · apply (div_le_iff₀ (by norm_num [truncatedSixthLowerAlpha])).2
    dsimp [b0,sB,truncatedSixthLowerAlpha] at *
    linarith [ht.1]

theorem middle_width {δ : ℝ} (hδhi : δ ≤ 1/100) :
    (2/5)*truncatedSixthLowerAlpha ≤ shapeLeft δ-b0 := by
  dsimp [shapeLeft,b0]
  linarith

theorem kernel_middle_lower {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc b0 (shapeLeft δ)) :
    16*amplitude δ*middleMass ≤ kernel δ t := by
  have hg := tail_geometry hδ hδhi
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num [b0,truncatedSixthLowerAlpha]) ht.1
  have htHi : t ≤ (1/2-δ)/2 := ht.2.trans hg.2.2.2
  have hct : 0 < (1/2-δ)-t := by linarith
  have hd : t*((1/2-δ)-t) ≤ (1/16 : ℝ) := by
    have hc : (1/2-δ)^2 ≤ (1/2 : ℝ)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith only [hc,sq_nonneg (t-(1/2-δ)/2)]
  have harg := middle_argument hδ ht
  have hH := H_quartic_antitone hδ hδhi (by linarith [harg.1]) harg.2 sB_domain
  have he : amplitude δ*k4*(33/5-sB)^4 = amplitude δ*middleMass := by
    unfold middleMass
    ring
  rw [he] at hH
  have hp := mul_nonneg (amplitude_nonneg hδ hδhi) middleMass_pos.le
  unfold kernel
  apply (le_div_iff₀ (mul_pos ht0 hct)).2
  have hh := mul_le_mul_of_nonneg_left hd hp
  nlinarith only [hH,hh]

theorem middle_integral_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    (16*amplitude δ*middleMass)*((2/5)*truncatedSixthLowerAlpha) ≤
      ∫ t in b0..shapeLeft δ, kernel δ t := by
  have hg := tail_geometry hδ hδhi
  have hi := kernel_integrable hδ hδhi
    (show truncatedSixthLowerAlpha/2 ≤ b0 by norm_num [b0,truncatedSixthLowerAlpha])
    hg.2.2.1.le hg.2.2.2
  have hm := intervalIntegral.integral_mono_on hg.2.2.1.le intervalIntegrable_const hi
    (fun t ht => kernel_middle_lower hδ hδhi ht)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  have hp : 0 ≤ 16*amplitude δ*middleMass :=
    mul_nonneg (mul_nonneg (by norm_num) (amplitude_nonneg hδ hδhi)) middleMass_pos.le
  have hw := mul_le_mul_of_nonneg_left (middle_width hδhi) hp
  nlinarith only [hm,hw]

theorem Cmid_identity (δ : ℝ) : Cmid*amplitude δ =
    2*((16*amplitude δ*middleMass)*((2/5)*truncatedSixthLowerAlpha)) := by
  unfold Cmid
  ring

end

end Wu2008DoubleSieve.Phase12

end

section

-- Source: RetainedEndpointShapes

namespace Wu2008DoubleSieve.Phase13

open Real Set MeasureTheory HighSixPhase9

noncomputable section

def κh : ℝ := 128/8073

def κH : ℝ := 64/56511

theorem κh_pos : 0 < κh := by norm_num [κh]

theorem κH_pos : 0 < κH := by norm_num [κH]

theorem h_four_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*κh ≤ wuImprovementLimit false δ 4 := by
  have hh := Phase11.h_cubic hδ hδhi (s := 4) ⟨by norm_num,by norm_num⟩
  norm_num [Phase11.k3,κh] at *
  linarith only [hh]

theorem h_terminal_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*κh ≤ wuImprovementLimit false δ (18/5) := by
  have hc := wuImprovementLimit_lower_cross (s := (18/5 : ℝ)) (t := 4)
    hδ (by linarith) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at hc
  have hi : 0 ≤ ∫ v in (13/5 : ℝ)..3, wuImprovementLimit true δ v/v := by
    have hm : (∫ v in (13/5 : ℝ)..3, (0 : ℝ)) ≤
        ∫ v in (13/5 : ℝ)..3, wuImprovementLimit true δ v/v := by
      apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
          (by norm_num) (by norm_num) (by norm_num))
      intro v hv
      exact div_nonneg (wuImprovementLimit_nonneg true hδ (by linarith)
        (by linarith [hv.1]) (by linarith [hv.2])) (by linarith [hv.1])
    simpa only [intervalIntegral.integral_zero] using hm
  linarith only [hc,hi,h_four_lower hδ hδhi]

theorem H_terminal_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*κH ≤ wuImprovementLimit true δ (23/5) := by
  have hh := Phase12.H_quartic_antitone hδ hδhi (s := (23/5 : ℝ)) (r := 5)
    (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩
  norm_num [Phase11.k4,κH] at *
  linarith only [hh]

theorem h_retained_linear {δ u : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hu : u ∈ Icc (2 : ℝ) (18/5)) :
    amplitude δ*(κh+(5/13)*(18/5-u)) ≤ wuImprovementLimit false δ u := by
  have hc := wuImprovementLimit_lower_cross (s := u) (t := (18/5 : ℝ))
    hδ (by linarith) hu.1 hu.2 (by norm_num)
  norm_num only at hc
  have hn := h_terminal_lower hδ hδhi
  have hm : (∫ v in (u-1)..(13/5 : ℝ), (amplitude δ)*(5/13)) ≤
      ∫ v in (u-1)..(13/5 : ℝ), wuImprovementLimit true δ v/v := by
    apply intervalIntegral.integral_mono_on (by linarith [hu.2]) intervalIntegrable_const
      (wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
        (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num))
    intro v hv
    have hs : amplitude δ ≤ wuImprovementLimit true δ v :=
      wuImprovementLimit_upper_antitone hδ (by linarith)
        ⟨by linarith [hu.1,hv.1],by linarith [hv.2]⟩
        ⟨by norm_num,by norm_num⟩ hv.2
    apply (le_div_iff₀ (by linarith [hu.1,hv.1])).2
    have hh := mul_le_mul_of_nonneg_left hv.2 (amplitude_nonneg hδ hδhi)
    nlinarith only [hs,hh]
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  linarith only [hc,hn,hm]

theorem H_retained_quadratic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (3 : ℝ) (23/5)) :
    amplitude δ*(κH+(25/468)*(23/5-s)^2+κh*(5/18)*(23/5-s)) ≤
      wuImprovementLimit true δ s := by
  have hc := wuImprovementLimit_upper_cross (s := s) (t := (23/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hn := H_terminal_lower hδ hδhi
  have hia : IntervalIntegrable
      (fun u : ℝ => (amplitude δ*(5/13)*(5/18))*(18/5-u)) volume (s-1) (18/5) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have hm : (∫ u in (s-1)..(18/5 : ℝ),
      amplitude δ*κh*(5/18)+(amplitude δ*(5/13)*(5/18))*(18/5-u)) ≤
      ∫ u in (s-1)..(18/5 : ℝ), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      (intervalIntegrable_const.add hia)
      (wuImprovementLimit_div_intervalIntegrable false hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := h_retained_linear hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hp : 0 ≤ amplitude δ*(κh+(5/13)*(18/5-u)) :=
      mul_nonneg (amplitude_nonneg hδ hδhi)
        (add_nonneg κh_pos.le (mul_nonneg (by norm_num) (by linarith [hu.2])))
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    nlinarith only [hl,hh]
  rw [intervalIntegral.integral_add intervalIntegrable_const hia,
    intervalIntegral.integral_const,smul_eq_mul,linear_integral] at hm
  nlinarith only [hc,hn,hm]

end

end Wu2008DoubleSieve.Phase13

end

section

-- Source: FullPolynomialWindowGain

namespace Wu2008DoubleSieve.Phase14

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11 Phase12

open Phase13 (κh κH κh_pos κH_pos H_retained_quadratic)

noncomputable section

def w0 : ℝ := 513/5308

def width (δ : ℝ) : ℝ := (1/2-δ)/2-shapeLeft δ

def q1 : ℝ := κh*5/(18*truncatedSixthLowerAlpha)

def q2 : ℝ := 25/(468*truncatedSixthLowerAlpha^2)

def poly (x : ℝ) : ℝ := κH+q1*x+q2*x^2

def primitive (x : ℝ) : ℝ := κH*x+q1/2*x^2+q2/3*x^3

def deltaC : ℝ := 32*(κH*w0+q1/2*w0^2)

def C14 : ℝ := Cfull+deltaC

theorem q1_pos : 0 < q1 := by norm_num [q1,κh,truncatedSixthLowerAlpha]

theorem q2_pos : 0 < q2 := by norm_num [q2,truncatedSixthLowerAlpha]

theorem deltaC_exact : deltaC = (13072/1068235 : ℝ) := by
  norm_num [deltaC,w0,q1,κH,κh,truncatedSixthLowerAlpha]

theorem deltaC_pos : 0 < deltaC := by rw [deltaC_exact]; norm_num

theorem C14_pos : 0 < C14 := add_pos Cfull_pos deltaC_pos

theorem poly_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly x := by
  exact add_nonneg (add_nonneg κH_pos.le (mul_nonneg q1_pos.le hx))
    (mul_nonneg q2_pos.le (sq_nonneg x))

theorem polynomial_coefficient_identity (δ : ℝ) :
    (Cgeo+deltaC)*amplitude δ = 2*(16*amplitude δ*primitive w0) := by
  rw [add_mul,Cgeo_identity]
  unfold deltaC primitive q2 shapeCoefficient w0
  ring

end

end Wu2008DoubleSieve.Phase14

end

section

-- Source: RetainedEndpointFeedback

namespace Wu2008DoubleSieve.Phase13

open Real Set MeasureTheory HighSixPhase9

noncomputable section

def L0 : ℝ := log (1677/1432)+log (179/130)

def Lend : ℝ := Phase10.L+κh*L0

theorem L0_pos : 0 < L0 := by
  exact add_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem endpoint_affine_identity (A u : ℝ) :
    A*(κh+(5/13)*(18/5-(179/50)*u)) =
      A*(κh+18/13)-(A*(179/130))*u := by ring

theorem endpoint_affine_integrable (A : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => A*(κh+(5/13)*(18/5-(179/50)*u))/(u*(1-u)))
      volume (8/13) (129/179) := by
  simp_rw [endpoint_affine_identity]
  exact Phase10.weighted_affine_integrable (by norm_num) (by norm_num) (by norm_num) _ _

theorem endpoint_affine_integral (A : ℝ) :
    (∫ u in (8/13 : ℝ)..(129/179),
      A*(κh+(5/13)*(18/5-(179/50)*u))/(u*(1-u))) = A*Lend := by
  simp_rw [endpoint_affine_identity]
  rw [Phase10.weighted_affine_integral (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  unfold Lend Phase10.L L0
  ring

theorem weighted_h_endpoint_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*Lend ≤
      ∫ u in (8/13 : ℝ)..(129/179),
        wuImprovementLimit false δ ((179/50)*u)/(u*(1-u)) := by
  rw [← endpoint_affine_integral]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (endpoint_affine_integrable _) (weighted_h_integrable hδ hδhi)
  intro u hu
  apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos (by linarith [hu.1])
    (by linarith [hu.2])))
  exact h_retained_linear hδ hδhi ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem retained_endpoint_first_functional {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    sourceP-penalty δ*envelopeE + amplitude δ*((289/5200)+κH+(17/60)*κh) +
      (1/2)*(amplitude δ*Lend) ≤ amplitude δ := by
  have hf := wuImprovementLimit_firstFunctionalGain
    (s := (13/5 : ℝ)) (t := (179/50 : ℝ)) hδ (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH := H_retained_quadratic hδ hδhi (s := (179/50 : ℝ)) ⟨by norm_num,by norm_num⟩
  have hi := weighted_h_endpoint_lower hδ hδhi
  have hp := psi_delta_raw hδ hδhi
  norm_num only at hf hH
  dsimp [amplitude] at *
  nlinarith only [hf,hH,hi,hp]

end

end Wu2008DoubleSieve.Phase13

end

section

-- Source: KernelCurvatureWindowGain

namespace Wu2008DoubleSieve.Phase15

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11 Phase12

open Phase13 (κh κH)

open Phase14 (w0 q1 q2 poly primitive)

noncomputable section

def curvatureMass (w : ℝ) : ℝ := κH*w^3/3+q1*w^4/12+q2*w^5/30

def fullMass (w : ℝ) : ℝ := 16*primitive w+256*curvatureMass w

def deltaKernel : ℝ := 512*curvatureMass w0

def C15 : ℝ := Phase14.C14+deltaKernel

def curvaturePrimitive (w x : ℝ) : ℝ :=
  16*primitive x+256*(κH*(w^2*x-w*x^2+x^3/3)+
    q1*(w^2*x^2/2-2*w*x^3/3+x^4/4)+
    q2*(w^2*x^3/3-w*x^4/2+x^5/5))

theorem deltaKernel_exact : deltaKernel = (273217240947699/156506354394208000 : ℝ) := by
  norm_num [deltaKernel,curvatureMass,w0,q1,q2,κH,κh,truncatedSixthLowerAlpha]

theorem deltaKernel_pos : 0 < deltaKernel := by rw [deltaKernel_exact]; norm_num

theorem C15_pos : 0 < C15 := add_pos Phase14.C14_pos deltaKernel_pos

theorem curvature_polynomial_integrable (a b k : ℝ) :
    IntervalIntegrable (fun t : ℝ => k*poly (t-a)*(16+256*(b-t)^2)) volume a b := by
  apply Continuous.intervalIntegrable
  unfold poly
  fun_prop

theorem curvature_polynomial_integral (a b k : ℝ) :
    (∫ t in a..b, k*poly (t-a)*(16+256*(b-t)^2)) = k*fullMass (b-a) := by
  let w := b-a
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => k*curvaturePrimitive w (x-a))
      (k*poly (t-a)*(16+256*(b-t)^2)) t := by
    intro t
    have h := (hasDerivAt_id t).sub (hasDerivAt_const t a)
    have h3 := ((h.const_mul κH).add ((h.pow 2).const_mul (q1/2))).add
      ((h.pow 3).const_mul (q2/3))
    have hc := ((((h.const_mul (w^2)).sub ((h.pow 2).const_mul w)).add
      ((h.pow 3).div_const 3)).const_mul κH)
    have hl := (((((h.pow 2).const_mul (w^2)).div_const 2).sub
      (((h.pow 3).const_mul (2*w)).div_const 3)).add
      ((h.pow 4).div_const 4)).const_mul q1
    have hq := (((((h.pow 3).const_mul (w^2)).div_const 3).sub
      (((h.pow 4).const_mul w).div_const 2)).add
      ((h.pow 5).div_const 5)).const_mul q2
    have hk := ((h3.const_mul 16).add (((hc.add hl).add hq).const_mul 256)).const_mul k
    convert hk using 1 <;> first | rfl | (dsimp [curvaturePrimitive,primitive,poly,w]; ring)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (curvature_polynomial_integrable a b k)
  calc
    _ = k*curvaturePrimitive w (b-a)-k*curvaturePrimitive w (a-a) := hf
    _ = _ := by dsimp [w,curvaturePrimitive,fullMass,curvatureMass,primitive]; ring

theorem curvature_coefficient_identity (δ : ℝ) :
    (Cgeo+Phase14.deltaC+deltaKernel)*amplitude δ = 2*(amplitude δ*fullMass w0) := by
  rw [add_mul,Phase14.polynomial_coefficient_identity]
  unfold deltaKernel fullMass
  ring

end

end Wu2008DoubleSieve.Phase15

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GVariableIntegral

namespace Wu2008DoubleSieve.GVariableIntegral

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientScalarEnclosure FixedCoefficientUpperEnclosure FixedCoefficientHLowerEnclosure



open scoped Interval

noncomputable def affinePrimitive (j t : ℝ) : ℝ :=
  (2*c j/a)*log t+2*j*log (1/2-t)

theorem affine_derivative {j t : ℝ} (ht : 0 < t) (ht1 : t < 1/2) :
    HasDerivAt (affinePrimitive j) (((1/2-t)/a-j)/(t*(1/2-t))) t := by
  have ha := truncatedSixthLower_parameters.1.ne'
  have hn : 1/2-t ≠ 0 := by linarith
  have hn2 : 1-t*2 ≠ 0 := by linarith
  have hh := ((hasDerivAt_log ht.ne').const_mul (2*c j/a)).add
    ((((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).log hn).const_mul (2*j))
  convert hh using 1 <;> first | rfl | (dsimp [c]; field_simp [ha,ht.ne',hn2]; ring_nf; field_simp [hn2]; ring)

theorem reciprocal_derivative {t : ℝ} (ht : 0 < t) (ht1 : t < 1/2) :
    HasDerivAt reciprocalPrimitive (1/(t*(1/2-t))) t := by
  have hn : 1/2-t ≠ 0 := by linarith
  have hn2 : 1-t*2 ≠ 0 := by linarith
  have hh := ((hasDerivAt_log ht.ne').sub
    (((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).log hn)).const_mul 2
  convert hh using 1 <;> first | rfl | (dsimp; field_simp [hn2]; ring)

noncomputable def affinePayment (j l r : ℝ) : ℝ :=
  (2*c j/a)*lowerLog (r/l)-2*j*upperLog ((1/2-l)/(1/2-r))

end Wu2008DoubleSieve.GVariableIntegral

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GVariableQuadratic

namespace Wu2008DoubleSieve.GVariableQuadratic

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientScalarEnclosure FixedCoefficientUpperEnclosure FixedCoefficientHLowerEnclosure

open GVariableIntegral

open scoped Interval

noncomputable def quadraticPrimitive (t : ℝ) : ℝ :=
  (2*s^2/(9*a^2))*log t-2*log (1/2-t)-t/(9*a^2)

noncomputable def quadraticPayment : ℝ :=
  (2*s^2/(9*a^2))*lowerLog (s/c 4)+2*lowerLog ((1/2-c 4)/(1/2-s))-(s-c 4)/(9*a^2)

end Wu2008DoubleSieve.GVariableQuadratic

end
