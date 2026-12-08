import Conjectures.Erdos.P1038.Part020

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
open scoped ENNReal NNReal
open Filter MeasureTheory Set Topology
namespace Erdos1038
noncomputable section
def volumeCumulative (E : Set ℝ) (l x : ℝ) : ℝ :=
  volume.real (E ∩ Icc l x)
lemma volumeCumulative_nonneg (E : Set ℝ) (l x : ℝ) :
    0 ≤ volumeCumulative E l x :=
  measureReal_nonneg
lemma volumeCumulative_mono (E : Set ℝ) (l : ℝ) :
    Monotone (volumeCumulative E l) := by
  intro x y hxy
  apply measureReal_mono
  · intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hxy⟩
  · apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono inter_subset_right)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
lemma volumeCumulative_increment_le (E : Set ℝ) (l : ℝ)
    {x y : ℝ} (hxy : x ≤ y) :
    volumeCumulative E l y - volumeCumulative E l x ≤ y - x := by
  have hsubset : E ∩ Icc l y ⊆
      (E ∩ Icc l x) ∪ Ioc x y := by
    intro z hz
    by_cases hzx : z ≤ x
    · exact Or.inl ⟨hz.1, hz.2.1, hzx⟩
    · exact Or.inr ⟨lt_of_not_ge hzx, hz.2.2⟩
  have hfiniteUnion :
      volume ((E ∩ Icc l x) ∪ Ioc x y) ≠ ∞ := by
    have hset : (E ∩ Icc l x) ∪ Ioc x y ⊆ Icc (min l x) y := by
      intro z hz
      rcases hz with hz | hz
      · exact ⟨(min_le_left l x).trans hz.2.1, hz.2.2.trans hxy⟩
      · exact ⟨(min_le_right l x).trans hz.1.le, hz.2⟩
    have hmeasure := measure_mono (μ := volume) hset
    have hvolume : volume (Icc (min l x) y) < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt (hmeasure.trans_lt hvolume)
  have hbound : volumeCumulative E l y ≤
        volume.real ((E ∩ Icc l x) ∪ Ioc x y) :=
      measureReal_mono hsubset hfiniteUnion
  have hunion : volumeCumulative E l y ≤
      volume.real (E ∩ Icc l x) + volume.real (Ioc x y) :=
    hbound.trans (measureReal_union_le _ _)
  have hinterval : volume.real (Ioc x y) = y - x := by
    rw [measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  rw [hinterval] at hunion
  change volumeCumulative E l y ≤
    volumeCumulative E l x + (y - x) at hunion
  change volumeCumulative E l y - volumeCumulative E l x ≤ y - x
  linarith
lemma volumeCumulative_lipschitz (E : Set ℝ) (l : ℝ) :
    LipschitzWith 1 (volumeCumulative E l) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · have hmono := volumeCumulative_mono E l hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hmono),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    simpa only [neg_sub] using! volumeCumulative_increment_le E l hxy
  · have hmono := volumeCumulative_mono E l hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact volumeCumulative_increment_le E l hyx
lemma continuous_volumeCumulative (E : Set ℝ) (l : ℝ) :
    Continuous (volumeCumulative E l) :=
  (volumeCumulative_lipschitz E l).continuous
lemma volumeCumulative_self (E : Set ℝ) (l : ℝ) :
    volumeCumulative E l l = 0 := by
  apply le_antisymm
  · calc
      volumeCumulative E l l ≤ volume.real ({l} : Set ℝ) := by
        apply measureReal_mono
        · simpa only [Icc_self] using! inter_subset_right
        · simp
      _ = 0 := by
        rw [measureReal_def, Real.volume_singleton]
        simp
  · exact volumeCumulative_nonneg E l l
theorem exists_volumeCumulative_cap
    (E : Set ℝ) (left upper : ℝ)
    (h_left_upper : left ≤ upper) (hE : E ⊆ Ici left)
    (hmass : ENNReal.ofReal (upper - left) < volume E) :
    ∃ cap : ℝ, left ≤ cap ∧
      upper - left < volumeCumulative E left cap := by
  let S : ℕ → Set ℝ := fun n ↦
    E ∩ Icc left (left + (n : ℝ))
  have hSmono : Monotone S := by
    intro n m hnm z hz
    refine ⟨hz.1, hz.2.1, ?_⟩
    have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact hz.2.2.trans (by linarith)
  have hSunion : (⋃ n, S n) = E := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      exact hn.1
    · intro hz
      have hzleft : left ≤ z := hE hz
      obtain ⟨n : ℕ, hn⟩ := exists_nat_ge (z - left)
      apply Set.mem_iUnion.mpr
      refine ⟨n, hz, hzleft, ?_⟩
      linarith
  have htend : Tendsto (fun n ↦ volume (S n)) atTop (𝓝 (volume E)) := by
    simpa only [hSunion] using!
      (tendsto_measure_iUnion_atTop (μ := volume) hSmono)
  have hevent : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (upper - left) < volume (S n) :=
    htend (Ioi_mem_nhds hmass)
  obtain ⟨n, hn⟩ := hevent.exists
  let cap : ℝ := left + (n : ℝ)
  have hfinite : volume (S n) ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (μ := volume) inter_subset_right)
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hlength : 0 ≤ upper - left := sub_nonneg.mpr h_left_upper
  have hreal : upper - left < (volume (S n)).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hlength hfinite).mp hn
  refine ⟨cap, ?_, ?_⟩
  · unfold cap
    exact le_add_of_nonneg_right (Nat.cast_nonneg n)
  · simpa only [cap, S, volumeCumulative, measureReal_def] using! hreal
theorem volumeCumulative_at_bounded_cap
    (E : Set ℝ) (left upper cap : ℝ)
    (hEleft : E ⊆ Ici left) (hEcap : E ⊆ Iic cap)
    (hmass : ENNReal.ofReal (upper - left) ≤ volume E) :
    upper - left ≤ volumeCumulative E left cap := by
  have hset : E ∩ Icc left cap = E := by
    apply Set.Subset.antisymm inter_subset_left
    intro x hx
    exact ⟨hx, hEleft hx, hEcap hx⟩
  have hfinite : volume E ≠ ∞ := by
    apply ne_of_lt
    apply lt_of_le_of_lt
      (measure_mono (show E ⊆ Icc left cap by
        intro x hx
        exact ⟨hEleft hx, hEcap hx⟩))
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hreal : upper - left ≤ (volume E).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hmass
  unfold volumeCumulative
  rw [hset, measureReal_def]
  exact hreal
structure QuantileData where
  left : ℝ
  upper : ℝ
  cap : ℝ
  h_left_upper : left ≤ upper
  h_left_cap : left ≤ cap
  F : ℝ → ℝ
  hcontinuous : Continuous F
  hmono : Monotone F
  h_left : F left = 0
  hincrement : ∀ {x y : ℝ}, x ≤ y → F y - F x ≤ y - x
  htop : upper - left ≤ F cap
def volumeQuantileData (E : Set ℝ) (left upper cap : ℝ)
    (h_left_upper : left ≤ upper) (h_left_cap : left ≤ cap)
    (htop : upper - left ≤ volumeCumulative E left cap) : QuantileData where
  left := left
  upper := upper
  cap := cap
  h_left_upper := h_left_upper
  h_left_cap := h_left_cap
  F := volumeCumulative E left
  hcontinuous := continuous_volumeCumulative E left
  hmono := volumeCumulative_mono E left
  h_left := volumeCumulative_self E left
  hincrement := fun hxy ↦ volumeCumulative_increment_le E left hxy
  htop := htop
namespace QuantileData
variable (Q : QuantileData)
def levelSet (s : Icc Q.left Q.upper) : Set ℝ :=
  Icc Q.left Q.cap ∩ Q.F ⁻¹' {s.1 - Q.left}
lemma levelSet_nonempty (s : Icc Q.left Q.upper) :
    (Q.levelSet s).Nonempty := by
  have hlevel : s.1 - Q.left ∈ Icc (Q.F Q.left) (Q.F Q.cap) := by
    rw [Q.h_left]
    constructor
    · linarith [s.2.1]
    · exact (sub_le_sub_right s.2.2 Q.left).trans Q.htop
  obtain ⟨x, hx, hFx⟩ :=
    (intermediate_value_Icc Q.h_left_cap Q.hcontinuous.continuousOn) hlevel
  exact ⟨x, hx, hFx⟩
lemma levelSet_compact (s : Icc Q.left Q.upper) :
    IsCompact (Q.levelSet s) := by
  exact isCompact_Icc.inter_right
    (isClosed_singleton.preimage Q.hcontinuous)
def quantile (s : Icc Q.left Q.upper) : ℝ :=
  Classical.choose ((Q.levelSet_compact s).exists_isLeast
    (Q.levelSet_nonempty s))
lemma quantile_isLeast (s : Icc Q.left Q.upper) :
    IsLeast (Q.levelSet s) (Q.quantile s) :=
  Classical.choose_spec ((Q.levelSet_compact s).exists_isLeast
    (Q.levelSet_nonempty s))
lemma quantile_mem_Icc (s : Icc Q.left Q.upper) :
    Q.quantile s ∈ Icc Q.left Q.cap :=
  (Q.quantile_isLeast s).1.1
lemma F_quantile (s : Icc Q.left Q.upper) :
    Q.F (Q.quantile s) = s.1 - Q.left :=
  (Q.quantile_isLeast s).1.2
lemma strictMono_quantile : StrictMono Q.quantile := by
  intro s t hst
  apply lt_of_not_ge
  intro hreverse
  have hF := Q.hmono hreverse
  rw [Q.F_quantile s, Q.F_quantile t] at hF
  exact (not_le_of_gt hst) (by
    change t.1 ≤ s.1
    linarith)
lemma monotone_quantile : Monotone Q.quantile :=
  Q.strictMono_quantile.monotone
lemma quantile_expansive {s t : Icc Q.left Q.upper} (hst : s ≤ t) :
    t.1 - s.1 ≤ Q.quantile t - Q.quantile s := by
  have hq := Q.monotone_quantile hst
  have hinc := Q.hincrement hq
  rw [Q.F_quantile s, Q.F_quantile t] at hinc
  linarith
lemma self_le_quantile (s : Icc Q.left Q.upper) :
    s.1 ≤ Q.quantile s := by
  have hq := (Q.quantile_mem_Icc s).1
  have hinc := Q.hincrement hq
  rw [Q.h_left, Q.F_quantile s] at hinc
  linarith
theorem quantile_mem_closure_of_volumeCumulative
    (E : Set ℝ) (hF : Q.F = volumeCumulative E Q.left)
    (s : Icc Q.left Q.upper) (hs : Q.left < s.1) :
    Q.quantile s ∈ closure E := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let q := Q.quantile s
  have hqLeft : Q.left < q :=
    hs.trans_le (Q.self_le_quantile s)
  let δ : ℝ := min ε ((q - Q.left) / 2)
  have hδ : 0 < δ := by
    unfold δ
    exact lt_min hε (half_pos (sub_pos.mpr hqLeft))
  have hδeps : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ (q - Q.left) / 2 := min_le_right _ _
  have hqδLeft : Q.left ≤ q - δ := by linarith
  have hsegment : (E ∩ Ioc (q - δ) q).Nonempty := by
    by_cases hnonempty : (E ∩ Ioc (q - δ) q).Nonempty
    · exact hnonempty
    · have hset : E ∩ Icc Q.left (q - δ) =
          E ∩ Icc Q.left q := by
        ext z
        constructor
        · intro hz
          exact ⟨hz.1, hz.2.1, hz.2.2.trans (sub_le_self q hδ.le)⟩
        · intro hz
          refine ⟨hz.1, hz.2.1, ?_⟩
          apply le_of_not_gt
          intro hzδ
          exact hnonempty ⟨z, hz.1, hzδ, hz.2.2⟩
      have hFcumulative : Q.F (q - δ) = Q.F q := by
        rw [hF]
        unfold volumeCumulative
        rw [hset]
      have hqCap : q ≤ Q.cap := (Q.quantile_mem_Icc s).2
      have hlevel : q - δ ∈ Q.levelSet s := by
        constructor
        · exact ⟨hqδLeft, (sub_le_self q hδ.le).trans hqCap⟩
        · change Q.F (q - δ) = s.1 - Q.left
          rw [hFcumulative]
          simpa only [q] using! Q.F_quantile s
      have hleast := (Q.quantile_isLeast s).2 hlevel
      change q ≤ q - δ at hleast
      linarith
  obtain ⟨y, hyE, hyLower, hyUpper⟩ := hsegment
  refine ⟨y, hyE, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyUpper)]
  linarith
lemma F_nonneg_of_left_le {x : ℝ} (hx : Q.left ≤ x) :
    0 ≤ Q.F x := by
  rw [← Q.h_left]
  exact Q.hmono hx
lemma left_add_F_le {x : ℝ} (hx : Q.left ≤ x) :
    Q.left + Q.F x ≤ x := by
  have hinc := Q.hincrement hx
  rw [Q.h_left] at hinc
  linarith
def inverseCoordinate (t : ℝ) : ℝ := Q.left + Q.F t
lemma inverseCoordinate_mem_Icc {t : ℝ}
    (ht : t ∈ Icc Q.left Q.upper) :
    Q.inverseCoordinate t ∈ Icc Q.left Q.upper := by
  constructor
  · unfold inverseCoordinate
    linarith [Q.F_nonneg_of_left_le ht.1]
  · exact (Q.left_add_F_le ht.1).trans ht.2
lemma inverseCoordinate_le {t : ℝ} (ht : Q.left ≤ t) :
    Q.inverseCoordinate t ≤ t :=
  Q.left_add_F_le ht
def rearrangement (x : ℝ) : ℝ :=
  if hleft : x < Q.left then x
  else if hupper : x ≤ Q.upper then
    Q.quantile ⟨x, le_of_not_gt hleft, hupper⟩
  else
    Q.quantile ⟨Q.upper, Q.h_left_upper, le_rfl⟩ + (x - Q.upper)
lemma rearrangement_of_mem {x : ℝ} (hx : x ∈ Icc Q.left Q.upper) :
    Q.rearrangement x = Q.quantile ⟨x, hx⟩ := by
  simp [rearrangement, not_lt_of_ge hx.1, hx.2]
lemma rearrangement_of_lt_left {x : ℝ} (hx : x < Q.left) :
    Q.rearrangement x = x := by
  simp [rearrangement, hx]
lemma rearrangement_of_upper_lt {x : ℝ} (hx : Q.upper < x) :
    Q.rearrangement x =
      Q.quantile ⟨Q.upper, Q.h_left_upper, le_rfl⟩ +
        (x - Q.upper) := by
  have hxLeft : ¬x < Q.left :=
    not_lt_of_ge (Q.h_left_upper.trans hx.le)
  simp [rearrangement, hxLeft, not_le_of_gt hx]
def upperQuantile : ℝ :=
  Q.quantile ⟨Q.upper, Q.h_left_upper, le_rfl⟩
lemma upper_le_upperQuantile : Q.upper ≤ Q.upperQuantile := by
  exact Q.self_le_quantile
    ⟨Q.upper, Q.h_left_upper, le_rfl⟩
theorem rearrangement_expansive {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ Q.rearrangement y - Q.rearrangement x := by
  by_cases hyLeft : y < Q.left
  · have hxLeft : x < Q.left := hxy.trans_lt hyLeft
    rw [Q.rearrangement_of_lt_left hxLeft,
      Q.rearrangement_of_lt_left hyLeft]
  · have hyLower : Q.left ≤ y := le_of_not_gt hyLeft
    by_cases hxLeft : x < Q.left
    · rw [Q.rearrangement_of_lt_left hxLeft]
      by_cases hyUpper : y ≤ Q.upper
      · have hyMem : y ∈ Icc Q.left Q.upper := ⟨hyLower, hyUpper⟩
        rw [Q.rearrangement_of_mem hyMem]
        linarith [Q.self_le_quantile
          (⟨y, hyMem⟩ : Icc Q.left Q.upper)]
      · have hyUpper' : Q.upper < y := lt_of_not_ge hyUpper
        rw [Q.rearrangement_of_upper_lt hyUpper']
        linarith [Q.self_le_quantile
          (⟨Q.upper, Q.h_left_upper, le_rfl⟩ :
            Icc Q.left Q.upper)]
    · have hxLower : Q.left ≤ x := le_of_not_gt hxLeft
      by_cases hxUpper : x ≤ Q.upper
      · have hxMem : x ∈ Icc Q.left Q.upper := ⟨hxLower, hxUpper⟩
        rw [Q.rearrangement_of_mem hxMem]
        by_cases hyUpper : y ≤ Q.upper
        · have hyMem : y ∈ Icc Q.left Q.upper := ⟨hyLower, hyUpper⟩
          rw [Q.rearrangement_of_mem hyMem]
          exact Q.quantile_expansive
            (show (⟨x, hxMem⟩ : Icc Q.left Q.upper) ≤
                ⟨y, hyMem⟩ from hxy)
        · have hyUpper' : Q.upper < y := lt_of_not_ge hyUpper
          rw [Q.rearrangement_of_upper_lt hyUpper']
          have hmiddle := Q.quantile_expansive
            (show (⟨x, hxMem⟩ : Icc Q.left Q.upper) ≤
                ⟨Q.upper, Q.h_left_upper, le_rfl⟩ from hxUpper)
          linarith
      · have hxUpper' : Q.upper < x := lt_of_not_ge hxUpper
        have hyUpper' : Q.upper < y := hxUpper'.trans_le hxy
        rw [Q.rearrangement_of_upper_lt hxUpper',
          Q.rearrangement_of_upper_lt hyUpper']
        linarith
theorem strictMono_rearrangement : StrictMono Q.rearrangement := by
  intro x y hxy
  have hexpansive := Q.rearrangement_expansive hxy.le
  linarith
def extendedInverseCoordinate (t : ℝ) : ℝ :=
  if t ≤ Q.upperQuantile then Q.inverseCoordinate t
  else Q.upper + (t - Q.upperQuantile)
lemma left_le_extendedInverseCoordinate {t : ℝ} (ht : Q.left ≤ t) :
    Q.left ≤ Q.extendedInverseCoordinate t := by
  by_cases hbranch : t ≤ Q.upperQuantile
  · rw [extendedInverseCoordinate, if_pos hbranch]
    unfold inverseCoordinate
    linarith [Q.F_nonneg_of_left_le ht]
  · rw [extendedInverseCoordinate, if_neg hbranch]
    have hgap : 0 < t - Q.upperQuantile :=
      sub_pos.mpr (lt_of_not_ge hbranch)
    linarith [Q.h_left_upper]
lemma extendedInverseCoordinate_le {t : ℝ} (ht : Q.left ≤ t) :
    Q.extendedInverseCoordinate t ≤ t := by
  by_cases hbranch : t ≤ Q.upperQuantile
  · rw [extendedInverseCoordinate, if_pos hbranch]
    exact Q.inverseCoordinate_le ht
  · rw [extendedInverseCoordinate, if_neg hbranch]
    linarith [Q.upper_le_upperQuantile]
lemma extendedInverseCoordinate_mem_centeredRootInterval
    (center : ℝ) (hleft : Q.left = center - 1)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Q.extendedInverseCoordinate (t + center) ∈
      Icc (center - 1) (center + 1) := by
  have htLeft : Q.left ≤ t + center := by
    rw [hleft]
    linarith [ht.1]
  constructor
  · rw [← hleft]
    exact Q.left_le_extendedInverseCoordinate htLeft
  · exact (Q.extendedInverseCoordinate_le htLeft).trans (by
      linarith [ht.2])
theorem measurable_rearrangement : Measurable Q.rearrangement := by
  let p : ℝ → Icc Q.left Q.upper :=
    projIcc Q.left Q.upper Q.h_left_upper
  have hp : Measurable p := continuous_projIcc.measurable
  have hquantile : Measurable Q.quantile :=
    Q.monotone_quantile.measurable
  let right : ℝ → ℝ := fun x ↦
    Q.quantile ⟨Q.upper, Q.h_left_upper, le_rfl⟩ +
      (x - Q.upper)
  have hright : Measurable right := by
    exact measurable_const.add (measurable_id.sub measurable_const)
  have hrearrangement : Q.rearrangement =
      (Iio Q.left).piecewise id
        ((Iic Q.upper).piecewise
          (fun x ↦ Q.quantile (p x)) right) := by
    funext x
    by_cases hxLeft : x < Q.left
    · simp [rearrangement, hxLeft, Set.piecewise]
    · have hxLower : Q.left ≤ x := le_of_not_gt hxLeft
      by_cases hxUpper : x ≤ Q.upper
      · have hx : x ∈ Icc Q.left Q.upper := ⟨hxLower, hxUpper⟩
        have hxNotIio : x ∉ Iio Q.left := hxLeft
        have hxIic : x ∈ Iic Q.upper := hxUpper
        rw [Q.rearrangement_of_mem hx]
        simp only [Set.piecewise, hxNotIio, hxIic, if_false, if_true]
        exact congrArg Q.quantile
          (projIcc_of_mem Q.h_left_upper hx).symm
      · have hxUpper' : Q.upper < x := lt_of_not_ge hxUpper
        rw [Q.rearrangement_of_upper_lt hxUpper']
        simp [Set.piecewise, hxLeft, hxUpper, right]
  rw [hrearrangement]
  exact Measurable.piecewise measurableSet_Iio measurable_id
    (Measurable.piecewise measurableSet_Iic
      (hquantile.comp hp) hright)
def centeredRearrangement (center x : ℝ) : ℝ :=
  Q.rearrangement x - center
theorem measurable_centeredRearrangement (center : ℝ) :
    Measurable (Q.centeredRearrangement center) :=
  Q.measurable_rearrangement.sub measurable_const
theorem strictMono_centeredRearrangement (center : ℝ) :
    StrictMono (Q.centeredRearrangement center) := by
  intro x y hxy
  unfold centeredRearrangement
  exact sub_lt_sub_right (Q.strictMono_rearrangement hxy) center
theorem map_centeredRearrangement_rootSet_eq_zero
    (f : Polynomial ℝ) (ν : Measure ℝ) (center : ℝ)
    (hsingleton : ∀ s,
      Q.centeredRearrangement center s ∈ rootSet f → ν {s} = 0) :
    (Measure.map (Q.centeredRearrangement center) ν) (rootSet f) = 0 := by
  rw [Measure.map_apply (Q.measurable_centeredRearrangement center)
    (rootSet_finite f).measurableSet]
  have hinjective : Set.InjOn (Q.centeredRearrangement center)
      ((Q.centeredRearrangement center) ⁻¹' rootSet f) :=
    (Q.strictMono_centeredRearrangement center).injective.injOn
  have hfinite :
      ((Q.centeredRearrangement center) ⁻¹' rootSet f).Finite :=
    Set.Finite.preimage hinjective (rootSet_finite f)
  apply (measure_null_iff_singleton hfinite.countable).mpr
  intro s hs
  exact hsingleton s hs
lemma rearrangement_injOn_Icc :
    Set.InjOn Q.rearrangement (Icc Q.left Q.upper) := by
  intro x hx y hy hxy
  rw [Q.rearrangement_of_mem hx, Q.rearrangement_of_mem hy] at hxy
  have hsubtype : (⟨x, hx⟩ : Icc Q.left Q.upper) = ⟨y, hy⟩ :=
    Q.strictMono_quantile.injective hxy
  exact congrArg Subtype.val hsubtype
lemma rearrangement_preimage_rootSet_subset_Ico
    (f : Polynomial ℝ) (hf : IsAdmissible f)
    (hleft : Q.left = -1) (hupper : 1 < Q.upper) :
    Q.rearrangement ⁻¹' rootSet f ⊆ Ico Q.left Q.upper := by
  intro x hx
  have hroot : Q.rearrangement x ∈ Icc (-1 : ℝ) 1 :=
    hf.root_mem_Icc (mem_rootSet_iff.mp hx)
  constructor
  · by_contra hxLeft
    have hlt : x < Q.left := lt_of_not_ge hxLeft
    rw [Q.rearrangement_of_lt_left hlt] at hroot
    rw [hleft] at hlt
    exact (not_lt_of_ge hroot.1) hlt
  · by_contra hxUpper
    have hge : Q.upper ≤ x := le_of_not_gt hxUpper
    rcases hge.eq_or_lt with heq | hlt
    · subst x
      have hmem : Q.upper ∈ Icc Q.left Q.upper :=
        ⟨Q.h_left_upper, le_rfl⟩
      rw [Q.rearrangement_of_mem hmem] at hroot
      have hself := Q.self_le_quantile
        (⟨Q.upper, hmem⟩ : Icc Q.left Q.upper)
      linarith [hroot.2, hupper, hself]
    · rw [Q.rearrangement_of_upper_lt hlt] at hroot
      have hmem : Q.upper ∈ Icc Q.left Q.upper :=
        ⟨Q.h_left_upper, le_rfl⟩
      have hself := Q.self_le_quantile
        (⟨Q.upper, hmem⟩ : Icc Q.left Q.upper)
      linarith [hroot.2, hupper, hself]
theorem map_rearrangement_rootSet_eq_zero
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (hleft : Q.left = -1) (hupper : 1 < Q.upper)
    (hsingleton : ∀ s ∈ Ico Q.left Q.upper, ν {s} = 0) :
    (Measure.map Q.rearrangement ν) (rootSet f) = 0 := by
  rw [Measure.map_apply Q.measurable_rearrangement
    (rootSet_finite f).measurableSet]
  have hsubset := Q.rearrangement_preimage_rootSet_subset_Ico
    f hf hleft hupper
  have hinjective : Set.InjOn Q.rearrangement
      (Q.rearrangement ⁻¹' rootSet f) := by
    intro x hx y hy hxy
    apply Q.rearrangement_injOn_Icc
    · have hxIco := hsubset hx
      exact ⟨hxIco.1, hxIco.2.le⟩
    · have hyIco := hsubset hy
      exact ⟨hyIco.1, hyIco.2.le⟩
    · exact hxy
  have hfinite : (Q.rearrangement ⁻¹' rootSet f).Finite :=
    Set.Finite.preimage hinjective (rootSet_finite f)
  apply (measure_null_iff_singleton hfinite.countable).mpr
  intro x hx
  exact hsingleton x (hsubset hx)
lemma rearrangement_mem_closure_of_volumeCumulative
    (E : Set ℝ) (hF : Q.F = volumeCumulative E Q.left)
    {x : ℝ} (hx : x ∈ Ioc Q.left Q.upper) :
    Q.rearrangement x ∈ closure E := by
  have hxIcc : x ∈ Icc Q.left Q.upper := ⟨hx.1.le, hx.2⟩
  rw [Q.rearrangement_of_mem hxIcc]
  exact Q.quantile_mem_closure_of_volumeCumulative E hF
    ⟨x, hxIcc⟩ hx.1
lemma rearrangement_mem_of_volumeCumulative_of_isClosed
    (E : Set ℝ) (hF : Q.F = volumeCumulative E Q.left)
    (hE : IsClosed E) {x : ℝ} (hx : x ∈ Ioc Q.left Q.upper) :
    Q.rearrangement x ∈ E := by
  rw [← hE.closure_eq]
  exact Q.rearrangement_mem_closure_of_volumeCumulative E hF hx
theorem ae_map_rearrangement_mem_of_volumeCumulative_of_isClosed
    (E : Set ℝ) (hF : Q.F = volumeCumulative E Q.left)
    (hE : IsClosed E) (ν : Measure ℝ)
    (hsupport : ∀ᵐ s ∂ν,
      (s < Q.left ∧ s ∈ E) ∨ s ∈ Ioc Q.left Q.upper) :
    ∀ᵐ x ∂(Measure.map Q.rearrangement ν), x ∈ E := by
  apply (ae_map_iff Q.measurable_rearrangement.aemeasurable
    hE.measurableSet).mpr
  filter_upwards [hsupport] with s hs
  rcases hs with hsFixed | hsInterval
  · rw [Q.rearrangement_of_lt_left hsFixed.1]
    exact hsFixed.2
  · exact Q.rearrangement_mem_of_volumeCumulative_of_isClosed
      E hF hE hsInterval
theorem ae_map_centeredRearrangement_mem_of_volumeCumulative
    (sourceTarget target : Set ℝ) (center : ℝ)
    (hF : Q.F = volumeCumulative sourceTarget Q.left)
    (hsourceClosed : IsClosed sourceTarget)
    (htargetClosed : IsClosed target)
    (htranslate : ∀ x ∈ sourceTarget, x - center ∈ target)
    (ν : Measure ℝ)
    (hsupport : ∀ᵐ s ∂ν,
      (s < Q.left ∧ Q.centeredRearrangement center s ∈ target) ∨
        s ∈ Ioc Q.left Q.upper) :
    ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
      x ∈ target := by
  apply (ae_map_iff
    (Q.measurable_centeredRearrangement center).aemeasurable
    htargetClosed.measurableSet).mpr
  filter_upwards [hsupport] with s hs
  rcases hs with hsFixed | hsInterval
  · exact hsFixed.2
  · apply htranslate (Q.rearrangement s)
    exact Q.rearrangement_mem_of_volumeCumulative_of_isClosed
      sourceTarget hF hsourceClosed hsInterval
theorem abs_inverseCoordinate_sub_le_abs_sub_rearrangement
    {t s : ℝ} (hs : s ∈ Icc Q.left Q.upper) :
    |Q.inverseCoordinate t - s| ≤ |t - Q.rearrangement s| := by
  rw [Q.rearrangement_of_mem hs]
  let ss : Icc Q.left Q.upper := ⟨s, hs⟩
  have hFs : Q.F (Q.quantile ss) = s - Q.left := Q.F_quantile ss
  have hs0 : Q.inverseCoordinate t = Q.left + Q.F t := rfl
  rcases lt_trichotomy s (Q.inverseCoordinate t) with hleft | heq | hright
  · have hqt : Q.quantile ss < t := by
      apply lt_of_not_ge
      intro htq
      have hFmono := Q.hmono htq
      rw [hFs] at hFmono
      unfold inverseCoordinate at hleft
      linarith
    have hinc := Q.hincrement hqt.le
    rw [hFs] at hinc
    rw [abs_of_nonneg (sub_nonneg.mpr hleft.le),
      abs_of_nonneg (sub_nonneg.mpr hqt.le)]
    rw [hs0]
    linarith
  · subst s
    simp
  · have htq : t < Q.quantile ss := by
      apply lt_of_not_ge
      intro hqt
      have hFmono := Q.hmono hqt
      rw [hFs] at hFmono
      unfold inverseCoordinate at hright
      linarith
    have hinc := Q.hincrement htq.le
    rw [hFs] at hinc
    rw [abs_of_nonpos (sub_nonpos.mpr hright.le),
      abs_of_nonpos (sub_nonpos.mpr htq.le)]
    rw [hs0]
    linarith
theorem abs_inverseCoordinate_sub_le_abs_sub_rearrangement_of_lt_left
    {t s : ℝ} (ht : t ∈ Icc Q.left Q.upper)
    (hs : s < Q.left) :
    |Q.inverseCoordinate t - s| ≤ |t - Q.rearrangement s| := by
  rw [Q.rearrangement_of_lt_left hs]
  have hs0Lower : s ≤ Q.inverseCoordinate t := by
    have := (Q.inverseCoordinate_mem_Icc ht).1
    linarith
  have hs0t := Q.inverseCoordinate_le ht.1
  rw [abs_of_nonneg (sub_nonneg.mpr hs0Lower),
    abs_of_nonneg (sub_nonneg.mpr (hs0Lower.trans hs0t))]
  linarith
theorem abs_extendedInverseCoordinate_sub_le_abs_sub_rearrangement
    {t s : ℝ} (ht : Q.left ≤ t)
    (hs : s < Q.left ∨ s ∈ Icc Q.left Q.upper) :
    |Q.extendedInverseCoordinate t - s| ≤
      |t - Q.rearrangement s| := by
  by_cases hbranch : t ≤ Q.upperQuantile
  · rcases hs with hsLeft | hsInterval
    · have hsInv : s ≤ Q.extendedInverseCoordinate t :=
        hsLeft.le.trans (Q.left_le_extendedInverseCoordinate ht)
      have hsTarget : s ≤ t := hsLeft.le.trans ht
      rw [Q.rearrangement_of_lt_left hsLeft,
        abs_of_nonneg (sub_nonneg.mpr hsInv),
        abs_of_nonneg (sub_nonneg.mpr hsTarget)]
      exact sub_le_sub_right (Q.extendedInverseCoordinate_le ht) s
    · rw [extendedInverseCoordinate, if_pos hbranch]
      exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement
        hsInterval
  · have hqT : Q.upperQuantile < t := lt_of_not_ge hbranch
    have hsUpper : s ≤ Q.upper := by
      rcases hs with hsLeft | hsInterval
      · exact hsLeft.le.trans Q.h_left_upper
      · exact hsInterval.2
    have hgap : Q.upper - s ≤
        Q.upperQuantile - Q.rearrangement s := by
      rcases hs with hsLeft | hsInterval
      · rw [Q.rearrangement_of_lt_left hsLeft]
        linarith [Q.upper_le_upperQuantile]
      · rw [Q.rearrangement_of_mem hsInterval]
        exact Q.quantile_expansive
          (show (⟨s, hsInterval⟩ : Icc Q.left Q.upper) ≤
              ⟨Q.upper, Q.h_left_upper, le_rfl⟩ from hsInterval.2)
    have hsInv : s ≤ Q.extendedInverseCoordinate t := by
      rw [extendedInverseCoordinate, if_neg hbranch]
      linarith
    have hsTarget : Q.rearrangement s ≤ t := by
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hsInv),
      abs_of_nonneg (sub_nonneg.mpr hsTarget),
      extendedInverseCoordinate, if_neg hbranch]
    linarith
theorem taoTrialMeasurePotential_map_centeredRearrangement_le
    (ν : Measure ℝ) (center : ℝ) {t : ℝ}
    (ht : Q.left ≤ t + center)
    (hsupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper)
    (hsingleton : ν {Q.extendedInverseCoordinate (t + center)} = 0)
    (hsource : Integrable
      (fun s ↦ Real.log |Q.extendedInverseCoordinate (t + center) - s|) ν)
    (htarget : Integrable
      (fun s ↦ Real.log |t - Q.centeredRearrangement center s|) ν) :
    taoTrialMeasurePotential
        (Measure.map (Q.centeredRearrangement center) ν) t ≤
      taoTrialMeasurePotential ν
        (Q.extendedInverseCoordinate (t + center)) := by
  have hne : ∀ᵐ s ∂ν,
      s ≠ Q.extendedInverseCoordinate (t + center) := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! hsingleton
  have hpoint : ∀ᵐ s ∂ν,
      Real.log |Q.extendedInverseCoordinate (t + center) - s| ≤
        Real.log |t - Q.centeredRearrangement center s| := by
    filter_upwards [hsupport, hne] with s hs hsne
    have hdistance :=
      Q.abs_extendedInverseCoordinate_sub_le_abs_sub_rearrangement
        ht hs
    have hdistanceCentered :
        |Q.extendedInverseCoordinate (t + center) - s| ≤
          |t - Q.centeredRearrangement center s| := by
      have heq :
          t + center - Q.rearrangement s =
            t - Q.centeredRearrangement center s := by
        unfold centeredRearrangement
        ring
      rw [← heq]
      exact hdistance
    exact Real.log_le_log
      (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsne)))
      hdistanceCentered
  have hkernelMeasurable : Measurable
      (fun y : ℝ ↦ Real.log |t - y|) :=
    Real.measurable_log.comp
      ((continuous_id.abs : Continuous (fun x : ℝ => |x|)).measurable.comp
        (measurable_const.sub measurable_id))
  unfold taoTrialMeasurePotential
  rw [integral_map
    (Q.measurable_centeredRearrangement center).aemeasurable
    hkernelMeasurable.aestronglyMeasurable]
  exact neg_le_neg (integral_mono_ae hsource htarget hpoint)
theorem integrable_log_sub_centeredRearrangement
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : Polynomial ℝ) (hf : IsAdmissible f) (center : ℝ)
    {t : ℝ} (htRoot : t ∈ Icc (-1 : ℝ) 1)
    (htLeft : Q.left ≤ t + center)
    (hsupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper)
    (hsingleton : ν {Q.extendedInverseCoordinate (t + center)} = 0)
    (hsource : Integrable
      (fun s ↦ Real.log |Q.extendedInverseCoordinate (t + center) - s|) ν)
    (htargetMem : ∀ᵐ s ∂ν,
      Q.centeredRearrangement center s ∈ closedUnitSublevelSet f) :
    Integrable
      (fun s ↦ Real.log |t - Q.centeredRearrangement center s|) ν := by
  have htargetMeasurable : Measurable
      (fun s ↦ Real.log |t - Q.centeredRearrangement center s|) :=
    Real.measurable_log.comp
      ((continuous_id.abs : Continuous (fun x : ℝ => |x|)).measurable.comp
        (measurable_const.sub
          (Q.measurable_centeredRearrangement center)))
  have hmajorant : Integrable
      (fun s ↦ abs (Real.log
        |Q.extendedInverseCoordinate (t + center) - s|) + 3) ν := by
    simpa only [Real.norm_eq_abs] using!
      hsource.norm.add (integrable_const (3 : ℝ))
  apply Integrable.mono' hmajorant
    htargetMeasurable.aestronglyMeasurable
  have hne : ∀ᵐ s ∂ν,
      s ≠ Q.extendedInverseCoordinate (t + center) := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! hsingleton
  filter_upwards [hsupport, hne, htargetMem] with s hs hsne hsTarget
  have hdistance :=
    Q.abs_extendedInverseCoordinate_sub_le_abs_sub_rearrangement
      htLeft hs
  have heq :
      t + center - Q.rearrangement s =
        t - Q.centeredRearrangement center s := by
    unfold centeredRearrangement
    ring
  rw [heq] at hdistance
  have hlogLower :
      Real.log |Q.extendedInverseCoordinate (t + center) - s| ≤
        Real.log |t - Q.centeredRearrangement center s| :=
    Real.log_le_log
      (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsne))) hdistance
  have htargetBounds := closedUnitSublevelSet_subset_Icc hf hsTarget
  have hdistanceUpper :
      |t - Q.centeredRearrangement center s| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [htRoot.1, htRoot.2,
      htargetBounds.1, htargetBounds.2]
  have hlogUpper :
      Real.log |t - Q.centeredRearrangement center s| ≤ 3 :=
    (Real.log_le_self (abs_nonneg _)).trans hdistanceUpper
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hsourceAbs := neg_abs_le
      (Real.log |Q.extendedInverseCoordinate (t + center) - s|)
    linarith [abs_nonneg
      (Real.log |Q.extendedInverseCoordinate (t + center) - s|)]
  · linarith [abs_nonneg
      (Real.log |Q.extendedInverseCoordinate (t + center) - s|)]
theorem not_taoEmpiricalPotential_nonneg_ae_of_centeredQuantile_pushforward
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (center : ℝ) (hleft : Q.left = center - 1)
    (hsupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper)
    (hsingleton : ∀ s ∈ Icc (center - 1) (center + 1),
      ν {s} = 0)
    (hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable
        (fun s ↦ Real.log |Q.extendedInverseCoordinate (t + center) - s|) ν)
    (htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable
        (fun s ↦ Real.log |t - Q.centeredRearrangement center s|) ν)
    (htrial : ∀ s ∈ Icc (center - 1) (center + 1),
      taoTrialMeasurePotential ν s < 0) :
    ¬ ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
      0 ≤ taoEmpiricalPotential f hf x := by
  have htLeft : ∀ t ∈ Icc (-1 : ℝ) 1,
      Q.left ≤ t + center := by
    intro t ht
    rw [hleft]
    linarith [ht.1]
  have hs₀root : ∀ t ∈ Icc (-1 : ℝ) 1,
      Q.extendedInverseCoordinate (t + center) ∈
        Icc (center - 1) (center + 1) := by
    intro t ht
    exact Q.extendedInverseCoordinate_mem_centeredRootInterval
      center hleft ht
  have hpushed : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoTrialMeasurePotential
          (Measure.map (Q.centeredRearrangement center) ν) t < 0 := by
    intro t ht
    exact (Q.taoTrialMeasurePotential_map_centeredRearrangement_le
      ν center (htLeft t ht) hsupport
      (hsingleton _ (hs₀root t ht))
      (hsource t ht) (htarget t ht)).trans_lt
        (htrial _ (hs₀root t ht))
  have hkernel : ∀ r ∈ f.roots,
      Integrable (fun x ↦ Real.log |x - r|)
        (Measure.map (Q.centeredRearrangement center) ν) := by
    intro r hr
    have hrIcc : r ∈ Icc (-1 : ℝ) 1 := hf.root_mem_Icc hr
    have hmeasurable : Measurable (fun x : ℝ ↦ Real.log |x - r|) :=
      Real.measurable_log.comp
        ((continuous_id.abs : Continuous (fun x : ℝ => |x|)).measurable.comp
          (measurable_id.sub measurable_const))
    apply (integrable_map_measure
      hmeasurable.aestronglyMeasurable
      (Q.measurable_centeredRearrangement center).aemeasurable).mpr
    simpa only [Function.comp_apply, abs_sub_comm] using!
      htarget r hrIcc
  exact not_taoEmpiricalPotential_nonneg_ae_of_measure_trial
    f hf (Measure.map (Q.centeredRearrangement center) ν)
      hkernel hpushed
theorem false_of_centeredQuantile_pushforward_closedUnitSublevelSet
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (center : ℝ) (sourceTarget : Set ℝ)
    (hleft : Q.left = center - 1)
    (hF : Q.F = volumeCumulative sourceTarget Q.left)
    (hsourceClosed : IsClosed sourceTarget)
    (htranslate : ∀ x ∈ sourceTarget,
      x - center ∈ closedUnitSublevelSet f)
    (hsupport : ∀ᵐ s ∂ν,
      (s < Q.left ∧
          Q.centeredRearrangement center s ∈ closedUnitSublevelSet f) ∨
        s ∈ Ioc Q.left Q.upper)
    (hsingleton : ∀ s ∈ Icc (center - 1) (center + 1),
      ν {s} = 0)
    (hfiberSingleton : ∀ s,
      Q.centeredRearrangement center s ∈ rootSet f → ν {s} = 0)
    (hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable
        (fun s ↦ Real.log |Q.extendedInverseCoordinate (t + center) - s|) ν)
    (htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable
        (fun s ↦ Real.log |t - Q.centeredRearrangement center s|) ν)
    (htrial : ∀ s ∈ Icc (center - 1) (center + 1),
      taoTrialMeasurePotential ν s < 0) :
    False := by
  have hbasicSupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact Or.inl hsFixed.1
    · exact Or.inr ⟨hsInterval.1.le, hsInterval.2⟩
  have hpushedMem :
      ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
        x ∈ closedUnitSublevelSet f :=
    Q.ae_map_centeredRearrangement_mem_of_volumeCumulative
      sourceTarget (closedUnitSublevelSet f) center hF hsourceClosed
      (isClosed_closedUnitSublevelSet f) htranslate ν hsupport
  have hpushedRoots :
      (Measure.map (Q.centeredRearrangement center) ν) (rootSet f) = 0 :=
    Q.map_centeredRearrangement_rootSet_eq_zero
      f ν center hfiberSingleton
  have hpushedNonnegOn :
      ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
        x ∈ closedUnitSublevelSet f →
          0 ≤ taoEmpiricalPotential f hf x :=
    ae_taoEmpiricalPotential_nonneg_on_closedUnitSublevelSet
      hf (Measure.map (Q.centeredRearrangement center) ν) hpushedRoots
  have hpushedNonneg :
      ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
        0 ≤ taoEmpiricalPotential f hf x := by
    filter_upwards [hpushedMem, hpushedNonnegOn] with x hx hnonneg
    exact hnonneg hx
  exact
    (Q.not_taoEmpiricalPotential_nonneg_ae_of_centeredQuantile_pushforward
      f hf ν center hleft hbasicSupport hsingleton
      hsource htarget htrial) hpushedNonneg
theorem taoTrialMeasurePotential_map_rearrangement_le
    (ν : Measure ℝ) (hφ : AEMeasurable Q.rearrangement ν)
    {t : ℝ} (ht : t ∈ Icc Q.left Q.upper)
    (hsupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper)
    (hsingleton : ν {Q.inverseCoordinate t} = 0)
    (hsource : Integrable
      (fun s ↦ Real.log |Q.inverseCoordinate t - s|) ν)
    (htarget : Integrable
      (fun s ↦ Real.log |t - Q.rearrangement s|) ν) :
    taoTrialMeasurePotential (Measure.map Q.rearrangement ν) t ≤
      taoTrialMeasurePotential ν (Q.inverseCoordinate t) := by
  have hne : ∀ᵐ s ∂ν, s ≠ Q.inverseCoordinate t := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! hsingleton
  have hpoint : ∀ᵐ s ∂ν,
      Real.log |Q.inverseCoordinate t - s| ≤
        Real.log |t - Q.rearrangement s| := by
    filter_upwards [hsupport, hne] with s hs hsne
    have hdist : |Q.inverseCoordinate t - s| ≤
        |t - Q.rearrangement s| := by
      rcases hs with hsLeft | hsInterval
      · exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement_of_lt_left
          ht hsLeft
      · exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement hsInterval
    exact Real.log_le_log
      (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsne))) hdist
  have hkernelMeasurable : Measurable
      (fun y : ℝ ↦ Real.log |t - y|) :=
    Real.measurable_log.comp
      ((continuous_id.abs : Continuous (fun x : ℝ => |x|)).measurable.comp
        (measurable_const.sub measurable_id))
  unfold taoTrialMeasurePotential
  rw [integral_map hφ hkernelMeasurable.aestronglyMeasurable]
  exact neg_le_neg (integral_mono_ae hsource htarget hpoint)
theorem rootInterval_separator_general
    {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (hleft : Q.left = -1) (hupper : 1 ≤ Q.upper)
    (hlocation : ∀ i, 0 < w i →
      a i < Q.left ∨ a i ∈ Icc Q.left Q.upper)
    (hnocollision : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ i, 0 < w i →
      a i ≠ Q.inverseCoordinate t) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ s₀ ∈ Icc (-1 : ℝ) 1, ∀ i, 0 < w i →
        0 < |s₀ - a i| ∧
          |s₀ - a i| ≤ |t - Q.rearrangement (a i)| := by
  intro t ht
  have htQ : t ∈ Icc Q.left Q.upper := by
    constructor
    · rw [hleft]
      exact ht.1
    · exact ht.2.trans hupper
  let s₀ := Q.inverseCoordinate t
  have hs₀Q : s₀ ∈ Icc Q.left Q.upper := Q.inverseCoordinate_mem_Icc htQ
  have hs₀t : s₀ ≤ t := Q.inverseCoordinate_le htQ.1
  have hs₀root : s₀ ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [← hleft]
      exact hs₀Q.1
    · exact hs₀t.trans ht.2
  refine ⟨s₀, hs₀root, ?_⟩
  intro i hwi
  have hne : s₀ ≠ a i := Ne.symm (hnocollision t ht i hwi)
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr hne), ?_⟩
  rcases hlocation i hwi with hiLeft | hiInterval
  · exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement_of_lt_left
      htQ hiLeft
  · exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement hiInterval
theorem not_taoEmpiricalPotential_nonneg_ae_of_quantile_pushforward
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (hleft : Q.left = -1) (hupper : 1 ≤ Q.upper)
    (hφ : AEMeasurable Q.rearrangement ν)
    (hsupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper)
    (hsingleton : ∀ s ∈ Icc (-1 : ℝ) 1, ν {s} = 0)
    (hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log |Q.inverseCoordinate t - s|) ν)
    (htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log |t - Q.rearrangement s|) ν)
    (htrial : ∀ s ∈ Icc (-1 : ℝ) 1,
      taoTrialMeasurePotential ν s < 0) :
    ¬ ∀ᵐ x ∂(Measure.map Q.rearrangement ν),
      0 ≤ taoEmpiricalPotential f hf x := by
  have htQ : ∀ t ∈ Icc (-1 : ℝ) 1,
      t ∈ Icc Q.left Q.upper := by
    intro t ht
    constructor
    · rw [hleft]
      exact ht.1
    · exact ht.2.trans hupper
  have hs₀root : ∀ t ∈ Icc (-1 : ℝ) 1,
      Q.inverseCoordinate t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have hs₀Q := Q.inverseCoordinate_mem_Icc (htQ t ht)
    constructor
    · rw [← hleft]
      exact hs₀Q.1
    · exact (Q.inverseCoordinate_le (htQ t ht).1).trans ht.2
  have hpushed : ∀ t ∈ Icc (-1 : ℝ) 1,
      taoTrialMeasurePotential (Measure.map Q.rearrangement ν) t < 0 := by
    intro t ht
    exact (Q.taoTrialMeasurePotential_map_rearrangement_le ν hφ
      (htQ t ht) hsupport (hsingleton _ (hs₀root t ht))
      (hsource t ht) (htarget t ht)).trans_lt
        (htrial _ (hs₀root t ht))
  have hkernel : ∀ r ∈ f.roots,
      Integrable (fun x ↦ Real.log |x - r|)
        (Measure.map Q.rearrangement ν) := by
    intro r hr
    have hrIcc : r ∈ Icc (-1 : ℝ) 1 := hf.root_mem_Icc hr
    have hmeasurable : Measurable (fun x : ℝ ↦ Real.log |x - r|) :=
      Real.measurable_log.comp
        ((continuous_id.abs : Continuous (fun x : ℝ => |x|)).measurable.comp
          (measurable_id.sub measurable_const))
    apply (integrable_map_measure
      hmeasurable.aestronglyMeasurable hφ).mpr
    simpa only [Function.comp_apply, abs_sub_comm] using! htarget r hrIcc
  exact not_taoEmpiricalPotential_nonneg_ae_of_measure_trial
    f hf (Measure.map Q.rearrangement ν) hkernel hpushed
theorem false_of_quantile_pushforward_closedUnitSublevelSet
    (f : Polynomial ℝ) (hf : IsAdmissible f) (ν : Measure ℝ)
    (hleft : Q.left = -1) (hupper : 1 < Q.upper)
    (hF : Q.F = volumeCumulative (closedUnitSublevelSet f) Q.left)
    (hsupport : ∀ᵐ s ∂ν,
      (s < Q.left ∧ s ∈ closedUnitSublevelSet f) ∨
        s ∈ Ioc Q.left Q.upper)
    (hsingleton : ∀ s ∈ Ico Q.left Q.upper, ν {s} = 0)
    (hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log |Q.inverseCoordinate t - s|) ν)
    (htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log |t - Q.rearrangement s|) ν)
    (htrial : ∀ s ∈ Icc (-1 : ℝ) 1,
      taoTrialMeasurePotential ν s < 0) :
    False := by
  have hbasicSupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact Or.inl hsFixed.1
    · exact Or.inr ⟨hsInterval.1.le, hsInterval.2⟩
  have hrootSingleton : ∀ s ∈ Icc (-1 : ℝ) 1, ν {s} = 0 := by
    intro s hs
    apply hsingleton s
    constructor
    · rw [hleft]
      exact hs.1
    · exact hs.2.trans_lt hupper
  have hpushedMem : ∀ᵐ x ∂(Measure.map Q.rearrangement ν),
      x ∈ closedUnitSublevelSet f :=
    Q.ae_map_rearrangement_mem_of_volumeCumulative_of_isClosed
      (closedUnitSublevelSet f) hF
      (isClosed_closedUnitSublevelSet f) ν hsupport
  have hpushedRoots : (Measure.map Q.rearrangement ν) (rootSet f) = 0 :=
    Q.map_rearrangement_rootSet_eq_zero
      f hf ν hleft hupper hsingleton
  have hpushedNonnegOn : ∀ᵐ x ∂(Measure.map Q.rearrangement ν),
      x ∈ closedUnitSublevelSet f →
        0 ≤ taoEmpiricalPotential f hf x :=
    ae_taoEmpiricalPotential_nonneg_on_closedUnitSublevelSet
      hf (Measure.map Q.rearrangement ν) hpushedRoots
  have hpushedNonneg : ∀ᵐ x ∂(Measure.map Q.rearrangement ν),
      0 ≤ taoEmpiricalPotential f hf x := by
    filter_upwards [hpushedMem, hpushedNonnegOn] with x hx hnonneg
    exact hnonneg hx
  exact (Q.not_taoEmpiricalPotential_nonneg_ae_of_quantile_pushforward
    f hf ν hleft hupper.le Q.measurable_rearrangement.aemeasurable
    hbasicSupport hrootSingleton hsource htarget htrial) hpushedNonneg
theorem rootInterval_separator
    {ι : Type*} [Fintype ι] (w a : ι → ℝ)
    (hleft : Q.left = -1) (hupper : 1 < Q.upper)
    (hlocation : ∀ i, 0 < w i →
      a i < Q.left ∨ a i = Q.upper) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ s₀ ∈ Icc (-1 : ℝ) 1, ∀ i, 0 < w i →
        0 < |s₀ - a i| ∧
          |s₀ - a i| ≤ |t - Q.rearrangement (a i)| := by
  intro t ht
  have htQ : t ∈ Icc Q.left Q.upper := by
    constructor
    · rw [hleft]
      exact ht.1
    · exact ht.2.trans hupper.le
  let s₀ := Q.inverseCoordinate t
  have hs₀Q : s₀ ∈ Icc Q.left Q.upper := Q.inverseCoordinate_mem_Icc htQ
  have hs₀t : s₀ ≤ t := Q.inverseCoordinate_le htQ.1
  have hs₀root : s₀ ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [← hleft]
      exact hs₀Q.1
    · exact hs₀t.trans ht.2
  refine ⟨s₀, hs₀root, ?_⟩
  intro i hwi
  rcases hlocation i hwi with hiLeft | hiUpper
  · have hiS : a i < s₀ := hiLeft.trans_le hs₀Q.1
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hiS)), ?_⟩
    exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement_of_lt_left
      htQ hiLeft
  · have hs₀Upper : s₀ < a i := by
      rw [hiUpper]
      exact hs₀t.trans_lt (ht.2.trans_lt hupper)
    have hiMem : a i ∈ Icc Q.left Q.upper := by
      rw [hiUpper]
      exact ⟨Q.h_left_upper, le_rfl⟩
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hs₀Upper)), ?_⟩
    exact Q.abs_inverseCoordinate_sub_le_abs_sub_rearrangement hiMem
theorem exists_quantile_pushed_trial_atom_taoEmpiricalPotential_neg
    {ι : Type*} [Fintype ι] (f : Polynomial ℝ)
    (hf : IsAdmissible f) (w a : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hleft : Q.left = -1) (hupper : 1 < Q.upper)
    (hlocation : ∀ i, 0 < w i →
      a i < Q.left ∨ a i = Q.upper)
    (htrial : ∀ s ∈ Icc (-1 : ℝ) 1,
      taoFiniteTrialPotential w a s < 0) :
    ∃ i, 0 < w i ∧
      taoEmpiricalPotential f hf (Q.rearrangement (a i)) < 0 := by
  apply exists_pushed_trial_atom_taoEmpiricalPotential_neg
    f hf w a Q.rearrangement hw htrial
  exact Q.rootInterval_separator w a hleft hupper hlocation
end QuantileData
end
end Erdos1038
end
section
open scoped ENNReal
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
theorem isClosed_taoNormalizedRightTarget
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    IsClosed (taoNormalizedRightTarget f hf) := by
  exact (isClosed_leftNormalizedClosedTarget hf).inter isClosed_Ici
theorem taoNormalizedRightTarget_subset_Iic_four
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    taoNormalizedRightTarget f hf ⊆ Iic (4 : ℝ) := by
  intro x hx
  have hxTarget := hx.1
  change x + closedUnitSublevelLeft f hf ∈
    closedUnitSublevelSet f at hxTarget
  have hxUpper := (closedUnitSublevelSet_subset_Icc hf hxTarget).2
  have hleftMem := (closedUnitSublevelLeft_isLeast hf).1
  have hleftLower :=
    (closedUnitSublevelSet_subset_Icc hf hleftMem).1
  change x ≤ (4 : ℝ)
  linarith
theorem taoNormalizedRightTarget_mass_of_le
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f) :
    ENNReal.ofReal
        (taoUpperEdge - taoNormalizedSourceLeft f hf) ≤
      volume (taoNormalizedRightTarget f hf) := by
  let A := leftNormalizedClosedTarget f hf
  let l := taoNormalizedSourceLeft f hf
  let E := taoNormalizedRightTarget f hf
  have hl0 : 0 ≤ l := (taoNormalizedSourceLeft_pos hf hleft).le
  have hlM : l ≤ taoUpperEdge :=
    (taoNormalizedSourceLeft_lt_upperEdge hf).le
  have hAvolume : volume A = sublevelVolume f :=
    volume_leftNormalizedClosedTarget hf
  have hAsubset : A ⊆ Ici (0 : ℝ) :=
    leftNormalizedClosedTarget_subset_Ici_zero hf
  have hsplit : A = (A ∩ Iio l) ∪ E := by
    ext x
    constructor
    · intro hx
      by_cases hxl : x < l
      · exact Or.inl ⟨hx, hxl⟩
      · exact Or.inr ⟨hx, le_of_not_gt hxl⟩
    · rintro (hx | hx) <;> exact hx.1
  have hleftPart : volume (A ∩ Iio l) ≤ ENNReal.ofReal l := by
    calc
      volume (A ∩ Iio l) ≤ volume (Ico (0 : ℝ) l) := by
        apply measure_mono
        intro x hx
        exact ⟨hAsubset hx.1, hx.2⟩
      _ = ENNReal.ofReal l := by
        rw [Real.volume_Ico]
        simp
  have htotal : ENNReal.ofReal taoUpperEdge ≤
      ENNReal.ofReal l + volume E := by
    calc
      ENNReal.ofReal taoUpperEdge ≤ volume A := by
        rw [hAvolume]
        exact hvolume
      _ = volume ((A ∩ Iio l) ∪ E) :=
        congrArg (volume : Set ℝ → ℝ≥0∞) hsplit
      _ ≤ volume (A ∩ Iio l) + volume E := by
        exact measure_union_le (μ := (volume : Measure ℝ)) _ _
      _ ≤ ENNReal.ofReal l + volume E :=
        show _ from add_le_add hleftPart le_rfl
  apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
  calc
    ENNReal.ofReal l + ENNReal.ofReal (taoUpperEdge - l) =
        ENNReal.ofReal taoUpperEdge := by
      rw [← ENNReal.ofReal_add hl0 (sub_nonneg.mpr hlM)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal l + volume E := htotal
theorem exists_closedTarget_quantileData
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge < sublevelVolume f) :
    ∃ Q : QuantileData,
      Q.left = taoNormalizedSourceLeft f hf ∧
      Q.upper = taoUpperEdge ∧
      Q.F = volumeCumulative (taoNormalizedRightTarget f hf)
        (taoNormalizedSourceLeft f hf) ∧
      ∀ x ∈ Ioc (taoNormalizedSourceLeft f hf) taoUpperEdge,
        Q.rearrangement x ∈ taoNormalizedRightTarget f hf := by
  let E := taoNormalizedRightTarget f hf
  let l := taoNormalizedSourceLeft f hf
  have hlu : l ≤ taoUpperEdge :=
    (taoNormalizedSourceLeft_lt_upperEdge hf).le
  have hmass : ENNReal.ofReal (taoUpperEdge - l) < volume E := by
    exact taoNormalizedRightTarget_mass hf hleft hvolume
  rcases exists_volumeCumulative_cap E l taoUpperEdge hlu
      (taoNormalizedRightTarget_subset_Ici hf) hmass with
    ⟨cap, hlcap, htop⟩
  let Q : QuantileData := volumeQuantileData E l taoUpperEdge cap
    hlu hlcap htop.le
  refine ⟨Q, rfl, rfl, rfl, ?_⟩
  intro x hx
  exact Q.rearrangement_mem_of_volumeCumulative_of_isClosed
    E rfl (isClosed_taoNormalizedRightTarget hf) hx
theorem exists_closedTarget_quantileData_of_le
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hleft : closedUnitSublevelLeft f hf < -Real.sqrt 2)
    (hvolume : ENNReal.ofReal taoUpperEdge ≤ sublevelVolume f) :
    ∃ Q : QuantileData,
      Q.left = taoNormalizedSourceLeft f hf ∧
      Q.upper = taoUpperEdge ∧
      Q.F = volumeCumulative (taoNormalizedRightTarget f hf)
        (taoNormalizedSourceLeft f hf) ∧
      ∀ x ∈ Ioc (taoNormalizedSourceLeft f hf) taoUpperEdge,
        Q.rearrangement x ∈ taoNormalizedRightTarget f hf := by
  let E := taoNormalizedRightTarget f hf
  let l := taoNormalizedSourceLeft f hf
  have hlu : l ≤ taoUpperEdge :=
    (taoNormalizedSourceLeft_lt_upperEdge hf).le
  have hlcap : l ≤ (4 : ℝ) := by
    have hMfour : taoUpperEdge < 4 := by
      unfold taoUpperEdge
      nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
    exact hlu.trans hMfour.le
  have hmass : ENNReal.ofReal (taoUpperEdge - l) ≤ volume E := by
    exact taoNormalizedRightTarget_mass_of_le hf hleft hvolume
  have htop : taoUpperEdge - l ≤ volumeCumulative E l 4 := by
    exact volumeCumulative_at_bounded_cap E l taoUpperEdge 4
      (taoNormalizedRightTarget_subset_Ici hf)
      (taoNormalizedRightTarget_subset_Iic_four hf) hmass
  let Q : QuantileData := volumeQuantileData E l taoUpperEdge 4
    hlu hlcap htop
  refine ⟨Q, rfl, rfl, rfl, ?_⟩
  intro x hx
  exact Q.rearrangement_mem_of_volumeCumulative_of_isClosed
    E rfl (isClosed_taoNormalizedRightTarget hf) hx
end
end Erdos1038
end
section
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
namespace QuantileData
private theorem self_le_rearrangement_of_left_le
    (Q : QuantileData) {x : ℝ} (hx : Q.left ≤ x) :
    x ≤ Q.rearrangement x := by
  have hleftMem : Q.left ∈ Icc Q.left Q.upper :=
    ⟨le_rfl, Q.h_left_upper⟩
  have hbase : Q.left ≤ Q.rearrangement Q.left := by
    rw [Q.rearrangement_of_mem hleftMem]
    exact Q.self_le_quantile ⟨Q.left, hleftMem⟩
  have hexpansive := Q.rearrangement_expansive hx
  linarith
theorem centeredRearrangement_mem_rootSet_imp_source_mem
    (Q : QuantileData) (f : Polynomial ℝ) (hf : IsAdmissible f)
    (center : ℝ) (hleft : Q.left = center - 1)
    {s : ℝ} (hs : Q.centeredRearrangement center s ∈ rootSet f) :
    s ∈ Icc (center - 1) (center + 1) := by
  have hroot : Q.centeredRearrangement center s ∈ Icc (-1 : ℝ) 1 :=
    hf.root_mem_Icc (mem_rootSet_iff.mp hs)
  have hsourceLower : center - 1 ≤ s := by
    apply le_of_not_gt
    intro hslt
    have hsQ : s < Q.left := by rwa [hleft]
    rw [centeredRearrangement, Q.rearrangement_of_lt_left hsQ] at hroot
    linarith [hroot.1]
  have hQle : Q.left ≤ s := by rwa [hleft]
  have hself := self_le_rearrangement_of_left_le Q hQle
  constructor
  · exact hsourceLower
  · change Q.rearrangement s - center ∈ Icc (-1 : ℝ) 1 at hroot
    linarith [hroot.2]
theorem false_of_normalizedCenteredQuantile_pushforward
    (Q : QuantileData) (f : Polynomial ℝ) (hf : IsAdmissible f)
    (ν : Measure ℝ)
    (hleft : Q.left = taoNormalizedSourceLeft f hf)
    (hF : Q.F = volumeCumulative (taoNormalizedRightTarget f hf) Q.left)
    (hsupport : ∀ᵐ s ∂ν,
      (s < Q.left ∧
          Q.centeredRearrangement (taoNormalizedCenter f hf) s ∈
            closedUnitSublevelSet f) ∨
        s ∈ Ioc Q.left Q.upper)
    (hsingleton : ∀ s ∈
        Icc (taoNormalizedCenter f hf - 1)
          (taoNormalizedCenter f hf + 1),
      ν {s} = 0)
    (hsource : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |Q.extendedInverseCoordinate
          (t + taoNormalizedCenter f hf) - s|) ν)
    (htarget : ∀ t ∈ Icc (-1 : ℝ) 1,
      Integrable (fun s ↦ Real.log
        |t - Q.centeredRearrangement (taoNormalizedCenter f hf) s|) ν)
    (htrial : ∀ s ∈
        Icc (taoNormalizedCenter f hf - 1)
          (taoNormalizedCenter f hf + 1),
      taoTrialMeasurePotential ν s < 0) :
    False := by
  let center := taoNormalizedCenter f hf
  have hleftCenter : Q.left = center - 1 := by
    simpa [center, taoNormalizedSourceLeft] using! hleft
  have hbasicSupport : ∀ᵐ s ∂ν,
      s < Q.left ∨ s ∈ Icc Q.left Q.upper := by
    filter_upwards [hsupport] with s hs
    rcases hs with hsFixed | hsInterval
    · exact Or.inl hsFixed.1
    · exact Or.inr ⟨hsInterval.1.le, hsInterval.2⟩
  have hpushedMem :
      ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
        x ∈ closedUnitSublevelSet f := by
    apply Q.ae_map_centeredRearrangement_mem_of_volumeCumulative
      (taoNormalizedRightTarget f hf) (closedUnitSublevelSet f) center
      hF (isClosed_taoNormalizedRightTarget hf)
      (isClosed_closedUnitSublevelSet f)
    · intro x hx
      have hxTarget := hx.1
      change x + closedUnitSublevelLeft f hf ∈
        closedUnitSublevelSet f at hxTarget
      change x - center ∈ closedUnitSublevelSet f
      simpa [center, taoNormalizedCenter, sub_eq_add_neg] using! hxTarget
    · simpa [center] using! hsupport
  have hpushedRoots :
      (Measure.map (Q.centeredRearrangement center) ν) (rootSet f) = 0 := by
    apply Q.map_centeredRearrangement_rootSet_eq_zero f ν center
    intro s hs
    apply hsingleton s
    simpa [center] using!
      Q.centeredRearrangement_mem_rootSet_imp_source_mem
        f hf center hleftCenter hs
  have hpushedNonnegOn :
      ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
        x ∈ closedUnitSublevelSet f →
          0 ≤ taoEmpiricalPotential f hf x :=
    ae_taoEmpiricalPotential_nonneg_on_closedUnitSublevelSet hf
      (Measure.map (Q.centeredRearrangement center) ν) hpushedRoots
  have hpushedNonneg :
      ∀ᵐ x ∂(Measure.map (Q.centeredRearrangement center) ν),
        0 ≤ taoEmpiricalPotential f hf x := by
    filter_upwards [hpushedMem, hpushedNonnegOn] with x hx hnonneg
    exact hnonneg hx
  have hnot := Q.not_taoEmpiricalPotential_nonneg_ae_of_centeredQuantile_pushforward
    f hf ν center hleftCenter hbasicSupport
      (by simpa [center] using! hsingleton)
      (by simpa [center] using! hsource)
      (by simpa [center] using! htarget)
      (by simpa [center] using! htrial)
  exact hnot hpushedNonneg
end QuantileData
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def taoCaseOneGap (t : ℝ) : ℝ :=
  Real.log (t + 1) * Real.log (taoUpperEdge - (t - 1)) -
    (-Real.log (t - 1)) * (-Real.log (taoUpperEdge - (t + 1)))
def taoCaseOneGapDerivative (t : ℝ) : ℝ :=
  Real.log (taoUpperEdge - (t - 1)) / (t + 1) -
    Real.log (t + 1) / (taoUpperEdge - (t - 1)) -
    Real.log (taoUpperEdge - (t + 1)) / (t - 1) +
    Real.log (t - 1) / (taoUpperEdge - (t + 1))
theorem hasDerivAt_taoCaseOneGap {t : ℝ}
    (hleft : t - 1 ≠ 0) (hright : t + 1 ≠ 0)
    (hfarLeft : taoUpperEdge - (t - 1) ≠ 0)
    (hfarRight : taoUpperEdge - (t + 1) ≠ 0) :
    HasDerivAt taoCaseOneGap (taoCaseOneGapDerivative t) t := by
  have hlogLeft : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1))
      (1 / (t - 1)) t := by
    simpa only [one_div] using! ((hasDerivAt_id t).sub_const 1).log hleft
  have hlogRight : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1))
      (1 / (t + 1)) t := by
    simpa only [one_div] using! ((hasDerivAt_id t).add_const 1).log hright
  have hlogFarLeft : HasDerivAt
      (fun x : ℝ ↦ Real.log (taoUpperEdge - (x - 1)))
      (-1 / (taoUpperEdge - (t - 1))) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using!
      (((hasDerivAt_const t taoUpperEdge).sub
        ((hasDerivAt_id t).sub_const 1)).log hfarLeft)
  have hlogFarRight : HasDerivAt
      (fun x : ℝ ↦ Real.log (taoUpperEdge - (x + 1)))
      (-1 / (taoUpperEdge - (t + 1))) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using!
      (((hasDerivAt_const t taoUpperEdge).sub
        ((hasDerivAt_id t).add_const 1)).log hfarRight)
  have hfun : taoCaseOneGap = fun x : ℝ ↦
      Real.log (x + 1) * Real.log (taoUpperEdge - (x - 1)) -
        Real.log (x - 1) * Real.log (taoUpperEdge - (x + 1)) := by
    funext x
    unfold taoCaseOneGap
    ring
  rw [hfun]
  convert! (hlogRight.mul hlogFarLeft).sub
    (hlogLeft.mul hlogFarRight) using 1
  unfold taoCaseOneGapDerivative
  field_simp [hleft, hright, hfarLeft, hfarRight]
  ring
theorem taoCaseOneGapDerivative_at_sqrt_two :
    taoCaseOneGapDerivative (Real.sqrt 2) = 0 := by
  have hfarLeft :
      taoUpperEdge - (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
    unfold taoUpperEdge
    ring
  have hfarRight :
      taoUpperEdge - (Real.sqrt 2 + 1) = Real.sqrt 2 - 1 := by
    unfold taoUpperEdge
    ring
  unfold taoCaseOneGapDerivative
  rw [hfarLeft, hfarRight]
  ring
theorem taoCaseOneGap_at_sqrt_two :
    taoCaseOneGap (Real.sqrt 2) = 0 := by
  have hfarLeft :
      taoUpperEdge - (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 := by
    unfold taoUpperEdge
    ring
  have hfarRight :
      taoUpperEdge - (Real.sqrt 2 + 1) = Real.sqrt 2 - 1 := by
    unfold taoUpperEdge
    ring
  unfold taoCaseOneGap
  rw [hfarLeft, hfarRight]
  have hsqrtPos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hleft : Real.sqrt 2 - 1 ≠ 0 :=
    sub_ne_zero.mpr one_lt_sqrt_two.ne'
  have hright : Real.sqrt 2 + 1 ≠ 0 := by positivity
  have hprod : (Real.sqrt 2 - 1) * (Real.sqrt 2 + 1) = 1 := by
    nlinarith [sqrt_two_sq]
  have hlogsum :
      Real.log (Real.sqrt 2 - 1) + Real.log (Real.sqrt 2 + 1) = 0 := by
    rw [← Real.log_mul hleft hright, hprod, Real.log_one]
  have hlogneg :
      Real.log (Real.sqrt 2 - 1) = -Real.log (Real.sqrt 2 + 1) := by
    linarith
  rw [hlogneg]
  ring
theorem taoCaseOneGap_pos_iff_ratio {t : ℝ}
    (hMl : 1 < taoUpperEdge - (t - 1))
    (hMr0 : 0 < taoUpperEdge - (t + 1))
    (hMr1 : taoUpperEdge - (t + 1) < 1) :
    0 < taoCaseOneGap t ↔
      -Real.log (t - 1) /
          Real.log (taoUpperEdge - (t - 1)) <
        Real.log (t + 1) /
          (-Real.log (taoUpperEdge - (t + 1))) := by
  have hB : 0 < Real.log (taoUpperEdge - (t - 1)) :=
    Real.log_pos hMl
  have hD : 0 < -Real.log (taoUpperEdge - (t + 1)) :=
    neg_pos.mpr (Real.log_neg hMr0 hMr1)
  rw [div_lt_div_iff₀ hB hD]
  unfold taoCaseOneGap
  constructor <;> intro h <;> nlinarith
def taoCaseOneGapInterval
    (logLeft logFarLeft logRight logFarRight : RatInterval) : RatInterval :=
  RatInterval.sub
    (RatInterval.mul logRight logFarLeft)
    (RatInterval.mul (RatInterval.neg logLeft) (RatInterval.neg logFarRight))
def evalTaoCaseOneGapInterval
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let left := RatInterval.sub T (RatInterval.point 1)
  let right := RatInterval.add T (RatInterval.point 1)
  let farLeft := RatInterval.sub M left
  let farRight := RatInterval.sub M right
  let logLeft ← RatInterval.logDyadic? precision left
  let logFarLeft ← RatInterval.logDyadic? precision farLeft
  let logRight ← RatInterval.logDyadic? precision right
  let logFarRight ← RatInterval.logDyadic? precision farRight
  pure (taoCaseOneGapInterval
    logLeft logFarLeft logRight logFarRight)
theorem taoCaseOneGapInterval_contains
    {precision : Nat} {T S logLeft logFarLeft logRight logFarRight : RatInterval}
    {t : ℝ}
    (hT : T.Contains t)
    (hS : S.Contains (Real.sqrt 2))
    (hlogLeft :
      RatInterval.logDyadic? precision
        (RatInterval.sub T (RatInterval.point 1)) = some logLeft)
    (hlogFarLeft :
      RatInterval.logDyadic? precision
        (RatInterval.sub
          (RatInterval.mul (RatInterval.point 2) S)
          (RatInterval.sub T (RatInterval.point 1))) = some logFarLeft)
    (hlogRight :
      RatInterval.logDyadic? precision
        (RatInterval.add T (RatInterval.point 1)) = some logRight)
    (hlogFarRight :
      RatInterval.logDyadic? precision
        (RatInterval.sub
          (RatInterval.mul (RatInterval.point 2) S)
          (RatInterval.add T (RatInterval.point 1))) = some logFarRight) :
    (taoCaseOneGapInterval
      logLeft logFarLeft logRight logFarRight).Contains
        (taoCaseOneGap t) := by
  have hOne := RatInterval.point_contains (1 : Rat)
  have hTwo := RatInterval.point_contains (2 : Rat)
  have hleft := RatInterval.sub_contains hT hOne
  have hright := RatInterval.add_contains hT hOne
  have hM := RatInterval.mul_contains hTwo hS
  have hfarLeft := RatInterval.sub_contains hM hleft
  have hfarRight := RatInterval.sub_contains hM hright
  have hlogLeftContains := RatInterval.logDyadic_contains hleft hlogLeft
  have hlogFarLeftContains := RatInterval.logDyadic_contains hfarLeft hlogFarLeft
  have hlogRightContains := RatInterval.logDyadic_contains hright hlogRight
  have hlogFarRightContains := RatInterval.logDyadic_contains hfarRight hlogFarRight
  have hfirst := RatInterval.mul_contains
    hlogRightContains hlogFarLeftContains
  have hsecond := RatInterval.mul_contains
    (RatInterval.neg_contains hlogLeftContains)
    (RatInterval.neg_contains hlogFarRightContains)
  have hgap := RatInterval.sub_contains hfirst hsecond
  simpa only [taoCaseOneGapInterval, taoCaseOneGap, taoUpperEdge,
    Rat.cast_ofNat, Rat.cast_one] using! hgap
theorem taoCaseOneGap_pos_of_interval
    {I : RatInterval} {t : ℝ} (hI : I.Contains (taoCaseOneGap t))
    (hpositive : 0 < I.lo) :
    0 < taoCaseOneGap t := by
  have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpositive
  exact hlo.trans_le hI.1
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
set_option maxRecDepth 100000 in
def taoCaseOneGapSecondDerivative (t : ℝ) : ℝ :=
  -2 / ((t + 1) * (taoUpperEdge - (t - 1))) -
    Real.log (taoUpperEdge - (t - 1)) / (t + 1) ^ 2 -
    Real.log (t + 1) / (taoUpperEdge - (t - 1)) ^ 2 +
    2 / ((t - 1) * (taoUpperEdge - (t + 1))) +
    Real.log (taoUpperEdge - (t + 1)) / (t - 1) ^ 2 +
    Real.log (t - 1) / (taoUpperEdge - (t + 1)) ^ 2
set_option maxRecDepth 100000 in
theorem hasDerivAt_taoCaseOneGapDerivative {t : ℝ}
    (hleft : t - 1 ≠ 0) (hright : t + 1 ≠ 0)
    (hfarLeft : taoUpperEdge - (t - 1) ≠ 0)
    (hfarRight : taoUpperEdge - (t + 1) ≠ 0) :
    HasDerivAt taoCaseOneGapDerivative
      (taoCaseOneGapSecondDerivative t) t := by
  have hLeft : HasDerivAt (fun x : ℝ ↦ x - 1) 1 t :=
    (hasDerivAt_id t).sub_const 1
  have hRight : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t :=
    (hasDerivAt_id t).add_const 1
  have hFarLeft : HasDerivAt
      (fun x : ℝ ↦ taoUpperEdge - (x - 1)) (-1) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using!
      (hasDerivAt_const t taoUpperEdge).sub hLeft
  have hFarRight : HasDerivAt
      (fun x : ℝ ↦ taoUpperEdge - (x + 1)) (-1) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub] using!
      (hasDerivAt_const t taoUpperEdge).sub hRight
  have hlogLeft : HasDerivAt (fun x : ℝ ↦ Real.log (x - 1))
      (1 / (t - 1)) t := by
    simpa only [one_div] using! hLeft.log hleft
  have hlogRight : HasDerivAt (fun x : ℝ ↦ Real.log (x + 1))
      (1 / (t + 1)) t := by
    simpa only [one_div] using! hRight.log hright
  have hlogFarLeft : HasDerivAt
      (fun x : ℝ ↦ Real.log (taoUpperEdge - (x - 1)))
      (-1 / (taoUpperEdge - (t - 1))) t := by
    simpa only using! hFarLeft.log hfarLeft
  have hlogFarRight : HasDerivAt
      (fun x : ℝ ↦ Real.log (taoUpperEdge - (x + 1)))
      (-1 / (taoUpperEdge - (t + 1))) t := by
    simpa only using! hFarRight.log hfarRight
  unfold taoCaseOneGapDerivative
  convert! (((hlogFarLeft.div hRight hright).sub
    (hlogRight.div hFarLeft hfarLeft)).sub
    (hlogFarRight.div hLeft hleft)).add
    (hlogLeft.div hFarRight hfarRight) using 1
  unfold taoCaseOneGapSecondDerivative
  field_simp [hleft, hright, hfarLeft, hfarRight]
  ring
set_option maxRecDepth 100000 in
theorem taoCaseOneInitial_geometry {t : ℝ}
    (htLower : Real.sqrt 2 ≤ t) (htUpper : t ≤ 3 / 2) :
    t - 1 ≠ 0 ∧ t + 1 ≠ 0 ∧
      taoUpperEdge - (t - 1) ≠ 0 ∧
      taoUpperEdge - (t + 1) ≠ 0 := by
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := seven_fifths_lt_sqrt_two
  unfold taoUpperEdge
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith
set_option maxRecDepth 100000 in
def evalTaoCaseOneGapSecondDerivativeInterval
    (precision : Nat) (T : RatInterval) : Option RatInterval := do
  let S ← RatInterval.fastSqrt? precision (RatInterval.point 2)
  let M := RatInterval.mul (RatInterval.point 2) S
  let left := RatInterval.sub T (RatInterval.point 1)
  let right := RatInterval.add T (RatInterval.point 1)
  let farLeft := RatInterval.sub M left
  let farRight := RatInterval.sub M right
  let logLeft ← RatInterval.logDyadic? precision left
  let logRight ← RatInterval.logDyadic? precision right
  let logFarLeft ← RatInterval.logDyadic? precision farLeft
  let logFarRight ← RatInterval.logDyadic? precision farRight
  let t₁ ← RatInterval.div? (RatInterval.point (-2))
    (RatInterval.mul right farLeft)
  let t₂ ← RatInterval.div? (RatInterval.neg logFarLeft)
    (RatInterval.powNat 2 right)
  let t₃ ← RatInterval.div? (RatInterval.neg logRight)
    (RatInterval.powNat 2 farLeft)
  let t₄ ← RatInterval.div? (RatInterval.point 2)
    (RatInterval.mul left farRight)
  let t₅ ← RatInterval.div? logFarRight
    (RatInterval.powNat 2 left)
  let t₆ ← RatInterval.div? logLeft
    (RatInterval.powNat 2 farRight)
  pure (RatInterval.add
    (RatInterval.add (RatInterval.add t₁ t₂) (RatInterval.add t₃ t₄))
    (RatInterval.add t₅ t₆))
set_option maxRecDepth 100000 in
def taoCaseOneSecondDerivativePositive
    (precision : Nat) (T : RatInterval) : Bool :=
  match evalTaoCaseOneGapSecondDerivativeInterval precision T with
  | some J => decide (0 < J.lo)
  | none => false
set_option maxRecDepth 100000 in
def taoCaseOneGapPositive (precision : Nat) (T : RatInterval) : Bool :=
  match evalTaoCaseOneGapInterval precision T with
  | some J => decide (0 < J.lo)
  | none => false
set_option maxRecDepth 100000 in
theorem evalTaoCaseOneGapSecondDerivativeInterval_contains
    {precision : Nat} {T J : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : evalTaoCaseOneGapSecondDerivativeInterval precision T = some J) :
    J.Contains (taoCaseOneGapSecondDerivative t) := by
  simp only [evalTaoCaseOneGapSecondDerivativeInterval,
    Bind.bind, Option.bind_eq_some_iff] at hEval
  rcases hEval with
    ⟨S, hS, logLeft, hlogLeft, logRight, hlogRight,
      logFarLeft, hlogFarLeft, logFarRight, hlogFarRight,
      t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, t₅, ht₅, t₆, ht₆, hJ⟩
  change some
    (RatInterval.add
      (RatInterval.add (RatInterval.add t₁ t₂) (RatInterval.add t₃ t₄))
      (RatInterval.add t₅ t₆)) = some J at hJ
  injection hJ with hJ
  subst J
  have hOne := RatInterval.point_contains (1 : Rat)
  have hTwo := RatInterval.point_contains (2 : Rat)
  have hNegTwo := RatInterval.point_contains (-2 : Rat)
  have hSContains := RatInterval.fastSqrt_contains
    (RatInterval.point_contains (2 : Rat)) hS
  have hM := RatInterval.mul_contains hTwo hSContains
  have hleft := RatInterval.sub_contains hT hOne
  have hright := RatInterval.add_contains hT hOne
  have hfarLeft := RatInterval.sub_contains hM hleft
  have hfarRight := RatInterval.sub_contains hM hright
  have hlogLeftContains := RatInterval.logDyadic_contains hleft hlogLeft
  have hlogRightContains := RatInterval.logDyadic_contains hright hlogRight
  have hlogFarLeftContains := RatInterval.logDyadic_contains hfarLeft hlogFarLeft
  have hlogFarRightContains := RatInterval.logDyadic_contains hfarRight hlogFarRight
  have ht₁Contains := RatInterval.div_contains hNegTwo
    (RatInterval.mul_contains hright hfarLeft) ht₁
  have ht₂Contains := RatInterval.div_contains
    (RatInterval.neg_contains hlogFarLeftContains)
    (RatInterval.powNat_contains 2 hright) ht₂
  have ht₃Contains := RatInterval.div_contains
    (RatInterval.neg_contains hlogRightContains)
    (RatInterval.powNat_contains 2 hfarLeft) ht₃
  have ht₄Contains := RatInterval.div_contains hTwo
    (RatInterval.mul_contains hleft hfarRight) ht₄
  have ht₅Contains := RatInterval.div_contains hlogFarRightContains
    (RatInterval.powNat_contains 2 hleft) ht₅
  have ht₆Contains := RatInterval.div_contains hlogLeftContains
    (RatInterval.powNat_contains 2 hfarRight) ht₆
  have hsum := RatInterval.add_contains
    (RatInterval.add_contains
      (RatInterval.add_contains ht₁Contains ht₂Contains)
      (RatInterval.add_contains ht₃Contains ht₄Contains))
    (RatInterval.add_contains ht₅Contains ht₆Contains)
  convert! hsum using 1
  simp only [taoCaseOneGapSecondDerivative, taoUpperEdge,
    Rat.cast_ofNat, Rat.cast_one, Rat.cast_neg, pow_two,
    sub_eq_add_neg]
  ring
set_option maxRecDepth 100000 in
theorem evalTaoCaseOneGapInterval_contains_direct
    {precision : Nat} {T J : RatInterval} {t : ℝ}
    (hT : T.Contains t)
    (hEval : evalTaoCaseOneGapInterval precision T = some J) :
    J.Contains (taoCaseOneGap t) := by
  simp only [evalTaoCaseOneGapInterval, Bind.bind,
    Option.bind_eq_some_iff] at hEval
  rcases hEval with
    ⟨S, hS, logLeft, hlogLeft, logFarLeft, hlogFarLeft,
      logRight, hlogRight, logFarRight, hlogFarRight, hJ⟩
  change some (taoCaseOneGapInterval
    logLeft logFarLeft logRight logFarRight) = some J at hJ
  injection hJ with hJ
  subst J
  exact taoCaseOneGapInterval_contains hT
    (RatInterval.fastSqrt_contains (RatInterval.point_contains (2 : Rat)) hS)
    hlogLeft hlogFarLeft hlogRight hlogFarRight
set_option maxRecDepth 100000 in
def uniformRatIntervals : Rat → Rat → Nat → List RatInterval
  | _, _, 0 => []
  | start, step, n + 1 =>
      ⟨start, start + step⟩ ::
        uniformRatIntervals (start + step) step n
set_option maxRecDepth 100000 in
private def ratIntervalTailCovers
    (current finish : Rat) : List RatInterval → Bool
  | [] => decide (finish ≤ current)
  | I :: intervals =>
      decide (I.lo ≤ current) &&
        ratIntervalTailCovers I.hi finish intervals
set_option maxRecDepth 100000 in
def ratIntervalChainCovers
    (start finish : Rat) : List RatInterval → Bool
  | [] => false
  | I :: intervals =>
      decide (I.lo ≤ start) &&
        ratIntervalTailCovers I.hi finish intervals
set_option maxRecDepth 100000 in
private theorem exists_interval_of_tail_covers
    {current finish : Rat} {intervals : List RatInterval}
    (hcover : ratIntervalTailCovers current finish intervals = true)
    {x : ℝ} (hcurrent : (current : ℝ) < x)
    (hfinish : x ≤ (finish : ℝ)) :
    ∃ I ∈ intervals, I.Contains x := by
  induction intervals generalizing current with
  | nil =>
      simp only [ratIntervalTailCovers, decide_eq_true_eq] at hcover
      have hcoverReal : (finish : ℝ) ≤ (current : ℝ) := by
        exact_mod_cast hcover
      linarith
  | cons I intervals ih =>
      simp only [ratIntervalTailCovers, Bool.and_eq_true,
        decide_eq_true_eq] at hcover
      by_cases hxI : x ≤ (I.hi : ℝ)
      · refine ⟨I, by simp, ?_⟩
        constructor
        · have hlo : (I.lo : ℝ) ≤ (current : ℝ) := by
            exact_mod_cast hcover.1
          exact hlo.trans hcurrent.le
        · exact hxI
      · have hIhi : (I.hi : ℝ) < x := lt_of_not_ge hxI
        rcases ih hcover.2 hIhi with ⟨J, hJ, hxJ⟩
        exact ⟨J, by simp [hJ], hxJ⟩
set_option maxRecDepth 100000 in
theorem exists_interval_of_chain_covers
    {start finish : Rat} {intervals : List RatInterval}
    (hcover : ratIntervalChainCovers start finish intervals = true)
    {x : ℝ} (hstart : (start : ℝ) ≤ x)
    (hfinish : x ≤ (finish : ℝ)) :
    ∃ I ∈ intervals, I.Contains x := by
  cases intervals with
  | nil => simp [ratIntervalChainCovers] at hcover
  | cons I intervals =>
      simp only [ratIntervalChainCovers, Bool.and_eq_true,
        decide_eq_true_eq] at hcover
      by_cases hxI : x ≤ (I.hi : ℝ)
      · refine ⟨I, by simp, ?_⟩
        constructor
        · have hlo : (I.lo : ℝ) ≤ (start : ℝ) := by
            exact_mod_cast hcover.1
          exact hlo.trans (hstart)
        · exact hxI
      · have hIhi : (I.hi : ℝ) < x := lt_of_not_ge hxI
        rcases exists_interval_of_tail_covers hcover.2 hIhi hfinish with
          ⟨J, hJ, hxJ⟩
        exact ⟨J, by simp [hJ], hxJ⟩
set_option maxRecDepth 100000 in
theorem bool_predicate_of_all
    {α : Type*} {p : α → Bool} {xs : List α}
    (hall : xs.all p = true) {x : α} (hx : x ∈ xs) :
    p x = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hall.1
      · exact ih hall.2 hx
set_option maxRecDepth 100000 in
theorem taoCaseOneSecondDerivative_pos_of_certificate
    {precision : Nat} {I : RatInterval} {t : ℝ}
    (hI : I.Contains t)
    (hcert : taoCaseOneSecondDerivativePositive precision I = true) :
    0 < taoCaseOneGapSecondDerivative t := by
  cases hEval : evalTaoCaseOneGapSecondDerivativeInterval precision I with
  | none => simp [taoCaseOneSecondDerivativePositive, hEval] at hcert
  | some J =>
      have hlo : 0 < J.lo := by
        simpa [taoCaseOneSecondDerivativePositive, hEval] using! hcert
      have hloReal : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hlo
      exact hloReal.trans_le
        (evalTaoCaseOneGapSecondDerivativeInterval_contains hI hEval).1
set_option maxRecDepth 100000 in
theorem taoCaseOneGap_pos_of_certificate
    {precision : Nat} {I : RatInterval} {t : ℝ}
    (hI : I.Contains t)
    (hcert : taoCaseOneGapPositive precision I = true) :
    0 < taoCaseOneGap t := by
  cases hEval : evalTaoCaseOneGapInterval precision I with
  | none => simp [taoCaseOneGapPositive, hEval] at hcert
  | some J =>
      have hlo : 0 < J.lo := by
        simpa [taoCaseOneGapPositive, hEval] using! hcert
      have hloReal : (0 : ℝ) < (J.lo : ℝ) := by exact_mod_cast hlo
      exact hloReal.trans_le
        (evalTaoCaseOneGapInterval_contains_direct hI hEval).1
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
def taoCaseOneInitialIntervals : List RatInterval := [
  ⟨707 / 500, 1424759 / 1000000⟩,
  ⟨1424759 / 1000000, 28709 / 20000⟩,
  ⟨28709 / 20000, 723003 / 500000⟩,
  ⟨723003 / 500000, 1456363 / 1000000⟩,
  ⟨1456363 / 1000000, 1466461 / 1000000⟩,
  ⟨1466461 / 1000000, 1476249 / 1000000⟩,
  ⟨1476249 / 1000000, 1485679 / 1000000⟩,
  ⟨1485679 / 1000000, 747357 / 500000⟩,
  ⟨747357 / 500000, 3 / 2⟩]
def taoCaseOneDirectIntervals : List RatInterval := [
  ⟨3 / 2, 1501051 / 1000000⟩,
  ⟨1501051 / 1000000, 1502127 / 1000000⟩,
  ⟨1502127 / 1000000, 375807 / 250000⟩,
  ⟨375807 / 250000, 1504357 / 1000000⟩,
  ⟨1504357 / 1000000, 752757 / 500000⟩,
  ⟨752757 / 500000, 15067 / 10000⟩,
  ⟨15067 / 10000, 301583 / 200000⟩,
  ⟨301583 / 200000, 1509161 / 1000000⟩,
  ⟨1509161 / 1000000, 1510439 / 1000000⟩,
  ⟨1510439 / 1000000, 6047 / 4000⟩,
  ⟨6047 / 4000, 189137 / 125000⟩,
  ⟨189137 / 125000, 757239 / 500000⟩,
  ⟨757239 / 500000, 189487 / 125000⟩,
  ⟨189487 / 125000, 1517353 / 1000000⟩,
  ⟨1517353 / 1000000, 1518849 / 1000000⟩,
  ⟨1518849 / 1000000, 1520387 / 1000000⟩,
  ⟨1520387 / 1000000, 1521969 / 1000000⟩,
  ⟨1521969 / 1000000, 304719 / 200000⟩,
  ⟨304719 / 200000, 381317 / 250000⟩,
  ⟨381317 / 250000, 1526989 / 1000000⟩,
  ⟨1526989 / 1000000, 1528761 / 1000000⟩,
  ⟨1528761 / 1000000, 306117 / 200000⟩,
  ⟨306117 / 200000, 95779 / 62500⟩,
  ⟨95779 / 62500, 1534399 / 1000000⟩,
  ⟨1534399 / 1000000, 1536393 / 1000000⟩,
  ⟨1536393 / 1000000, 1538449 / 1000000⟩,
  ⟨1538449 / 1000000, 1540569 / 1000000⟩,
  ⟨1540569 / 1000000, 308551 / 200000⟩,
  ⟨308551 / 200000, 386253 / 250000⟩,
  ⟨386253 / 250000, 1547341 / 1000000⟩,
  ⟨1547341 / 1000000, 309949 / 200000⟩,
  ⟨309949 / 200000, 1552227 / 1000000⟩,
  ⟨1552227 / 1000000, 194349 / 125000⟩,
  ⟨194349 / 125000, 778721 / 500000⟩,
  ⟨778721 / 500000, 1560181 / 1000000⟩,
  ⟨1560181 / 1000000, 1563013 / 1000000⟩,
  ⟨1563013 / 1000000, 1565941 / 1000000⟩,
  ⟨1565941 / 1000000, 1568969 / 1000000⟩,
  ⟨1568969 / 1000000, 1572101 / 1000000⟩,
  ⟨1572101 / 1000000, 1575341 / 1000000⟩,
  ⟨1575341 / 1000000, 1578693 / 1000000⟩,
  ⟨1578693 / 1000000, 1582161 / 1000000⟩,
  ⟨1582161 / 1000000, 1585749 / 1000000⟩,
  ⟨1585749 / 1000000, 1589461 / 1000000⟩,
  ⟨1589461 / 1000000, 1593301 / 1000000⟩,
  ⟨1593301 / 1000000, 199659 / 125000⟩,
  ⟨199659 / 125000, 800689 / 500000⟩,
  ⟨800689 / 500000, 802811 / 500000⟩,
  ⟨802811 / 500000, 322001 / 200000⟩,
  ⟨322001 / 200000, 161453 / 100000⟩,
  ⟨161453 / 100000, 1619197 / 1000000⟩,
  ⟨1619197 / 1000000, 812003 / 500000⟩,
  ⟨812003 / 500000, 407239 / 250000⟩,
  ⟨407239 / 250000, 1634043 / 1000000⟩,
  ⟨1634043 / 1000000, 1639263 / 1000000⟩,
  ⟨1639263 / 1000000, 1644609 / 1000000⟩,
  ⟨1644609 / 1000000, 165007 / 100000⟩,
  ⟨165007 / 100000, 331127 / 200000⟩,
  ⟨331127 / 200000, 1661289 / 1000000⟩,
  ⟨1661289 / 1000000, 833507 / 500000⟩,
  ⟨833507 / 500000, 1672787 / 1000000⟩,
  ⟨1672787 / 1000000, 1678583 / 1000000⟩,
  ⟨1678583 / 1000000, 1684373 / 1000000⟩,
  ⟨1684373 / 1000000, 13521 / 8000⟩,
  ⟨13521 / 8000, 339161 / 200000⟩,
  ⟨339161 / 200000, 13611 / 8000⟩,
  ⟨13611 / 8000, 1706799 / 1000000⟩,
  ⟨1706799 / 1000000, 856019 / 500000⟩,
  ⟨856019 / 500000, 26829 / 15625⟩,
  ⟨26829 / 15625, 86091 / 50000⟩,
  ⟨86091 / 50000, 1726303 / 1000000⟩,
  ⟨1726303 / 1000000, 865241 / 500000⟩,
  ⟨865241 / 500000, 867171 / 500000⟩,
  ⟨867171 / 500000, 1737873 / 1000000⟩,
  ⟨1737873 / 1000000, 870537 / 500000⟩,
  ⟨870537 / 500000, 34879 / 20000⟩,
  ⟨34879 / 20000, 1746513 / 1000000⟩,
  ⟨1746513 / 1000000, 1748779 / 1000000⟩,
  ⟨1748779 / 1000000, 1750767 / 1000000⟩,
  ⟨1750767 / 1000000, 701 / 400⟩,
  ⟨701 / 400, 877001 / 500000⟩,
  ⟨877001 / 500000, 54853 / 31250⟩,
  ⟨54853 / 31250, 878203 / 500000⟩,
  ⟨878203 / 500000, 351471 / 200000⟩,
  ⟨351471 / 200000, 879081 / 500000⟩,
  ⟨879081 / 500000, 1758847 / 1000000⟩,
  ⟨1758847 / 1000000, 1759427 / 1000000⟩,
  ⟨1759427 / 1000000, 439979 / 250000⟩,
  ⟨439979 / 250000, 220041 / 125000⟩,
  ⟨220041 / 125000, 880337 / 500000⟩,
  ⟨880337 / 500000, 352193 / 200000⟩,
  ⟨352193 / 200000, 1761209 / 1000000⟩,
  ⟨1761209 / 1000000, 1761413 / 1000000⟩,
  ⟨1761413 / 1000000, 110099 / 62500⟩,
  ⟨110099 / 62500, 1761727 / 1000000⟩,
  ⟨1761727 / 1000000, 880923 / 500000⟩,
  ⟨880923 / 500000, 880973 / 500000⟩,
  ⟨880973 / 500000, 176203 / 100000⟩,
  ⟨176203 / 100000, 17621 / 10000⟩,
  ⟨17621 / 10000, 881079 / 500000⟩,
  ⟨881079 / 500000, 1762207 / 1000000⟩,
  ⟨1762207 / 1000000, 1762247 / 1000000⟩,
  ⟨1762247 / 1000000, 1762281 / 1000000⟩,
  ⟨1762281 / 1000000, 1762309 / 1000000⟩,
  ⟨1762309 / 1000000, 440583 / 250000⟩,
  ⟨440583 / 250000, 1762351 / 1000000⟩,
  ⟨1762351 / 1000000, 1762367 / 1000000⟩,
  ⟨1762367 / 1000000, 1762381 / 1000000⟩,
  ⟨1762381 / 1000000, 220299 / 125000⟩,
  ⟨220299 / 125000, 2203 / 1250⟩]
end
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectChunk0_certify :
    (taoCaseOneDirectIntervals.take 20).all
      (taoCaseOneGapPositive 24) = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectChunk1_certify :
    ((taoCaseOneDirectIntervals.drop 20).take 20).all (taoCaseOneGapPositive 24) = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectChunk2_certify :
    ((taoCaseOneDirectIntervals.drop 40).take 20).all (taoCaseOneGapPositive 24) = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectChunk3_certify :
    ((taoCaseOneDirectIntervals.drop 60).take 20).all (taoCaseOneGapPositive 24) = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectChunk4_certify :
    ((taoCaseOneDirectIntervals.drop 80).take 20).all (taoCaseOneGapPositive 24) = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectChunk5_certify :
    (taoCaseOneDirectIntervals.drop 100).all (taoCaseOneGapPositive 24) = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneInitialIntervals_cover :
    ratIntervalChainCovers (707 / 500) (3 / 2)
      taoCaseOneInitialIntervals = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectIntervals_cover :
    ratIntervalChainCovers (3 / 2) (2203 / 1250)
      taoCaseOneDirectIntervals = true := by
  decide +kernel
end Erdos1038
end
section
namespace Erdos1038
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem all_of_take_drop {α : Type*}
    (p : α → Bool) (n : Nat) (xs : List α)
    (htake : (xs.take n).all p = true)
    (hdrop : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, htake, hdrop] <;> rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneInitialIntervals_certify :
    taoCaseOneInitialIntervals.all
      (taoCaseOneSecondDerivativePositive 24) = true := by
  decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem taoCaseOneDirectIntervals_certify :
    taoCaseOneDirectIntervals.all (taoCaseOneGapPositive 24) = true := by
  have h100 : (taoCaseOneDirectIntervals.drop 100).all (taoCaseOneGapPositive 24) = true :=
    taoCaseOneDirectChunk5_certify
  have h80 : (taoCaseOneDirectIntervals.drop 80).all (taoCaseOneGapPositive 24) = true :=
    all_of_take_drop (taoCaseOneGapPositive 24) 20 (taoCaseOneDirectIntervals.drop 80)
      taoCaseOneDirectChunk4_certify (by
        simpa [List.drop_drop] using! h100)
  have h60 : (taoCaseOneDirectIntervals.drop 60).all (taoCaseOneGapPositive 24) = true :=
    all_of_take_drop (taoCaseOneGapPositive 24) 20 (taoCaseOneDirectIntervals.drop 60)
      taoCaseOneDirectChunk3_certify (by
        simpa [List.drop_drop] using! h80)
  have h40 : (taoCaseOneDirectIntervals.drop 40).all (taoCaseOneGapPositive 24) = true :=
    all_of_take_drop (taoCaseOneGapPositive 24) 20 (taoCaseOneDirectIntervals.drop 40)
      taoCaseOneDirectChunk2_certify (by
        simpa [List.drop_drop] using! h60)
  have h20 : (taoCaseOneDirectIntervals.drop 20).all (taoCaseOneGapPositive 24) = true :=
    all_of_take_drop (taoCaseOneGapPositive 24) 20 (taoCaseOneDirectIntervals.drop 20)
      taoCaseOneDirectChunk1_certify (by
        simpa [List.drop_drop] using! h40)
  exact all_of_take_drop (taoCaseOneGapPositive 24) 20 taoCaseOneDirectIntervals
    taoCaseOneDirectChunk0_certify (by simpa using! h20)
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
set_option maxRecDepth 100000 in
theorem taoCaseOneGapSecondDerivative_pos_on_initial
    {t : ℝ} (htLower : Real.sqrt 2 ≤ t) (htUpper : t ≤ 3 / 2) :
    0 < taoCaseOneGapSecondDerivative t := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hstart : ((707 / 500 : Rat) : ℝ) ≤ t := by
    have h707 : ((707 / 500 : Rat) : ℝ) < Real.sqrt 2 := by
      norm_num
      nlinarith [sqrt_two_sq]
    exact h707.le.trans htLower
  have hfinish : t ≤ (((3 / 2 : Rat) : Rat) : ℝ) := by
    norm_num at htUpper ⊢
    exact htUpper
  rcases exists_interval_of_chain_covers
      taoCaseOneInitialIntervals_cover hstart hfinish with
    ⟨I, hI, hIt⟩
  apply taoCaseOneSecondDerivative_pos_of_certificate hIt
  exact bool_predicate_of_all taoCaseOneInitialIntervals_certify hI
set_option maxRecDepth 100000 in
theorem taoCaseOneGap_pos_on_direct
    {t : ℝ} (htLower : 3 / 2 ≤ t)
    (htUpper : t ≤ taoCaseOneCeiling) :
    0 < taoCaseOneGap t := by
  have hstart : (((3 / 2 : Rat) : Rat) : ℝ) ≤ t := by
    norm_num at htLower ⊢
    exact htLower
  have hfinish : t ≤ (((2203 / 1250 : Rat) : Rat) : ℝ) := by
    simpa only [taoCaseOneCeiling, Rat.cast_div, Rat.cast_ofNat] using! htUpper
  rcases exists_interval_of_chain_covers
      taoCaseOneDirectIntervals_cover hstart hfinish with
    ⟨I, hI, hIt⟩
  apply taoCaseOneGap_pos_of_certificate hIt
  exact bool_predicate_of_all taoCaseOneDirectIntervals_certify hI
set_option maxRecDepth 100000 in
private theorem continuousOn_taoCaseOneGap_initial :
    ContinuousOn taoCaseOneGap (Icc (Real.sqrt 2) (3 / 2)) := by
  intro t ht
  rcases taoCaseOneInitial_geometry ht.1 ht.2 with
    ⟨hleft, hright, hfarLeft, hfarRight⟩
  exact (hasDerivAt_taoCaseOneGap
    hleft hright hfarLeft hfarRight).continuousAt.continuousWithinAt
set_option maxRecDepth 100000 in
private theorem continuousOn_taoCaseOneGapDerivative_initial :
    ContinuousOn taoCaseOneGapDerivative
      (Icc (Real.sqrt 2) (3 / 2)) := by
  intro t ht
  rcases taoCaseOneInitial_geometry ht.1 ht.2 with
    ⟨hleft, hright, hfarLeft, hfarRight⟩
  exact (hasDerivAt_taoCaseOneGapDerivative
    hleft hright hfarLeft hfarRight).continuousAt.continuousWithinAt
set_option maxRecDepth 100000 in
theorem strictConvexOn_taoCaseOneGap_initial :
    StrictConvexOn ℝ (Icc (Real.sqrt 2) (3 / 2))
      taoCaseOneGap := by
  have hmonoExplicit :
      StrictMonoOn taoCaseOneGapDerivative
        (Icc (Real.sqrt 2) (3 / 2)) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos
      (convex_Icc (Real.sqrt 2) (3 / 2))
      continuousOn_taoCaseOneGapDerivative_initial
    · intro t ht
      have ht' := interior_subset ht
      rcases taoCaseOneInitial_geometry ht'.1 ht'.2 with
        ⟨hleft, hright, hfarLeft, hfarRight⟩
      exact (hasDerivAt_taoCaseOneGapDerivative
        hleft hright hfarLeft hfarRight).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact taoCaseOneGapSecondDerivative_pos_on_initial ht'.1 ht'.2
  have hderivEq :
      EqOn (deriv taoCaseOneGap) taoCaseOneGapDerivative
        (Icc (Real.sqrt 2) (3 / 2)) := by
    intro t ht
    rcases taoCaseOneInitial_geometry ht.1 ht.2 with
      ⟨hleft, hright, hfarLeft, hfarRight⟩
    exact (hasDerivAt_taoCaseOneGap
      hleft hright hfarLeft hfarRight).deriv
  have hmonoDeriv :
      StrictMonoOn (deriv taoCaseOneGap)
        (interior (Icc (Real.sqrt 2) (3 / 2))) := by
    intro x hx y hy hxy
    rw [hderivEq (interior_subset hx), hderivEq (interior_subset hy)]
    exact hmonoExplicit (interior_subset hx) (interior_subset hy) hxy
  exact hmonoDeriv.strictConvexOn_of_deriv
    (convex_Icc (Real.sqrt 2) (3 / 2))
    continuousOn_taoCaseOneGap_initial
set_option maxRecDepth 100000 in
theorem taoCaseOneGap_pos_on_initial
    {t : ℝ} (htLower : Real.sqrt 2 < t) (htUpper : t ≤ 3 / 2) :
    0 < taoCaseOneGap t := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsqrtUpper : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [sqrt_two_sq]
  have hsqrtMem : Real.sqrt 2 ∈ Icc (Real.sqrt 2) (3 / 2) :=
    ⟨le_rfl, hsqrtUpper⟩
  have htMem : t ∈ Icc (Real.sqrt 2) (3 / 2) :=
    ⟨htLower.le, htUpper⟩
  rcases taoCaseOneInitial_geometry le_rfl hsqrtUpper with
    ⟨hleft, hright, hfarLeft, hfarRight⟩
  have hderivZero : HasDerivAt taoCaseOneGap 0 (Real.sqrt 2) := by
    convert! hasDerivAt_taoCaseOneGap
      hleft hright hfarLeft hfarRight using 1
    exact taoCaseOneGapDerivative_at_sqrt_two.symm
  have hslope := strictConvexOn_taoCaseOneGap_initial.lt_slope_of_hasDerivAt
    hsqrtMem htMem htLower hderivZero
  rw [slope_def_field, taoCaseOneGap_at_sqrt_two] at hslope
  have hden : 0 < t - Real.sqrt 2 := sub_pos.mpr htLower
  rcases div_pos_iff.mp hslope with hpos | hneg
  · linarith [hpos.1]
  · linarith [hneg.2]
set_option maxRecDepth 100000 in
theorem taoCaseOneGap_pos {t : ℝ}
    (htLower : Real.sqrt 2 < t)
    (htUpper : t < taoCaseOneCeiling) :
    0 < taoCaseOneGap t := by
  by_cases htMid : t ≤ 3 / 2
  · exact taoCaseOneGap_pos_on_initial htLower htMid
  · exact taoCaseOneGap_pos_on_direct (le_of_not_ge htMid) htUpper.le
set_option maxRecDepth 100000 in
theorem tao_case_one_ratio {t0 : ℝ}
    (ht0Lower : Real.sqrt 2 < t0)
    (ht0Upper : t0 < taoCaseOneCeiling) :
    -Real.log (t0 - 1) /
          Real.log (taoUpperEdge - (t0 - 1)) <
      Real.log (t0 + 1) /
          (-Real.log (taoUpperEdge - (t0 + 1))) := by
  rcases tao_case_one_interval_geometry ht0Lower ht0Upper with
    ⟨_hl, _hlr, hrM, hMl, hMr1, _hl1⟩
  apply (taoCaseOneGap_pos_iff_ratio hMl (sub_pos.mpr hrM) hMr1).mp
  exact taoCaseOneGap_pos ht0Lower ht0Upper
set_option maxRecDepth 100000 in
theorem exists_tao_case_one_twoAtomTrial_checked
    {t0 : ℝ} (ht0Lower : Real.sqrt 2 < t0)
    (ht0Upper : t0 < taoCaseOneCeiling) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ∈ Icc (t0 - 1) (t0 + 1),
        taoTwoAtomTrialPotential taoUpperEdge C t < 0 :=
  exists_tao_case_one_twoAtomTrial ht0Lower ht0Upper
    (tao_case_one_ratio ht0Lower ht0Upper)
end
end Erdos1038
end
section
open Set
open scoped Interval
namespace Erdos1038
noncomputable section
def taoLogPrimitive (x : ℝ) : ℝ :=
  x - x * Real.log |x|
theorem taoLogPrimitive_zero : taoLogPrimitive 0 = 0 := by
  simp [taoLogPrimitive]
theorem continuous_taoLogPrimitive : Continuous taoLogPrimitive := by
  have hmul : Continuous (fun x : ℝ ↦ x * Real.log x) :=
    Real.continuous_mul_log
  change Continuous (fun x : ℝ ↦ x - x * Real.log |x|)
  simpa only [Real.log_abs] using! continuous_id.sub hmul
theorem hasDerivAt_taoLogPrimitive {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt taoLogPrimitive (-Real.log |x|) x := by
  have hmul : HasDerivAt (fun y : ℝ ↦ y * Real.log y)
      (Real.log x + 1) x := Real.hasDerivAt_mul_log hx
  have hderiv := (hasDerivAt_id x).sub hmul
  have hderiv' : HasDerivAt (fun y : ℝ ↦ y - y * Real.log y)
      (-Real.log x) x := by
    convert! hderiv using 1
    ring
  unfold taoLogPrimitive
  simpa only [Real.log_abs] using! hderiv'
theorem intervalIntegral_neg_log_abs (a b : ℝ) :
    (∫ x in a..b, -Real.log |x|) =
      taoLogPrimitive b - taoLogPrimitive a := by
  rw [intervalIntegral.integral_neg]
  rw [show (fun x : ℝ ↦ Real.log |x|) = Real.log by
    funext x
    exact Real.log_abs x]
  rw [integral_log]
  simp only [taoLogPrimitive, Real.log_abs]
  ring
theorem intervalDensityPotential_eq_primitive (a b t : ℝ) :
    (∫ s in a..b, -Real.log |t - s|) =
      taoLogPrimitive (b - t) - taoLogPrimitive (a - t) := by
  calc
    (∫ s in a..b, -Real.log |t - s|) =
        ∫ s in a..b, -Real.log |s - t| := by
      apply intervalIntegral.integral_congr
      intro s _
      change -Real.log |t - s| = -Real.log |s - t|
      rw [abs_sub_comm]
    _ = ∫ x in a - t..b - t, -Real.log |x| := by
      simpa only using!
        (intervalIntegral.integral_comp_sub_right
          (fun x : ℝ ↦ -Real.log |x|) t (a := a) (b := b))
    _ = taoLogPrimitive (b - t) - taoLogPrimitive (a - t) :=
      intervalIntegral_neg_log_abs (a - t) (b - t)
def taoPointIntervalTrialPotential (A a b t : ℝ) : ℝ :=
  -Real.log |t| + A * (∫ s in a..b, -Real.log |t - s|)
theorem taoPointIntervalTrialPotential_eq
    (A a b t : ℝ) :
    taoPointIntervalTrialPotential A a b t =
      -Real.log |t| +
        A * (taoLogPrimitive (b - t) - taoLogPrimitive (a - t)) := by
  rw [taoPointIntervalTrialPotential, intervalDensityPotential_eq_primitive]
def taoTwoIntervalEndpointTrialPotential
    (A a B b C M t : ℝ) : ℝ :=
  -Real.log |t| +
    A * (∫ s in a..M, -Real.log |t - s|) +
    B * (∫ s in b..M, -Real.log |t - s|) -
    C * Real.log |M - t|
theorem taoTwoIntervalEndpointTrialPotential_eq
    (A a B b C M t : ℝ) :
    taoTwoIntervalEndpointTrialPotential A a B b C M t =
      -Real.log |t| +
        A * (taoLogPrimitive (M - t) - taoLogPrimitive (a - t)) +
        B * (taoLogPrimitive (M - t) - taoLogPrimitive (b - t)) -
        C * Real.log |M - t| := by
  rw [taoTwoIntervalEndpointTrialPotential,
    intervalDensityPotential_eq_primitive,
    intervalDensityPotential_eq_primitive]
def taoCaseTwoFloor : ℝ := 7987 / 10000
def taoCaseTwoCenterFloor : ℝ := 17987 / 10000
def taoCaseTwoA : ℝ := 7233 / 10000
def taoCaseTwoLeftEndpoint : ℝ := 1134371 / 500000
def taoCaseThreeInputFloor : ℝ := 953 / 1250
def taoCaseThreeInputCeiling : ℝ := 27987 / 10000
def taoCaseThreeCenterFloor : ℝ := 2203 / 1250
def taoCaseThreeCenterCeiling : ℝ := 17987 / 10000
def taoCaseThreeA : ℝ := 192829 / 1000000
def taoCaseThreeB : ℝ := 28 / 125
def taoCaseThreeC : ℝ := 31 / 200
def taoCaseThreeLeftA : ℝ := 163 / 100
def taoCaseThreeLeftB : ℝ := 1919 / 1000
def taoCaseTwoPotential (t : ℝ) : ℝ :=
  -Real.log t +
    taoCaseTwoA *
      (taoLogPrimitive (taoUpperEdge - t) -
        taoLogPrimitive (taoCaseTwoLeftEndpoint - t))
def taoCaseThreePotential (t : ℝ) : ℝ :=
  -Real.log t +
    taoCaseThreeA *
      (taoLogPrimitive (taoUpperEdge - t) -
        taoLogPrimitive (taoCaseThreeLeftA - t)) +
    taoCaseThreeB *
      (taoLogPrimitive (taoUpperEdge - t) -
        taoLogPrimitive (taoCaseThreeLeftB - t)) -
    taoCaseThreeC * Real.log |taoUpperEdge - t|
theorem tao_case_two_trial_eq_potential {t : ℝ} (ht : 0 < t) :
    taoPointIntervalTrialPotential taoCaseTwoA
        taoCaseTwoLeftEndpoint taoUpperEdge t =
      taoCaseTwoPotential t := by
  rw [taoPointIntervalTrialPotential_eq]
  simp only [abs_of_pos ht]
  rfl
theorem tao_case_three_trial_eq_potential {t : ℝ} (ht : 0 < t) :
    taoTwoIntervalEndpointTrialPotential
        taoCaseThreeA taoCaseThreeLeftA
        taoCaseThreeB taoCaseThreeLeftB
        taoCaseThreeC taoUpperEdge t =
      taoCaseThreePotential t := by
  rw [taoTwoIntervalEndpointTrialPotential_eq]
  simp only [abs_of_pos ht]
  rfl
theorem tao_case_two_center_interval_mem_floor
    {t0 t : ℝ} (ht0 : taoCaseTwoCenterFloor ≤ t0)
    (ht : t ∈ Icc (t0 - 1) (t0 + 1)) :
    taoCaseTwoFloor ≤ t := by
  unfold taoCaseTwoCenterFloor taoCaseTwoFloor at *
  linarith [ht.1]
theorem tao_case_three_center_interval_mem_input
    {t0 t : ℝ}
    (ht0Lower : taoCaseThreeCenterFloor ≤ t0)
    (ht0Upper : t0 ≤ taoCaseThreeCenterCeiling)
    (ht : t ∈ Icc (t0 - 1) (t0 + 1)) :
    t ∈ Icc taoCaseThreeInputFloor taoCaseThreeInputCeiling := by
  unfold taoCaseThreeCenterFloor taoCaseThreeCenterCeiling
    taoCaseThreeInputFloor taoCaseThreeInputCeiling at *
  constructor <;> linarith [ht.1, ht.2]
theorem tao_case_two_reduction
    (hscalar : ∀ t, taoCaseTwoFloor ≤ t → taoCaseTwoPotential t < 0)
    {t0 : ℝ} (ht0 : taoCaseTwoCenterFloor ≤ t0) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      taoPointIntervalTrialPotential taoCaseTwoA
        taoCaseTwoLeftEndpoint taoUpperEdge t < 0 := by
  intro t ht
  have hfloor := tao_case_two_center_interval_mem_floor ht0 ht
  have htPos : 0 < t := by
    unfold taoCaseTwoFloor at hfloor
    norm_num at hfloor ⊢
    linarith
  rw [tao_case_two_trial_eq_potential htPos]
  exact hscalar t hfloor
theorem tao_case_three_reduction
    (hscalar : ∀ t ∈ Icc taoCaseThreeInputFloor
      taoCaseThreeInputCeiling, taoCaseThreePotential t < 0)
    {t0 : ℝ}
    (ht0Lower : taoCaseThreeCenterFloor ≤ t0)
    (ht0Upper : t0 ≤ taoCaseThreeCenterCeiling) :
    ∀ t ∈ Icc (t0 - 1) (t0 + 1),
      taoTwoIntervalEndpointTrialPotential
        taoCaseThreeA taoCaseThreeLeftA
        taoCaseThreeB taoCaseThreeLeftB
        taoCaseThreeC taoUpperEdge t < 0 := by
  intro t ht
  have hinput := tao_case_three_center_interval_mem_input
    ht0Lower ht0Upper ht
  have htPos : 0 < t := by
    unfold taoCaseThreeInputFloor at hinput
    norm_num at hinput ⊢
    linarith
  rw [tao_case_three_trial_eq_potential htPos]
  exact hscalar t hinput
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def taoCaseTwoPotentialDerivative (t : ℝ) : ℝ :=
  -1 / t + taoCaseTwoA *
    (Real.log |taoUpperEdge - t| -
      Real.log |taoCaseTwoLeftEndpoint - t|)
def taoCaseThreePotentialDerivative (t : ℝ) : ℝ :=
  -1 / t + taoCaseThreeA *
      (Real.log |taoUpperEdge - t| -
        Real.log |taoCaseThreeLeftA - t|) +
    taoCaseThreeB *
      (Real.log |taoUpperEdge - t| -
        Real.log |taoCaseThreeLeftB - t|) +
    taoCaseThreeC / (taoUpperEdge - t)
def taoCaseTwoPotentialSecondDerivative (t : ℝ) : ℝ :=
  1 / t ^ 2 + taoCaseTwoA *
    (-1 / (taoUpperEdge - t) +
      1 / (taoCaseTwoLeftEndpoint - t))
theorem hasDerivAt_taoLogPrimitive_const_sub
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ taoLogPrimitive (c - x))
      (Real.log |c - t|) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (hasDerivAt_taoLogPrimitive hct).comp t hinner
  convert! hcomp using 1
  ring
theorem hasDerivAt_log_abs_const_sub
    {c t : ℝ} (hct : c - t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ Real.log |c - x|)
      (-1 / (c - t)) t := by
  have hinner : HasDerivAt (fun x : ℝ ↦ c - x) (-1) t := by
    convert! (hasDerivAt_const t c).sub (hasDerivAt_id t) using 1
    ring
  have hcomp := (Real.hasDerivAt_log hct).comp t hinner
  rw [show (fun x : ℝ ↦ Real.log |c - x|) =
      fun x : ℝ ↦ Real.log (c - x) by
    funext x
    exact Real.log_abs (c - x)]
  convert! hcomp using 1
  ring
theorem hasDerivAt_taoCaseTwoPotential {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseTwoLeftEndpoint - t ≠ 0) :
    HasDerivAt taoCaseTwoPotential
      (taoCaseTwoPotentialDerivative t) t := by
  have hzero : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-1 / t) t := by
    convert! (Real.hasDerivAt_log ht).neg using 1
    ring
  have hinterval :=
    (hasDerivAt_taoLogPrimitive_const_sub hM).sub
      (hasDerivAt_taoLogPrimitive_const_sub ha)
  have hscaled := hinterval.const_mul taoCaseTwoA
  convert! hzero.add hscaled using 1
theorem hasDerivAt_taoCaseTwoPotentialDerivative {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseTwoLeftEndpoint - t ≠ 0) :
    HasDerivAt taoCaseTwoPotentialDerivative
      (taoCaseTwoPotentialSecondDerivative t) t := by
  have hrecip : HasDerivAt (fun x : ℝ ↦ -1 / x) (1 / t ^ 2) t := by
    convert! (hasDerivAt_const t (-1 : ℝ)).div (hasDerivAt_id t) ht using 1
    simp only [id_eq]
    field_simp [ht]
    ring
  have hlogs := (hasDerivAt_log_abs_const_sub hM).sub
    (hasDerivAt_log_abs_const_sub ha)
  have hscaled := hlogs.const_mul taoCaseTwoA
  convert! hrecip.add hscaled using 1
  unfold taoCaseTwoPotentialSecondDerivative
  ring
theorem hasDerivAt_deriv_taoCaseTwoPotential {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseTwoLeftEndpoint - t ≠ 0) :
    HasDerivAt (deriv taoCaseTwoPotential)
      (taoCaseTwoPotentialSecondDerivative t) t := by
  have htM : t ≠ taoUpperEdge := (sub_ne_zero.mp hM).symm
  have hta : t ≠ taoCaseTwoLeftEndpoint := (sub_ne_zero.mp ha).symm
  have heq : Filter.EventuallyEq (nhds t)
      (deriv taoCaseTwoPotential) taoCaseTwoPotentialDerivative := by
    filter_upwards [eventually_ne_nhds ht, eventually_ne_nhds htM,
      eventually_ne_nhds hta] with y hy0 hyM hya
    exact (hasDerivAt_taoCaseTwoPotential hy0
      (sub_ne_zero.mpr hyM.symm) (sub_ne_zero.mpr hya.symm)).deriv
  exact (hasDerivAt_taoCaseTwoPotentialDerivative ht hM ha).congr_of_eventuallyEq
    heq
theorem deriv2_taoCaseTwoPotential {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseTwoLeftEndpoint - t ≠ 0) :
    deriv^[2] taoCaseTwoPotential t =
      taoCaseTwoPotentialSecondDerivative t := by
  rw [show deriv^[2] taoCaseTwoPotential t =
      deriv (deriv taoCaseTwoPotential) t by rfl]
  exact (hasDerivAt_deriv_taoCaseTwoPotential ht hM ha).deriv
theorem hasDerivAt_taoCaseThreePotential {t : ℝ}
    (ht : t ≠ 0)
    (hM : taoUpperEdge - t ≠ 0)
    (ha : taoCaseThreeLeftA - t ≠ 0)
    (hb : taoCaseThreeLeftB - t ≠ 0) :
    HasDerivAt taoCaseThreePotential
      (taoCaseThreePotentialDerivative t) t := by
  have hzero : HasDerivAt (fun x : ℝ ↦ -Real.log x) (-1 / t) t := by
    convert! (Real.hasDerivAt_log ht).neg using 1
    ring
  have hA := ((hasDerivAt_taoLogPrimitive_const_sub hM).sub
    (hasDerivAt_taoLogPrimitive_const_sub ha)).const_mul taoCaseThreeA
  have hB := ((hasDerivAt_taoLogPrimitive_const_sub hM).sub
    (hasDerivAt_taoLogPrimitive_const_sub hb)).const_mul taoCaseThreeB
  have hC := (hasDerivAt_log_abs_const_sub hM).const_mul (-taoCaseThreeC)
  convert! ((hzero.add hA).add hB).add hC using 1
  · funext x
    unfold taoCaseThreePotential
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · unfold taoCaseThreePotentialDerivative
    ring
theorem continuousOn_taoCaseTwoPotential_Ioi :
    ContinuousOn taoCaseTwoPotential (Ioi (0 : ℝ)) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have ht0 : t ≠ 0 := ht.ne'
  have hzero : ContinuousAt (fun x : ℝ ↦ -Real.log x) t :=
    (Real.continuousAt_log ht0).neg
  have hM : ContinuousAt
      (fun x : ℝ ↦ taoLogPrimitive (taoUpperEdge - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have ha : ContinuousAt
      (fun x : ℝ ↦ taoLogPrimitive (taoCaseTwoLeftEndpoint - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  exact hzero.add ((hM.sub ha).const_mul taoCaseTwoA)
theorem tao_case_three_inputCeiling_lt_upperEdge :
    taoCaseThreeInputCeiling < taoUpperEdge := by
  unfold taoCaseThreeInputCeiling taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem continuousOn_taoCaseThreePotential_input :
    ContinuousOn taoCaseThreePotential
      (Icc taoCaseThreeInputFloor taoCaseThreeInputCeiling) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have htPos : 0 < t := by
    unfold taoCaseThreeInputFloor at ht
    norm_num at ht ⊢
    linarith
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans_lt tao_case_three_inputCeiling_lt_upperEdge)
  have hzero : ContinuousAt (fun x : ℝ ↦ -Real.log x) t :=
    (Real.continuousAt_log htPos.ne').neg
  have hprimM : ContinuousAt
      (fun x : ℝ ↦ taoLogPrimitive (taoUpperEdge - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hprimA : ContinuousAt
      (fun x : ℝ ↦ taoLogPrimitive (taoCaseThreeLeftA - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hprimB : ContinuousAt
      (fun x : ℝ ↦ taoLogPrimitive (taoCaseThreeLeftB - x)) t :=
    continuous_taoLogPrimitive.continuousAt.comp
      (continuousAt_const.sub continuousAt_id)
  have hlogM : ContinuousAt
      (fun x : ℝ ↦ Real.log |taoUpperEdge - x|) t := by
    simpa only [Real.log_abs] using!
      (Real.continuousAt_log hMPos.ne').comp
        (continuousAt_const.sub continuousAt_id)
  exact (((hzero.add ((hprimM.sub hprimA).const_mul taoCaseThreeA)).add
    ((hprimM.sub hprimB).const_mul taoCaseThreeB)).sub
      (hlogM.const_mul taoCaseThreeC))
theorem tao_case_two_leftEndpoint_le_upperEdge :
    taoCaseTwoLeftEndpoint ≤ taoUpperEdge := by
  unfold taoCaseTwoLeftEndpoint taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem taoCaseTwoA_nonneg : 0 ≤ taoCaseTwoA := by
  norm_num [taoCaseTwoA]
theorem taoCaseTwoA_pos : 0 < taoCaseTwoA := by
  norm_num [taoCaseTwoA]
theorem tao_case_two_floor_pos : 0 < taoCaseTwoFloor := by
  norm_num [taoCaseTwoFloor]
theorem tao_case_two_floor_lt_leftEndpoint :
    taoCaseTwoFloor < taoCaseTwoLeftEndpoint := by
  norm_num [taoCaseTwoFloor, taoCaseTwoLeftEndpoint]
theorem tao_case_two_leftEndpoint_lt_upperEdge :
    taoCaseTwoLeftEndpoint < taoUpperEdge := by
  unfold taoCaseTwoLeftEndpoint taoUpperEdge
  nlinarith [seven_fifths_lt_sqrt_two]
theorem tao_case_two_upperEdge_sub_leftEndpoint_lt_one :
    taoUpperEdge - taoCaseTwoLeftEndpoint < 1 := by
  unfold taoUpperEdge taoCaseTwoLeftEndpoint
  nlinarith [sqrt_two_lt_three_halves]
theorem taoCaseTwoPotentialSecondDerivative_pos_of_left
    {t : ℝ} (ht : t ∈ Ioo taoCaseTwoFloor taoCaseTwoLeftEndpoint) :
    0 < taoCaseTwoPotentialSecondDerivative t := by
  have htPos : 0 < t := tao_case_two_floor_pos.trans ht.1
  have haPos : 0 < taoCaseTwoLeftEndpoint - t := sub_pos.mpr ht.2
  have hMPos : 0 < taoUpperEdge - t :=
    sub_pos.mpr (ht.2.trans tao_case_two_leftEndpoint_lt_upperEdge)
  have hInv :
      0 < -1 / (taoUpperEdge - t) +
        1 / (taoCaseTwoLeftEndpoint - t) := by
    have hden : taoCaseTwoLeftEndpoint - t < taoUpperEdge - t := by
      linarith [tao_case_two_leftEndpoint_lt_upperEdge]
    have hlt : 1 / (taoUpperEdge - t) <
        1 / (taoCaseTwoLeftEndpoint - t) :=
      one_div_lt_one_div_of_lt haPos hden
    rw [neg_div]
    linarith
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hsecond : 0 < taoCaseTwoA *
      (-1 / (taoUpperEdge - t) +
        1 / (taoCaseTwoLeftEndpoint - t)) :=
    mul_pos taoCaseTwoA_pos hInv
  unfold taoCaseTwoPotentialSecondDerivative
  linarith
theorem taoCaseTwoPotentialSecondDerivative_neg_of_middle
    {t : ℝ} (ht : t ∈ Ioo taoCaseTwoLeftEndpoint taoUpperEdge) :
    taoCaseTwoPotentialSecondDerivative t < 0 := by
  have haTwo : 2 < taoCaseTwoLeftEndpoint := by
    norm_num [taoCaseTwoLeftEndpoint]
  have htTwo : 2 < t := haTwo.trans ht.1
  have htSq : 4 < t ^ 2 := by nlinarith
  have hfirst : 1 / t ^ 2 < (1 / 4 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) htSq
  have huPos : 0 < t - taoCaseTwoLeftEndpoint := sub_pos.mpr ht.1
  have hvPos : 0 < taoUpperEdge - t := sub_pos.mpr ht.2
  have huOne : t - taoCaseTwoLeftEndpoint < 1 := by
    linarith [tao_case_two_upperEdge_sub_leftEndpoint_lt_one]
  have hvOne : taoUpperEdge - t < 1 := by
    linarith [tao_case_two_upperEdge_sub_leftEndpoint_lt_one]
  have hInvU : 1 < 1 / (t - taoCaseTwoLeftEndpoint) :=
    one_lt_one_div huPos huOne
  have hInvV : 1 < 1 / (taoUpperEdge - t) :=
    one_lt_one_div hvPos hvOne
  have hbracket :
      -1 / (taoUpperEdge - t) +
          1 / (taoCaseTwoLeftEndpoint - t) < -2 := by
    rw [show taoCaseTwoLeftEndpoint - t =
      -(t - taoCaseTwoLeftEndpoint) by ring,
      one_div_neg_eq_neg_one_div]
    rw [neg_div]
    linarith
  have hscaled := mul_lt_mul_of_pos_left hbracket taoCaseTwoA_pos
  have hASevenTenths : (7 / 10 : ℝ) < taoCaseTwoA := by
    norm_num [taoCaseTwoA]
  have hscaledBound : taoCaseTwoA *
      (-1 / (taoUpperEdge - t) +
        1 / (taoCaseTwoLeftEndpoint - t)) < -(7 / 5 : ℝ) := by
    calc
      taoCaseTwoA *
          (-1 / (taoUpperEdge - t) +
            1 / (taoCaseTwoLeftEndpoint - t)) <
          taoCaseTwoA * (-2) := hscaled
      _ < -(7 / 5 : ℝ) := by nlinarith
  unfold taoCaseTwoPotentialSecondDerivative
  linarith
theorem taoCaseTwoPotentialSecondDerivative_pos_of_right
    {t : ℝ} (ht : taoUpperEdge < t) :
    0 < taoCaseTwoPotentialSecondDerivative t := by
  have huPos : 0 < t - taoUpperEdge := sub_pos.mpr ht
  have hvPos : 0 < t - taoCaseTwoLeftEndpoint :=
    sub_pos.mpr (tao_case_two_leftEndpoint_lt_upperEdge.trans ht)
  have huv : t - taoUpperEdge < t - taoCaseTwoLeftEndpoint := by
    linarith [tao_case_two_leftEndpoint_lt_upperEdge]
  have hInv := one_div_lt_one_div_of_lt huPos huv
  have hbracket :
      0 < -1 / (taoUpperEdge - t) +
        1 / (taoCaseTwoLeftEndpoint - t) := by
    rw [show taoUpperEdge - t = -(t - taoUpperEdge) by ring,
      show taoCaseTwoLeftEndpoint - t =
        -(t - taoCaseTwoLeftEndpoint) by ring,
      neg_div_neg_eq, one_div_neg_eq_neg_one_div]
    linarith
  have htPos : 0 < t := by
    have hMPos : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    exact hMPos.trans ht
  have hfirst : 0 < 1 / t ^ 2 :=
    div_pos zero_lt_one (sq_pos_of_pos htPos)
  have hsecond := mul_pos taoCaseTwoA_pos hbracket
  unfold taoCaseTwoPotentialSecondDerivative
  linarith
theorem taoCaseTwoPotential_convexOn_left :
    ConvexOn ℝ (Icc taoCaseTwoFloor taoCaseTwoLeftEndpoint)
      taoCaseTwoPotential := by
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact continuousOn_taoCaseTwoPotential_Ioi.mono fun _ ht ↦
      tao_case_two_floor_pos.trans_le ht.1
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseTwoPotential
      (tao_case_two_floor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_two_leftEndpoint_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseTwoPotential
      (tao_case_two_floor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_two_leftEndpoint_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne').differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseTwoPotential
      (tao_case_two_floor_pos.trans ht.1).ne'
      (sub_pos.mpr (ht.2.trans tao_case_two_leftEndpoint_lt_upperEdge)).ne'
      (sub_pos.mpr ht.2).ne']
    exact (taoCaseTwoPotentialSecondDerivative_pos_of_left ht).le
theorem taoCaseTwoPotential_concaveOn_middle :
    ConcaveOn ℝ (Icc taoCaseTwoLeftEndpoint taoUpperEdge)
      taoCaseTwoPotential := by
  have haPos : 0 < taoCaseTwoLeftEndpoint := by
    norm_num [taoCaseTwoLeftEndpoint]
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _)
  · exact continuousOn_taoCaseTwoPotential_Ioi.mono fun _ ht ↦
      (by
        exact haPos.trans_le ht.1)
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseTwoPotential
      (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_neg.mpr ht.1).ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseTwoPotential
      (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne'
      (sub_neg.mpr ht.1).ne).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseTwoPotential (haPos.trans ht.1).ne'
      (sub_pos.mpr ht.2).ne' (sub_neg.mpr ht.1).ne]
    exact (taoCaseTwoPotentialSecondDerivative_neg_of_middle ht).le
theorem taoCaseTwoPotential_convexOn_right :
    ConvexOn ℝ (Icc taoUpperEdge (taoUpperEdge + 1))
      taoCaseTwoPotential := by
  have hMPos : 0 < taoUpperEdge := by
    unfold taoUpperEdge
    positivity
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact continuousOn_taoCaseTwoPotential_Ioi.mono fun _ ht ↦ by
      exact hMPos.trans_le ht.1
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_taoCaseTwoPotential
      (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (tao_case_two_leftEndpoint_lt_upperEdge.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (hasDerivAt_deriv_taoCaseTwoPotential
      (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (tao_case_two_leftEndpoint_lt_upperEdge.trans ht.1)).ne
      ).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [deriv2_taoCaseTwoPotential (hMPos.trans ht.1).ne'
      (sub_neg.mpr ht.1).ne
      (sub_neg.mpr (tao_case_two_leftEndpoint_lt_upperEdge.trans ht.1)).ne]
    exact (taoCaseTwoPotentialSecondDerivative_pos_of_right ht.1).le
theorem taoCaseTwoPotential_neg_of_upperEdge_add_one_le
    {t : ℝ} (ht : taoUpperEdge + 1 ≤ t) :
    taoCaseTwoPotential t < 0 := by
  have htOne : 1 < t := by
    have hMPos : 0 < taoUpperEdge := by
      unfold taoUpperEdge
      positivity
    linarith
  have hlogt : -Real.log t < 0 := neg_lt_zero.mpr (Real.log_pos htOne)
  have hkernelNonneg :
      0 ≤ ∫ s in taoCaseTwoLeftEndpoint..taoUpperEdge,
        Real.log |t - s| := by
    apply intervalIntegral.integral_nonneg tao_case_two_leftEndpoint_le_upperEdge
    intro s hs
    have hdist : 1 ≤ t - s := by
      linarith [hs.2]
    rw [abs_of_nonneg (le_trans (by norm_num) hdist)]
    exact Real.log_nonneg hdist
  have hkernel :
      (∫ s in taoCaseTwoLeftEndpoint..taoUpperEdge,
          -Real.log |t - s|) ≤ 0 := by
    rw [intervalIntegral.integral_neg]
    linarith
  have hscaled :
      taoCaseTwoA *
          (∫ s in taoCaseTwoLeftEndpoint..taoUpperEdge,
            -Real.log |t - s|) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos taoCaseTwoA_nonneg hkernel
  rw [← tao_case_two_trial_eq_potential (lt_trans zero_lt_one htOne)]
  unfold taoPointIntervalTrialPotential
  rw [abs_of_pos (lt_trans zero_lt_one htOne)]
  linarith
theorem tao_case_two_of_compact_certificate
    (hcompact : ∀ t ∈ Icc taoCaseTwoFloor (taoUpperEdge + 1),
      taoCaseTwoPotential t < 0) :
    ∀ t, taoCaseTwoFloor ≤ t → taoCaseTwoPotential t < 0 := by
  intro t ht
  by_cases hupper : t ≤ taoUpperEdge + 1
  · exact hcompact t ⟨ht, hupper⟩
  · exact taoCaseTwoPotential_neg_of_upperEdge_add_one_le
      (le_of_not_ge hupper)
end
end Erdos1038
end
