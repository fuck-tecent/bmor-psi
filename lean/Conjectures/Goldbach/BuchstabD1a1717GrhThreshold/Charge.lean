import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Core
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileCharge

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Charge.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- Integral -/
section

/-! Evaluation of the logarithmic slice for one free exponent. -/

open MeasureTheory
namespace Wedge717

theorem integral :
    (∫ t in {t : Fin 1 → ℝ | α ≤ t 0 ∧ t 0 < 1/2}, EXBrick.density t) = Real.log (1/β) := by
  have ha : 0 < α := by norm_num [α,β]
  have hb : α ≤ 1/2 := by norm_num [α,β]
  have hx {x : ℝ} (h : x ∈ Set.uIcc α (1/2)) : 0 < x ∧ 0 < 1-x := by
    rw [Set.uIcc_of_le hb] at h
    exact ⟨ha.trans_le h.1,sub_pos.mpr (h.2.trans_lt (by norm_num))⟩
  have hi : IntervalIntegrable (fun x : ℝ => 1/x) volume α (1/2) :=
    (continuousOn_const.div continuousOn_id fun _ h => (hx h).1.ne').intervalIntegrable
  have hj : IntervalIntegrable (fun x : ℝ => 1/(1-x)) volume α (1/2) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun _ h => (hx h).2.ne').intervalIntegrable
  calc
    _ = ∫ x in Set.Ico α (1/2), 1/x * (1/(1-x)) := by
      simp only [EXBrick.density,EXBrick.lastExp,Fin.prod_univ_one,Fin.sum_univ_one]
      exact (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) (fun x : ℝ => 1/x * (1/(1-x))) (Set.Ico α (1/2))
    _ = ∫ x in α..(1/2:ℝ), 1/x + 1/(1-x) := by
      rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hb]
      apply intervalIntegral.integral_congr
      intro x h
      obtain ⟨h₁,h₂⟩ := hx h
      dsimp only
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hi hj,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => 1/x) 1,
        integral_one_div_of_pos ha (by norm_num),
        integral_one_div_of_pos (by norm_num) (by linarith),
        ← Real.log_mul (by positivity) (by norm_num [α,β])]
      norm_num [α,β]

end Wedge717

end

/- Total -/
section

/-! Adapted from our #3103 modules CellIntegral, VolumeCell and Volume.
The extra cut keeps a shrinking neighbourhood of the balanced interval.
Only its right endpoint needs to be removed from the a.e. convergence argument. -/

open Finset MeasureTheory Filter EXBrick EXBrick.Grid
open scoped Classical Topology
noncomputable section
namespace Wedge717

private def approxCut (n : ℕ) (t : Fin 1 → ℝ) :=
  ∑ i ∈ Wedge717.active n, (rect n i).indicator (fun _ => value n i) t

private theorem rect_measure {n : ℕ} (hn : 0 < n) (i : Fin 1 → ℕ) :
    MeasurableSet (rect n i) ∧ volume (rect n i) ≠ ⊤ ∧
      volume.real (rect n i) = ∏ j, (right n i j - left n i j) := by
  have h : left n i ≤ right n i := by
    intro j
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ (n:ℝ))
  unfold rect
  refine ⟨MeasurableSet.univ_pi (fun _ => measurableSet_Ico), ?_, ?_⟩
  · rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  · exact Real.volume_pi_Ico_toReal h

private theorem integrable_cell {n : ℕ} (hn : 0 < n) (i : Fin 1 → ℕ) :
    Integrable ((rect n i).indicator (fun _ => value n i)) :=
  (integrable_indicator_iff (rect_measure hn i).1).mpr
    (integrableOn_const (rect_measure hn i).2.1)

private theorem approxCut_integral {n : ℕ} (hn : 0 < n) :
    (∫ t, approxCut n t) = Wedge717.total n := by
  unfold approxCut Wedge717.total
  rw [integral_finsetSum _ (fun i _ => integrable_cell hn i)]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hs,_,hvol⟩ := rect_measure hn i
  rw [integral_indicator hs, setIntegral_const, hvol, smul_eq_mul, value, fee,
    ← mul_assoc, ← prod_mul_distrib]
  simp only [mul_one_div]

private theorem index_of_mem {n : ℕ} {i : Fin 1 → ℕ} {t : Fin 1 → ℝ}
    (hn : 0 < n) (ht : t ∈ rect n i) : boxIndex n t = i := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  funext j
  have hj : left n i j ≤ t j ∧ t j < right n i j := Set.mem_univ_pi.mp ht j
  have hlo : (i j:ℝ) ≤ t j * (n:ℝ) := (div_le_iff₀ hp).mp hj.1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).mpr
    ⟨hlo, (lt_div_iff₀ hp).mp hj.2⟩

private def withinCut (n : ℕ) (i : Fin 1 → ℕ) :=
  α-2*step n ≤ right n i 0 ∧ left n i 0 ≤ 1/2+2*step n

private theorem approxCut_eq {n : ℕ} (hn : 0 < n) (t : Fin 1 → ℝ) :
    approxCut n t = if withinCut n (boxIndex n t) then approx g n t else 0 := by
  unfold approxCut Wedge717.active approx
  split_ifs with h
  · refine sum_subset (filter_subset _ _) ?_
    intro i hi hi'
    refine Set.indicator_of_notMem (fun ht => hi' (mem_filter.mpr ⟨hi, ?_⟩)) _
    rwa [index_of_mem hn ht] at h
  · refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    intro ht
    rw [index_of_mem hn ht] at h
    exact h (mem_filter.mp hi).2

private theorem approxCut_bound {n : ℕ} (hn : 0 < n) (t : Fin 1 → ℝ) :
    ‖approxCut n t‖ ≤ envelope 1 t := by
  rw [approxCut_eq hn]
  split_ifs
  · exact approx_bound g hn t
  · rw [norm_zero]
    exact (norm_nonneg _).trans (approx_bound g hn t)

private theorem balanced_region {t : Fin 1 → ℝ}
    (h : α ≤ t 0 ∧ t 0 < 1/2) : t ∈ region g := by
  have ha : 0.415 ≤ α := by norm_num [α, β]
  constructor
  · intro i
    rw [Subsingleton.elim i 0]
    norm_num [g, band, edge, endpoints]
    constructor <;> linarith [h.1, h.2]
  · norm_num [g, band, edge, endpoints, lastExp, Fin.sum_univ_one]
    constructor <;> linarith [h.1, h.2]

private theorem outside {t : Fin 1 → ℝ} (ht : t 0 < α ∨ 1/2 < t 0) :
    ∀ᶠ n in atTop, approxCut n t = 0 := by
  have hs : Tendsto step atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hh : ∀ᶠ n in atTop, t 0 < α - 3*step n ∨ 1/2 + 3*step n < t 0 := by
    rcases ht with h|h
    · have hp : 0 < (α - t 0)/3 := by linarith
      filter_upwards [hs.eventually (eventually_lt_nhds hp)] with n hn
      exact Or.inl (by linarith)
    · have hp : 0 < (t 0 - 1/2)/3 := by linarith
      filter_upwards [hs.eventually (eventually_lt_nhds hp)] with n hn
      exact Or.inr (by linarith)
  filter_upwards [hh] with n hn
  refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
  intro hti
  obtain ⟨hl, hr⟩ := (mem_filter.mp hi).2
  have hw : right n i 0 = left n i 0 + step n := add_div _ _ _
  have hj : left n i 0 ≤ t 0 ∧ t 0 < right n i 0 := Set.mem_univ_pi.mp hti 0
  rcases hn with hn|hn <;> linarith [hj.1, hj.2]

private def slabCut : Set (Fin 1 → ℝ) := {t | α ≤ t 0 ∧ t 0 < 1/2}

private theorem approxCut_ae :
    ∀ᵐ t : Fin 1 → ℝ, Tendsto (fun n => approxCut n t) atTop
      (𝓝 (slabCut.indicator density t)) := by
  have hg : ∀ i, g i ≤ 4 := fun _ => le_rfl
  filter_upwards [approx_tendsto_ae (d:=1) (by decide) hg,
    ae_ne_coord 0 (1/2)] with t ht hne
  by_cases h : t ∈ slabCut
  · have hr := balanced_region h
    rw [Set.indicator_of_mem hr] at ht
    rw [Set.indicator_of_mem h]
    refine ht.congr' ?_
    have hc : InCube t := fun j =>
      ⟨(by norm_num : (0:ℝ) ≤ 0.09).trans (region_coord_bounds hg hr j).1,
        (region_coord_bounds hg hr j).2⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hw : left n (boxIndex n t) 0 ≤ t 0 ∧ t 0 < right n (boxIndex n t) 0 :=
      Set.mem_univ_pi.mp (mem_boxIndex_rect hn hc) 0
    have hs : 0 ≤ step n := by unfold step; positivity
    have hm : withinCut n (boxIndex n t) := by
      constructor <;> linarith [h.1, h.2, hw.1, hw.2]
    rw [approxCut_eq hn, ite_eq_left hm]
  · rw [Set.indicator_of_notMem h]
    have ho : t 0 < α ∨ 1/2 < t 0 := by
      by_cases hx : α ≤ t 0
      · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hp => h ⟨hx,hp⟩) hne.symm)
      · exact Or.inl (not_le.mp hx)
    exact tendsto_const_nhds.congr' ((outside ho).mono fun _ hx => hx.symm)

theorem total_tendsto : Tendsto Wedge717.total atTop (𝓝 (Real.log (1/β))) := by
  have hi {n : ℕ} (hn : 0 < n) : Integrable (approxCut n) :=
    integrable_finsetSum (Wedge717.active n) fun i _ => integrable_cell hn i
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := approxCut) (f := slabCut.indicator density) (μ := volume) (l := atTop)
    (envelope 1)
    ((eventually_gt_atTop 0).mono fun _ hn => (hi hn).aestronglyMeasurable)
    ((eventually_gt_atTop 0).mono fun _ hn => Eventually.of_forall (approxCut_bound hn))
    (integrable_envelope 1) approxCut_ae
  have hm : MeasurableSet slabCut :=
    (measurableSet_Ico (a:=α) (b:=(1:ℝ)/2)).preimage (measurable_pi_apply 0)
  rw [integral_indicator hm, slabCut, Wedge717.integral] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hn => approxCut_integral hn)

end Wedge717
end

end

/- Charge -/
section

/-! The semiprime window has a restriction on its first coordinate. Only
cells meeting that strip are charged, including the cells at either edge.
Adapted from our PortWangRefinedOccupationAsymptoticUpperPremise/SliceCover,
Piece and TileCharge (Goldbach-Proofs contributors, Apache-2.0). -/

open Finset Filter EXBrick
open scoped Classical Topology
open private EXBrick.Grid.locate EXBrick.Grid.coords EXBrick.Grid.window_cell from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSliceCover
open private EXBrick.Grid.inflated EXBrick.Grid.piece_bound from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxPiece
open private EXBrick.Tile.normalize from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxTileCharge

noncomputable section
namespace Wedge717

private theorem count_strip {n L : ℕ} {a b : ℝ} (hn : 300 ≤ n)
    (hL : (1:ℝ) < L) (hbig : 2 ≤ (L:ℝ)^Grid.step n) (hb : b ≤ 2) :
    (strip L a b n).card ≤ ∑ i ∈ active n, Grid.piece L n i a b := by
  let store : Finset (Σ _i : Fin 1 → ℕ, Σ _q : Fin 1 → ℕ, ℕ) :=
    (active n).sigma fun i => (Grid.inside L n i).sigma (Grid.fibre L n i a b)
  let code : (Fin 2 → ℕ) → (Σ _i : Fin 1 → ℕ, Σ _q : Fin 1 → ℕ, ℕ) :=
    fun q => ⟨EXBrick.Grid.locate n (EXBrick.Grid.coords L q), fun j => q j.castSucc, q (Fin.last 1)⟩
  have he : store.card = ∑ i ∈ active n, Grid.piece L n i a b := by
    simp only [store, card_sigma, Grid.piece]
  rw [← he]
  apply card_le_card_of_injOn code
  · intro q hq
    obtain ⟨hw, hlow, hhigh⟩ := mem_filter.mp hq
    obtain ⟨hi, hu, hf⟩ :=
      EXBrick.Grid.window_cell (d:=1) (g:=g) (fun _ => le_rfl) hn hL hbig hb hw
    have hx := (mem_filter.mp (Fintype.mem_piFinset.mp hu 0)).2.2.2
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hi, ?_, ?_⟩, mem_sigma.mpr ⟨hu,hf⟩⟩
    · exact (Real.rpow_le_rpow_left_iff hL).mp (hlow.trans hx.2.le)
    · exact (Real.rpow_le_rpow_left_iff hL).mp (hx.1.trans hhigh)
  · intro q _ q' _ h
    have ht := congrArg (fun z => z.2.2) h
    have hs := congrArg (fun z => z.2.1) h
    funext j
    fin_cases j
    · exact congrFun hs 0
    · exact ht

private lemma choose_error (n : ℕ) (a b : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧
      (∑ i ∈ active n, (b-a+δ) * (EXBrick.Grid.inflated n i δ * (1 / Grid.remLo n i))) ≤
        (b-a)*total n + e := by
  let f (δ : ℝ) := ∑ i ∈ active n, (b-a+δ) * (EXBrick.Grid.inflated n i δ * (1 / Grid.remLo n i))
  have hf : Continuous f := by unfold f EXBrick.Grid.inflated; fun_prop
  have h0 : f 0 = (b-a)*total n := by simp [f,EXBrick.Grid.inflated,total,Grid.fee,mul_sum]
  have ht : Tendsto f (𝓝[>] 0) (𝓝 ((b-a)*total n)) := by
    rw [← h0]
    exact hf.continuousWithinAt
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (ht.eventually_le_const (lt_add_of_pos_right _ he))).exists

private theorem sum_bound {n : ℕ} (hn : 0 < n) {a b e : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ L : ℕ in atTop, ((∑ i ∈ active n, Grid.piece L n i a b : ℕ) : ℝ) * Real.log L ≤
      ((b-a)*total n+e)*L := by
  obtain ⟨δ,hδ,hcost⟩ := choose_error n a b he
  have h : ∀ᶠ L : ℕ in atTop, ∀ i ∈ active n, (Grid.piece L n i a b : ℝ) * Real.log L ≤
      (b-a+δ) * (EXBrick.Grid.inflated n i δ * (1 / Grid.remLo n i)) * L := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have hi' : i ∈ Grid.active (d:=1) g n := (mem_filter.mp hi).1
    exact EXBrick.Grid.piece_bound hn hi' hab hδ (Grid.fibre_upper (mem_filter.mp hi').2.2.1 ha hab hb hδ)
  filter_upwards [h] with L hL
  rw [Nat.cast_sum,sum_mul]
  refine (sum_le_sum hL).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg _)

private theorem strip_bound (htotal : Tendsto total atTop (𝓝 (Real.log (1/β))))
    {a b e : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      ((strip L a b n).card:ℝ) * Real.log L / L ≤ (b-a)*(Real.log (1/β) + e) + e := by
  have ht := htotal.eventually (eventually_lt_nhds (lt_add_of_pos_right (Real.log (1/β)) he))
  filter_upwards [ht,eventually_ge_atTop 300] with n hm hn
  have hn' : 0 < n := by omega
  have hpos : 0 < Grid.step n := by unfold Grid.step; positivity
  have hbig := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [hbig,sum_bound hn' ha hab hb he,eventually_gt_atTop 1] with L h2 hs hL
  have hl : (1:ℝ) < L := by exact_mod_cast hL
  have hcount : ((strip L a b n).card:ℝ) ≤
      ((∑ i ∈ active n, Grid.piece L n i a b : ℕ) : ℝ) := by
    exact_mod_cast count_strip (a:=a) hn hl h2 hb
  rw [div_le_iff₀ (zero_lt_one.trans hl)]
  refine (mul_le_mul_of_nonneg_right hcount (Real.log_nonneg hl.le)).trans (hs.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_left hm.le (sub_nonneg.mpr hab.le)) e)
    (Nat.cast_nonneg _)

theorem charge_bound {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
      charge L n / WangSieve.H L ≤ 6.78273257 * Real.log (1/β) + ε := by
  have he' : 0 < ε / 100 := by positivity
  filter_upwards [strip_bound total_tendsto (a:=0) (b:=1.0001) (by norm_num) (by norm_num)
      (by norm_num) he',
    strip_bound total_tendsto (a:=0) (b:=0.00002) (by norm_num) (by norm_num) (by norm_num) he',
    strip_bound total_tendsto (a:=0.9989) (b:=1.0001) (by norm_num) (by norm_num) (by norm_num) he']
    with n h0 h1 h2
  filter_upwards [h0,h1,h2,eventually_gt_atTop 1] with L h0 h1 h2 hL
  have hm : 0 ≤ Real.log (1/β) := Real.log_nonneg (by norm_num [β])
  have hs : WangSieve.sing L ≠ 0 := by linarith [WangSieve.sing_half L]
  rw [charge,EXBrick.Tile.normalize hL hs]
  have hcard : ((outer L n).card:ℝ) ≤
      ((strip L 0 0.00002 n).card:ℝ) + ((strip L 0.9989 1.0001 n).card:ℝ) := by
    unfold outer
    exact_mod_cast card_union_le (strip L 0 0.00002 n) (strip L 0.9989 1.0001 n)
  have hlog := Real.log_pos (by exact_mod_cast hL : (1:ℝ) < L)
  have ho := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard hlog.le) (Nat.cast_nonneg L : 0 ≤ (L:ℝ))
  rw [add_mul, add_div] at ho
  linarith only [he,hm,h0,h1,h2,ho]

end Wedge717
end

end
