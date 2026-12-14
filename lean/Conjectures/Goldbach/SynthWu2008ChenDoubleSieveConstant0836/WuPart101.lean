import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart100

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MixedPaymentDomain

namespace MixedPayment

open Finset Set Real Filter MeasureTheory Wu2008DoubleSieve MixedSixth

open scoped Classical Topology

noncomputable section

def highRegion (δ : ℝ) : Set (ℝ × ℝ) :=
  {v | truncatedSixthLowerRegion δ v.1 v.2 ∧ (1:ℝ)/4 ≤ v.2}

def highCover (δ : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ highCells δ n, truncatedSixthClosureCell n (coarse i)

theorem highRegion_convex (δ : ℝ) : Convex ℝ (highRegion δ) := by
  intro v hv w hw a b ha hb hab
  refine ⟨(truncatedSixthMass_regions_convex δ).1 hv.1 hw.1 ha hb hab, ?_⟩
  change (1:ℝ)/4 ≤ a*v.2+b*w.2
  nlinarith [mul_le_mul_of_nonneg_left hv.2 ha, mul_le_mul_of_nonneg_left hw.2 hb]

theorem highRegion_closed (δ : ℝ) : IsClosed (highRegion δ) := by
  exact ((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))))).inter
    (isClosed_le continuous_const continuous_snd)

theorem highRegion_frontier (δ : ℝ) : volume (frontier (highRegion δ)) = 0 :=
  (highRegion_convex δ).addHaar_frontier volume

theorem highCover_measurable (δ : ℝ) (n : ℕ) : MeasurableSet (highCover δ n) :=
  MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
    truncatedSixthClosure_cell_measurable n (coarse i)))

theorem highCover_subset (δ : ℝ) (n : ℕ) : highCover δ n ⊆ highRegion δ := by
  intro v hv
  obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp hv
  have hg := high_geometry hi
  have hb : truncatedSixthLowerBeta ≤ (1:ℝ)/4 := by norm_num [truncatedSixthLowerBeta]
  change (loX n i ≤ v.1 ∧ v.1 < hiX n i) ∧
    (loY n i ≤ v.2 ∧ v.2 < hiY n i) at hv
  exact ⟨⟨hg.1.trans hv.1.1,hv.1.2.le.trans hg.2.2.2.1,
    hb.trans (hg.2.1.trans hv.2.1),hv.2.2.le.trans hg.2.2.2.2.2.1,
    (add_le_add hv.1.2.le hv.2.2.le).trans hg.2.2.2.2.2.2⟩, hg.2.1.trans hv.2.1⟩

theorem highCover_eventually {δ : ℝ} {v : ℝ × ℝ}
    (hv : v ∈ interior (highRegion δ)) : ∀ᶠ n : ℕ in atTop, v ∈ highCover δ n := by
  have hr := (interior_subset hv).1
  have hp := truncatedSixthLower_parameters
  have hx0 := hp.1.trans_le hr.1
  have hy0 := (hp.1.trans hp.2.1).trans_le hr.2.2.1
  have hx1 : v.1 < 1 := by linarith [hr.2.1,hp.2.2.1,hp.2.2.2.1]
  have hy1 : v.2 < 1 := by linarith [hr.2.2.2.1,hp.2.2.2.1]
  let j := fun n => (truncatedSixthClosureIndex n v.1,truncatedSixthClosureIndex n v.2)
  have hx := truncatedSixthClosure_corner_tendsto hx0.le
  have hy := truncatedSixthClosure_corner_tendsto hy0.le
  have hlo : Tendsto (fun n => truncatedSixthClosureLower n (j n)) atTop (𝓝 v) :=
    hx.1.prodMk_nhds hy.1
  have hup : Tendsto (fun n => truncatedSixthClosureUpper n (j n)) atTop (𝓝 v) :=
    hx.2.prodMk_nhds hy.2
  filter_upwards [hlo.eventually (mem_of_superset (isOpen_interior.mem_nhds hv) interior_subset),
    hup.eventually (mem_of_superset (isOpen_interior.mem_nhds hv) interior_subset)] with n hnlo hnup
  apply mem_iUnion₂.mpr
  refine ⟨Nat.pair (j n).1 (j n).2, ?_, ?_⟩
  · apply mem_image.mpr
    refine ⟨j n,mem_filter.mpr ⟨?_, hnlo.1.1,hnlo.2,hnup.1⟩,rfl⟩
    exact mem_product.mpr ⟨mem_range.mpr (truncatedSixthClosure_index_lt n hx0.le hx1),
      mem_range.mpr (truncatedSixthClosure_index_lt n hy0.le hy1)⟩
  · simpa only [coarse,Nat.unpair_pair,truncatedSixthClosureCell,j,mem_prod,Set.mem_Ico] using
      And.intro (truncatedSixthClosure_index_bounds n hx0.le)
        (truncatedSixthClosure_index_bounds n hy0.le)

theorem highCover_integral_tendsto (δ : ℝ) {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n => ∫ v, (highCover δ n).indicator f v) atTop
      (𝓝 (∫ v, (highRegion δ).indicator f v)) := by
  apply tendsto_integral_of_dominated_convergence (fun v => ‖f v‖)
  · intro n
    exact (hf.indicator (highCover_measurable δ n)).aestronglyMeasurable
  · exact hf.norm
  · intro n
    exact Eventually.of_forall (fun v => norm_indicator_le_norm_self _ _)
  · filter_upwards [compl_mem_ae_iff.mpr (highRegion_frontier δ)] with v hv
    by_cases hmem : v ∈ highRegion δ
    · have hin : v ∈ interior (highRegion δ) := by
        by_contra h
        exact hv ⟨subset_closure hmem,h⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [highCover_eventually hin] with n hn
      simp only [indicator_of_mem hn,indicator_of_mem hmem]
    · have hnot : ∀ n, v ∉ highCover δ n := fun n hn => hmem (highCover_subset δ n hn)
      simp only [indicator_of_notMem hmem,indicator_of_notMem (hnot _)]
      exact tendsto_const_nhds

end

end MixedPayment

end

section

-- Source: MixedRecoveryDelta

namespace MixedRecovery

open Set Filter MeasureTheory Real Wu2008DoubleSieve MixedPayment

open scoped Topology

noncomputable section

theorem highRegion_subset_zero {δ : ℝ} (hδ : 0 ≤ δ) :
    highRegion δ ⊆ highRegion 0 := by
  intro v hv
  refine ⟨⟨hv.1.1,hv.1.2.1,hv.1.2.2.1,hv.1.2.2.2.1,?_⟩,hv.2⟩
  have h := hv.1.2.2.2.2
  dsimp [truncatedSixthLowerC] at h ⊢
  linarith

theorem highRegion_delta_eventually {v : ℝ × ℝ}
    (hv : v ∈ interior (highRegion 0)) :
    ∀ᶠ δ : ℝ in 𝓝[Set.Ici 0] 0, v ∈ highRegion δ := by
  have hr := (interior_subset hv).1
  have ht : Tendsto (fun δ : ℝ => (v.1+δ,v.2)) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero,Prod.eta] using
      ((tendsto_const_nhds (x := v.1)).add
        (show Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0) from tendsto_id)).prodMk_nhds
          (tendsto_const_nhds (x := v.2))
  have he := ht.eventually (mem_of_superset (isOpen_interior.mem_nhds hv) interior_subset)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with δ h
  refine ⟨⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1,?_⟩,(interior_subset hv).2⟩
  have hh := h.1.2.2.2.2
  dsimp [truncatedSixthLowerC] at hh ⊢
  linarith

theorem highRegion_integral_delta {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun δ => ∫ v, (highRegion δ).indicator f v) (𝓝[Set.Ici 0] 0)
      (𝓝 (∫ v, (highRegion 0).indicator f v)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖f v‖)
  · exact Eventually.of_forall (fun δ =>
      (hf.indicator (highRegion_closed δ).measurableSet).aestronglyMeasurable)
  · exact Eventually.of_forall (fun _ =>
      Eventually.of_forall (fun _ => norm_indicator_le_norm_self _ _))
  · exact hf.norm
  · filter_upwards [compl_mem_ae_iff.mpr (highRegion_frontier 0)] with v hv
    by_cases hmem : v ∈ highRegion 0
    · have hin : v ∈ interior (highRegion 0) := by
        by_contra h
        exact hv ⟨subset_closure hmem,h⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [highRegion_delta_eventually hin] with δ hδ
      simp only [indicator_of_mem hδ,indicator_of_mem hmem]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hnot : v ∉ highRegion δ := fun h => hmem (highRegion_subset_zero hδ h)
      simp only [indicator_of_notMem hnot,indicator_of_notMem hmem]

theorem original_high_subset_zero : Wu08G6High.highDomain ⊆ highRegion 0 := by
  intro v hv
  have h := (Wu08G6High.high_iff v.1 v.2).mp hv
  refine ⟨⟨h.1.1,?_,?_,?_,?_⟩,h.2.1.le⟩
  · have hb := h.1.2
    norm_num [QuarterTrim.alpha,truncatedSixthLowerBeta] at hb ⊢
    linarith
  · have hb := h.2.1
    norm_num [truncatedSixthLowerBeta] at hb ⊢
    linarith
  · change v.2 ≤ 1/2-3*QuarterTrim.alpha
    linarith [h.1.1,h.2.2]
  · change v.1+v.2 ≤ 1/2-0-2*QuarterTrim.alpha
    linarith [h.2.2]

theorem highGain_indicator_zero :
    (highRegion 0).indicator HighConsumer.highGainKernel = HighConsumer.highGainKernel := by
  funext v
  by_cases hv : v ∈ highRegion 0
  · exact indicator_of_mem hv _
  · rw [indicator_of_notMem hv]
    have hn : v ∉ Wu08G6High.highDomain := fun h => hv (original_high_subset_zero h)
    simp [HighConsumer.highGainKernel,hn]

theorem original_highGain_delta :
    Tendsto (fun δ => 4*∫ v, (highRegion δ).indicator HighConsumer.highGainKernel v)
      (𝓝[Set.Ici 0] 0) (𝓝 HighConsumer.highGain) := by
  have h := (highRegion_integral_delta HighConsumer.highGain_integrable).const_mul 4
  simpa only [highGain_indicator_zero,HighConsumer.highGain] using h

theorem original_highGain_small_delta {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 ≤ δ → δ < d →
      HighConsumer.highGain-ε < 4*∫ v, (highRegion δ).indicator HighConsumer.highGainKernel v := by
  have h := original_highGain_delta.eventually_const_lt (sub_lt_self _ hε)
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨d,hd,?_⟩
  intro δ hδ hdδ
  apply hsub
  refine ⟨hball ?_,hδ⟩
  simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hδ] using hdδ

theorem original_highGain_cells (δ : ℝ) :
    Tendsto (fun n => 4*∫ v, (highCover δ n).indicator HighConsumer.highGainKernel v) atTop
      (𝓝 (4*∫ v, (highRegion δ).indicator HighConsumer.highGainKernel v)) :=
  (highCover_integral_tendsto δ HighConsumer.highGain_integrable).const_mul 4

end

end MixedRecovery

end

section

-- Source: MixedRecoveryTheta

namespace MixedRecovery

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem singular_prime_upper {N p : ℕ} (hN : 0 < N) (hp : Nat.Prime p) (hp3 : 2 < p) :
    wuSingularSeries (p*N) ≤ 2*wuSingularSeries N := by
  have hC := (wuSingularSeries_pos N hN).le
  by_cases hd : p ∣ N
  · rw [wuSingularSeries_mul_prime_of_dvd hN hp hd]
    linarith
  · rw [wuSingularSeries_mul_prime_of_not_dvd hN hp hp3 hd]
    have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
    have hr : ((p:ℝ)-1)/(p-2) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hr hC]

theorem singular_pair_upper {N p q : ℕ} (hN : 0 < N)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp3 : 2 < p) (hq3 : 2 < q) :
    wuSingularSeries (p*q*N) ≤ 4*wuSingularSeries N := by
  have h1 := singular_prime_upper (Nat.mul_pos hq.pos hN) hp hp3
  have h2 := singular_prime_upper hN hq hq3
  rw [← mul_assoc] at h1
  linarith only [h1,h2]

theorem pair_totient_lower {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p:ℝ)*q/4 ≤ Nat.totient (p*q) := by
  have ht := Nat.totient_super_multiplicative p q
  rw [Nat.totient_prime hp,Nat.totient_prime hq] at ht
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hreal : ((p:ℝ)-1)*((q:ℝ)-1) ≤ Nat.totient (p*q) := by
    have hc : ((p-1:ℕ):ℝ)*((q-1:ℕ):ℝ) ≤ Nat.totient (p*q) := by exact_mod_cast ht
    simpa only [Nat.cast_sub hp.one_lt.le,Nat.cast_sub hq.one_lt.le,Nat.cast_one] using hc
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (show 0 ≤ (q:ℝ)-2 by linarith)]

theorem retained_log_lower {N : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 ≤ δ) (hp : p ∈ truncatedSixthLowerPairs N δ) :
    2*truncatedSixthLowerAlpha*log N ≤
      log ((N:ℝ)^truncatedSixthLowerC δ/(p.1*p.2:ℕ)) := by
  have hs := (truncatedSixthLower_prime_s_bounds hN hδ hp).1
  have hNR : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hz : 0 < log ((N:ℝ)^truncatedSixthLowerAlpha) := by
    rw [log_rpow hNR]
    exact mul_pos truncatedSixthLower_parameters.1 (log_pos (by exact_mod_cast hN))
  change 2 ≤ _ / log ((N:ℝ)^truncatedSixthLowerAlpha) at hs
  have hh := (le_div_iff₀ hz).mp hs
  rw [log_rpow hNR] at hh
  nlinarith only [hh]

theorem box_theta_upper {N : ℕ} {δ Δ X Y : ℝ}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hr : truncatedSixthLowerRegion δ X Y)
    (hpa : (N:ℝ)^truncatedSixthLowerAlpha ≤ (N:ℝ)^X/Δ)
    (hqb : (N:ℝ)^truncatedSixthLowerBeta ≤ (N:ℝ)^Y/Δ)
    (hlarge : (3:ℝ) ≤ (N:ℝ)^truncatedSixthLowerAlpha) :
    boxTheta N ((N:ℝ)^truncatedSixthLowerC δ)
      (convolutionWuWindows N Δ ![(N:ℝ)^X,(N:ℝ)^Y]) ≤
      4*∑ p ∈ truncatedSixthLowerBoxPairs N Δ X Y, truncatedSixthLowerClassicalTheta N δ p := by
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have hW : convolutionWuWindows N Δ ![(N:ℝ)^X,(N:ℝ)^Y] =
      ![primeWindow N ((N:ℝ)^X/Δ) ((N:ℝ)^X),primeWindow N ((N:ℝ)^Y/Δ) ((N:ℝ)^Y)] := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun z => Fin.elim0 z) k) j
  rw [boxTheta,hW]
  simp only [mul_div_assoc]
  rw [truncatedSixthLower_two_window_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have hpv := mem_primeWindow.mp (mem_product.mp hp).1
  have hqv := mem_primeWindow.mp (mem_product.mp hp).2
  have hpa3 : (3:ℝ) ≤ p.1 := hlarge.trans (hpa.trans hpv.2.2.1)
  have hq3 : (3:ℝ) ≤ p.2 := hlarge.trans
    ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le : (1:ℝ) ≤ N)
      truncatedSixthLower_parameters.2.1.le).trans (hqb.trans hqv.2.2.1))
  have hC := singular_pair_upper hN0 hpv.1 hqv.1 (by exact_mod_cast hpa3) (by exact_mod_cast hq3)
  have hsub := HighConsumer.retained_box_subset hN1 hr hpa hqb hp
  have hlog := retained_log_lower hN1 hδ hsub
  have hlpos : 0 < log ((N:ℝ)^truncatedSixthLowerC δ/(p.1*p.2:ℕ)) :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) truncatedSixthLower_parameters.1)
      (log_pos (by exact_mod_cast hN1))) hlog
  have htpos : (0:ℝ) < Nat.totient (p.1*p.2) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hpv.1.pos hqv.1.pos)
  have hli : 0 ≤ logarithmicIntegral N :=
    (show (0:ℝ) ≤ N/(2*log N) by positivity).trans (box_trueLi_lower hN)
  have h := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hC (mul_pos htpos hlpos).le)
    (show (0:ℝ) ≤ 4*logarithmicIntegral N by positivity)
  change 4*logarithmicIntegral N*(wuSingularSeries (p.1*p.2*N)/_) ≤ _
  convert h using 1
  unfold truncatedSixthLowerClassicalTheta
  ring

end

end MixedRecovery

end

section

-- Source: MixedEtaGeometry

namespace MixedEta

open Finset Real Wu2008DoubleSieve MixedSixth

open scoped Classical Topology

noncomputable section

theorem theta_swap (N : ℕ) (Q Δ X Y : ℝ) :
    boxTheta N Q (convolutionWuWindows N Δ ![(N:ℝ)^Y,(N:ℝ)^X]) =
      boxTheta N Q (convolutionWuWindows N Δ ![(N:ℝ)^X,(N:ℝ)^Y]) := by
  have hw (a b : ℝ) : convolutionWuWindows N Δ ![a,b] =
      ![primeWindow N (a/Δ) a,primeWindow N (b/Δ) b] := by
    funext j
    exact Fin.cases rfl (fun k => Fin.cases rfl (fun z => Fin.elim0 z) k) j
  rw [hw,hw,boxTheta,boxTheta]
  simp only [mul_div_assoc]
  rw [truncatedSixthLower_two_window_sum,truncatedSixthLower_two_window_sum]
  simp only [sum_product]
  rw [sum_comm]
  apply congrArg
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp only [mul_comm p q]

def pairBox (N n k : ℕ) : Finset (ℕ × ℕ) :=
  truncatedSixthLowerBoxPairs N (truncatedSixthMassDelta N) (x N n k) (y N n k)

def selected (N n : ℕ) (K : Finset ℕ) : Finset (ℕ × ℕ) :=
  (packing N n K).biUnion (pairBox N n)

def classicalMass (N : ℕ) (δ : ℝ) (S : Finset (ℕ × ℕ)) : ℝ :=
  ∑ p ∈ S, truncatedSixthLowerClassicalTheta N δ p

def theta (N n k : ℕ) (δ : ℝ) : ℝ :=
  boxTheta N ((N:ℝ)^truncatedSixthLowerC δ)
    (convolutionWuWindows N (truncatedSixthMassDelta N) ![(N:ℝ)^x N n k,(N:ℝ)^y N n k])

theorem selected_sum {N n : ℕ} (hN : 1 < N) (δ : ℝ) (K : Finset ℕ) :
    classicalMass N δ (selected N n K) =
      ∑ k ∈ packing N n K, classicalMass N δ (pairBox N n k) := by
  exact sum_biUnion (physical_pairwise hN K)

theorem classicalMass_nonneg {N : ℕ} {δ : ℝ} {S : Finset (ℕ × ℕ)}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hS : S ⊆ truncatedSixthLowerPairs N δ) :
    0 ≤ classicalMass N δ S :=
  sum_nonneg (fun _ hp => truncatedSixthClosure_classical_theta_nonneg hN hδ (hS hp))

theorem actual_selected_geometry {N : ℕ} {δ : ℝ} (hN : 1 < N) (hδ : 0 ≤ δ) (n : ℕ) :
    selected N n (lowCells δ n) ⊆ truncatedSixthLowerPairs N δ ∧
    selected N n (highCells δ n) ⊆ truncatedSixthLowerPairs N δ ∧
    Disjoint (selected N n (lowCells δ n)) (selected N n (highCells δ n)) := by
  obtain ⟨hl,hp,hq,_,_,hh,hP,hQ,_,_⟩ := actual_geometry hN hδ n
  have hQb (k : ℕ) (hk : k ∈ packing N n (highCells δ n)) :
      (N:ℝ)^truncatedSixthLowerBeta ≤ (N:ℝ)^y N n k/truncatedSixthMassDelta N :=
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
      (show truncatedSixthLowerBeta ≤ (1:ℝ)/4 by norm_num [truncatedSixthLowerBeta])).trans (hQ k hk)
  refine ⟨?_,?_,?_⟩
  · intro p hp'
    obtain ⟨k,hk,hpk⟩ := mem_biUnion.mp hp'
    exact HighConsumer.retained_box_subset hN (hl k hk).1 (hp k hk) (hq k hk) hpk
  · intro p hp'
    obtain ⟨k,hk,hpk⟩ := mem_biUnion.mp hp'
    exact HighConsumer.retained_box_subset hN (hh k hk).1 (hP k hk) (hQb k hk) hpk
  · apply disjoint_left.mpr
    intro p hp' hq'
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp'
    obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hq'
    exact disjoint_left.mp (HighConsumer.low_high_disjoint hN hδ (hl i hi) (hQ j hj)) hpi hpj

theorem actual_theta_upper {N : ℕ} {δ : ℝ} (hN : 4 ≤ N) (hδ : 0 ≤ δ)
    (hlarge : (3:ℝ) ≤ (N:ℝ)^truncatedSixthLowerAlpha) (n : ℕ) :
    (∑ k ∈ packing N n (lowCells δ n), theta N n k δ) +
      (∑ k ∈ packing N n (highCells δ n), theta N n k δ) ≤
    4*(classicalMass N δ (selected N n (lowCells δ n)) +
      classicalMass N δ (selected N n (highCells δ n))) := by
  have hN1 : 1 < N := by omega
  obtain ⟨hl,hp,hq,_,_,hh,hP,hQ,_,_⟩ := actual_geometry hN1 hδ n
  rw [selected_sum hN1,selected_sum hN1,mul_add,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro k hk
    exact MixedRecovery.box_theta_upper hN hδ (hl k hk).1 (hp k hk) (hq k hk) hlarge
  · apply sum_le_sum
    intro k hk
    apply MixedRecovery.box_theta_upper hN hδ (hh k hk).1 (hP k hk) _ hlarge
    exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le)
      (show truncatedSixthLowerBeta ≤ (1:ℝ)/4 by norm_num [truncatedSixthLowerBeta])).trans (hQ k hk)

end

end MixedEta

end

section

-- Source: MixedEtaDebit

namespace MixedEta

open Finset Real Wu2008DoubleSieve MixedSixth

open scoped Classical Topology

noncomputable section

def complement (N n : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) :=
  truncatedSixthLowerPairs N δ \
    (selected N n (lowCells δ n) ∪ selected N n (highCells δ n))

def etaMass (N n : ℕ) (δ : ℝ) : ℝ :=
  15*classicalMass N δ (complement N n δ) +
    (∑ k ∈ packing N n (lowCells δ n), theta N n k δ) +
    (∑ k ∈ packing N n (highCells δ n), theta N n k δ)

theorem main_eta_exact (N n : ℕ) (δ η : ℝ) :
    main N n δ η = main N n δ 0 - η*etaMass N n δ := by
  unfold main HighConsumer.mixedMain
  simp_rw [theta_swap]
  unfold truncatedSixthLowerNormalizedMain etaMass classicalMass complement selected pairBox theta
    truncatedSixthLowerC
  simp only [sub_mul,sum_sub_distrib,mul_zero,sub_zero,← mul_sum]
  ring

theorem classical_partition {N : ℕ} {δ : ℝ} (hN : 1 < N) (hδ : 0 ≤ δ) (n : ℕ) :
    classicalMass N δ (truncatedSixthLowerPairs N δ) =
      classicalMass N δ (complement N n δ) +
      classicalMass N δ (selected N n (lowCells δ n)) +
      classicalMass N δ (selected N n (highCells δ n)) := by
  obtain ⟨hl,hh,hd⟩ := actual_selected_geometry hN hδ n
  unfold classicalMass complement
  rw [add_assoc,← sum_union hd,← sum_union sdiff_disjoint,
    sdiff_union_of_subset (union_subset hl hh)]

theorem etaMass_upper {N : ℕ} {δ : ℝ} (hN : 4 ≤ N) (hδ : 0 ≤ δ)
    (hlarge : (3:ℝ) ≤ (N:ℝ)^truncatedSixthLowerAlpha) (n : ℕ) :
    etaMass N n δ ≤ 15*classicalMass N δ (truncatedSixthLowerPairs N δ) := by
  have hN1 : 1 < N := by omega
  obtain ⟨hl,hh,_⟩ := actual_selected_geometry hN1 hδ n
  have hl0 := classicalMass_nonneg hN hδ hl
  have hh0 := classicalMass_nonneg hN hδ hh
  have hup := actual_theta_upper hN hδ hlarge n
  rw [classical_partition hN1 hδ n]
  unfold etaMass
  linarith only [hup,hl0,hh0]

theorem actual_main_eta_lower {N : ℕ} {δ η : ℝ} (hN : 4 ≤ N) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hlarge : (3:ℝ) ≤ (N:ℝ)^truncatedSixthLowerAlpha) (n : ℕ) :
    main N n δ 0 - 15*η*classicalMass N δ (truncatedSixthLowerPairs N δ) ≤
      main N n δ η := by
  rw [main_eta_exact N n δ η]
  have h := mul_le_mul_of_nonneg_left (etaMass_upper hN hδ hlarge n) hη
  nlinarith only [h]

end

end MixedEta

end

section

-- Source: MixedEtaScalar

namespace MixedEta

open Finset Real Wu2008DoubleSieve Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

noncomputable section

def envelopeReciprocal (N : ℕ) : ℝ :=
  primeReciprocalLogRectangle N (truncatedSixthLowerAlpha/2) 1 (truncatedSixthLowerAlpha/2) 1

def envelopeMass : ℝ :=
  logarithmicRectangleMass (truncatedSixthLowerAlpha/2) 1 (truncatedSixthLowerAlpha/2) 1

def etaConstant : ℝ := (16/truncatedSixthLowerAlpha)*(envelopeMass+1)

theorem etaConstant_pos : 0 < etaConstant := by
  have he : 0 ≤ envelopeMass := by
    unfold envelopeMass logarithmicRectangleMass
    exact mul_self_nonneg _
  unfold etaConstant
  exact mul_pos (div_pos (by norm_num) truncatedSixthLower_parameters.1) (by linarith)

theorem reciprocal_enclosed {N : ℕ} {δ : ℝ} (hN : 1 < N) :
    (∑ p ∈ truncatedSixthLowerPairs N δ, 1/((p.1:ℝ)*p.2)) ≤ envelopeReciprocal N := by
  let P := (range (MathlibNt.SieveTheory.PrimeReciprocalLogScale.rpowFloor N 1+1)).filter
    (fun p => Nat.Prime p ∧ (N:ℝ)^(truncatedSixthLowerAlpha/2) < p ∧ (p:ℝ) ≤ (N:ℝ)^(1:ℝ))
  have hNR : (1:ℝ) < N := by exact_mod_cast hN
  have hpar := truncatedSixthLower_parameters
  have hmem {p : ℕ} {a b : ℝ} (ha : truncatedSixthLowerAlpha ≤ a) (hb : b ≤ 1)
      (hp : p ∈ primeWindow N ((N:ℝ)^a) ((N:ℝ)^b)) : p ∈ P := by
    obtain ⟨hp,hcop,hlo,hhi⟩ := mem_primeWindow.mp hp
    have hup : (p:ℝ) ≤ (N:ℝ)^(1:ℝ) := hhi.le.trans (rpow_le_rpow_of_exponent_le hNR.le hb)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hup)),hp,?_,hup⟩
    exact (rpow_lt_rpow_of_exponent_lt hNR (show truncatedSixthLowerAlpha/2 < a by linarith [hpar.1])).trans_le hlo
  have hsub : truncatedSixthLowerPairs N δ ⊆ P ×ˢ P := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨hmem le_rfl (by linarith [hpar.2.2.1,hpar.2.2.2.1]) hp,
      hmem hpar.2.1.le (by linarith [hpar.2.2.2.1]) hq⟩
  have hs := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    (show 0 ≤ 1/((p.1:ℝ)*p.2) by positivity))
  simpa only [envelopeReciprocal,primeReciprocalLogRectangle,sum_product,P] using hs

theorem classical_point_upper {N : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 4 ≤ N) (hδ : 0 ≤ δ) (hp : p ∈ truncatedSixthLowerPairs N δ)
    (hli : logarithmicIntegral N ≤ 2*(N:ℝ)/log N) :
    truncatedSixthLowerClassicalTheta N δ p ≤
      (16/truncatedSixthLowerAlpha)*truncatedSixthMassScale N*(1/((p.1:ℝ)*p.2)) := by
  have hN1 : 1 < N := by omega
  have hN0 : 0 < N := by omega
  have hlog : 0 < log (N:ℝ) := log_pos (by exact_mod_cast hN1)
  obtain ⟨hpm,hqm⟩ := mem_product.mp (mem_filter.mp hp).1
  have hpP := (mem_primeWindow.mp hpm).1
  have hqP := (mem_primeWindow.mp hqm).1
  have hp0 : (0:ℝ) < p.1 := by exact_mod_cast hpP.pos
  have hq0 : (0:ℝ) < p.2 := by exact_mod_cast hqP.pos
  have ha := truncatedSixthLower_parameters.1
  have hC := (wuSingularSeries_pos N hN0).le
  have ht := MixedRecovery.pair_totient_lower hpP hqP
  have hl := MixedRecovery.retained_log_lower hN1 hδ hp
  have hbase : 0 < (p.1:ℝ)*p.2/4 := by positivity
  have hden : (p.1:ℝ)*p.2/4*(2*truncatedSixthLowerAlpha*log N) ≤
      (Nat.totient (p.1*p.2):ℝ)*log ((N:ℝ)^truncatedSixthLowerC δ/(p.1*p.2:ℕ)) :=
    mul_le_mul ht hl (by positivity) (Nat.cast_nonneg _)
  have hden0 : 0 < (p.1:ℝ)*p.2/4*(2*truncatedSixthLowerAlpha*log N) := by positivity
  have hnum := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hli (show (0:ℝ) ≤ 4 by norm_num)) hC
  unfold truncatedSixthLowerClassicalTheta
  apply (div_le_div_of_nonneg_right hnum (hden0.le.trans hden)).trans
  apply (div_le_div_of_nonneg_left (show 0 ≤ 4*(2*(N:ℝ)/log N)*wuSingularSeries N by positivity)
    hden0 hden).trans
  apply le_of_eq
  unfold truncatedSixthMassScale
  field_simp
  ring

theorem total_classical_upper : ∀ᶠ N : ℕ in atTop, ∀ δ : ℝ, 0 ≤ δ →
    classicalMass N δ (truncatedSixthLowerPairs N δ) ≤ etaConstant*truncatedSixthMassScale N := by
  have ha := truncatedSixthLower_parameters.1
  have ha1 : truncatedSixthLowerAlpha/2 < (1:ℝ) := by
    have hp := truncatedSixthLower_parameters
    linarith [hp.2.1,hp.2.2.1,hp.2.2.2.1]
  have hm := tendsto_primeReciprocalLogRectangle (half_pos ha) ha1 (half_pos ha) ha1
  have he : ∀ᶠ N : ℕ in atTop, envelopeReciprocal N < envelopeMass+1 :=
    hm.eventually_lt_const (by unfold envelopeMass; linarith)
  obtain ⟨T,hT,hli⟩ := SingleUpperPrimePayment.trueLi_upper (show (0:ℝ) < 1 by norm_num)
  filter_upwards [he,eventually_ge_atTop T] with N hmass hN
  intro δ hδ
  have hN4 : 4 ≤ N := hT.trans hN
  have hl : logarithmicIntegral N ≤ 2*(N:ℝ)/log N := by
    have h := hli N hN
    norm_num at h
    exact h
  have hs := sum_le_sum (fun p hp => classical_point_upper hN4 hδ hp hl)
  have hscale := truncatedSixthClosure_scale_nonneg hN4
  have hc : 0 ≤ (16/truncatedSixthLowerAlpha)*truncatedSixthMassScale N := by positivity
  rw [← mul_sum] at hs
  apply hs.trans
  have hb := (reciprocal_enclosed (δ := δ) (show 1 < N by omega)).trans hmass.le
  have hh := mul_le_mul_of_nonneg_left hb hc
  unfold etaConstant
  convert hh using 1
  ring

end

end MixedEta

end

section

-- Source: MixedEtaWeighted

namespace MixedEta

open Finset Real Wu2008DoubleSieve MixedSixth Filter

open scoped Classical Topology

noncomputable section

def highMain (N n : ℕ) (δ : ℝ) : ℝ :=
  ∑ k ∈ packing N n (highCells δ n),
    (log (sourceS δ n k-1)+(1/10000)*log (2/(sourceS δ n k-1)))*theta N n k δ

end

end MixedEta

end

section

-- Source: HighIncrementGeometry

namespace HighIncrement

open Finset Real Wu2008DoubleSieve MixedSixth MixedEta Filter

open scoped Classical Topology

noncomputable section

def E (N n : ℕ) (δ : ℝ) : ℝ :=
  highMain N n δ - truncatedSixthLowerNormalizedMain N δ 0
    (selected N n (highCells δ n))

def mesh (n : ℕ) : ℝ := 1/(n+1:ℕ)

def source (δ : ℝ) (n i : ℕ) : ℝ := truncatedSixthLowerS δ (hiX n i) (hiY n i)

def reserve : ℝ := PositiveH.lowerCorrection (29/10)

def gainWeight (δ : ℝ) (n i : ℕ) : ℝ := (3/2)*PositiveH.lowerCorrection (source δ n i)

theorem reserve_pos : 0 < reserve :=
  PositiveH.lowerCorrection_pos (by norm_num) (by norm_num)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem widths (n i : ℕ) : hiX n i-loX n i = mesh n ∧ hiY n i-loY n i = mesh n := by
  simp only [hiX,loX,hiY,loY,truncatedSixthClosureHi,truncatedSixthClosureLo,mesh,Nat.cast_add,Nat.cast_one]
  constructor <;> ring

theorem source_bounds {δ : ℝ} (hδ : 0 ≤ δ) {n i : ℕ} (hi : i ∈ highCells δ n) :
    2 ≤ source δ n i ∧ source δ n i ≤ 29/10 := by
  have hg := high_geometry hi
  exact HighConsumer.high_source_bounds hδ hg.2.2
    (hg.2.1.trans_lt (truncatedSixthClosure_lo_lt_hi n (coarse i).2))

theorem reserve_le {δ : ℝ} (hδ : 0 ≤ δ) {n i : ℕ} (hi : i ∈ highCells δ n) :
    reserve ≤ PositiveH.lowerCorrection (source δ n i) :=
  HighConsumer.correction_antitone (by linarith [(source_bounds hδ hi).1]) (source_bounds hδ hi).2

theorem gainWeight_pos {δ : ℝ} (hδ : 0 ≤ δ) {n i : ℕ} (hi : i ∈ highCells δ n) :
    0 < gainWeight δ n i := by
  unfold gainWeight
  exact mul_pos (by norm_num) (reserve_pos.trans_le (reserve_le hδ hi))

theorem prime_source_bounds {N n k : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 ≤ δ) (hk : k ∈ packing N n (highCells δ n))
    (hp : p ∈ pairBox N n k) :
    source δ n (outer k) ≤ truncatedSixthLowerPrimeS N δ p ∧
    truncatedSixthLowerPrimeS N δ p-source δ n (outer k) ≤ 2*mesh n/truncatedSixthLowerAlpha ∧
    2 ≤ truncatedSixthLowerPrimeS N δ p ∧ truncatedSixthLowerPrimeS N δ p ≤ 4 := by
  have hg := high_geometry (packing_mem hk).1
  have hpall := (actual_selected_geometry hN hδ n).2.1
    (mem_biUnion.mpr ⟨k,hk,hp⟩)
  have hbox := physical_box_subset hN hk hp
  obtain ⟨hpx,hpy⟩ := mem_product.mp hbox
  have hx := truncatedSixthLower_coordinate_window hN hpx
  have hy := truncatedSixthLower_coordinate_window hN hpy
  have he := truncatedSixthLower_prime_s_eq hN hpall
  have hslo := (truncatedSixthLower_prime_s_bounds hN hδ hpall).1
  have horder := truncatedSixthClosure_s_order (δ := δ)
    (l := (log (p.1:ℝ)/log N,log (p.2:ℝ)/log N))
    (u := (hiX n (outer k),hiY n (outer k))) ⟨hx.2.le,hy.2.le⟩
  rw [← he] at horder
  refine ⟨horder,?_,hslo,?_⟩
  · rw [he]
    dsimp [source,truncatedSixthLowerS]
    rw [← sub_div,div_le_div_iff_of_pos_right truncatedSixthLower_parameters.1]
    linarith [(widths n (outer k)).1,(widths n (outer k)).2]
  · rw [he]
    apply (div_le_iff₀ truncatedSixthLower_parameters.1).mpr
    have hxlo := hg.1.trans hx.1
    have hylo := hg.2.1.trans hy.1
    norm_num [truncatedSixthLowerC,truncatedSixthLowerAlpha] at hxlo ⊢
    linarith

theorem classical_coefficient_upper {N n k : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 ≤ δ) (hk : k ∈ packing N n (highCells δ n))
    (hp : p ∈ pairBox N n k) (hm : 2*mesh n/truncatedSixthLowerAlpha ≤ reserve/2) :
    wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p) + gainWeight δ n (outer k) ≤
      highCoefficient δ n (outer k) := by
  obtain ⟨hsu,hloss,hs,hu⟩ := prime_source_bounds hN hδ hk hp
  have hlog := HighConsumer.logarithm_shift_loss (source_bounds hδ (packing_mem hk).1).1 hsu
  have he := ClassicalLossBottleneck.initial_exact hs hu
  have hr := reserve_le hδ (packing_mem hk).1
  unfold highCoefficient gainWeight source PositiveH.lowerCorrection at *
  dsimp at *
  linarith

end

end HighIncrement

end

section

-- Source: LowComplementGeometry

namespace LowComplement

open Finset Real Wu2008DoubleSieve MixedSixth

open scoped Classical Topology

noncomputable section

def B (N n : ℕ) (δ : ℝ) : ℝ :=
  main N n δ 0 - (MixedEta.highMain N n δ -
    truncatedSixthLowerNormalizedMain N δ 0 (MixedEta.selected N n (highCells δ n)))

def lowMain (N n : ℕ) (δ : ℝ) : ℝ :=
  ∑ k ∈ packing N n (lowCells δ n),
    (wuLowerCoefficient (sourceS δ n k) + wuImprovementLimit false δ (sourceS δ n k)) *
      MixedEta.theta N n k δ

def rest (N n : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) :=
  truncatedSixthLowerPairs N δ \ MixedEta.selected N n (lowCells δ n)

theorem split_raw (N n : ℕ) (δ : ℝ) :
    B N n δ = truncatedSixthLowerNormalizedMain N δ 0 (MixedEta.complement N n δ) +
      lowMain N n δ +
      truncatedSixthLowerNormalizedMain N δ 0 (MixedEta.selected N n (highCells δ n)) := by
  unfold B main HighConsumer.mixedMain
  simp_rw [MixedEta.theta_swap]
  simp only [sub_zero]
  change truncatedSixthLowerNormalizedMain N δ 0 (MixedEta.complement N n δ) +
    lowMain N n δ + MixedEta.highMain N n δ -
    (MixedEta.highMain N n δ - truncatedSixthLowerNormalizedMain N δ 0
      (MixedEta.selected N n (highCells δ n))) = _
  ring

theorem rest_partition {N n : ℕ} {δ : ℝ} (hN : 1 < N) (hδ : 0 ≤ δ) :
    rest N n δ = MixedEta.complement N n δ ∪ MixedEta.selected N n (highCells δ n) := by
  obtain ⟨_,hh,hd⟩ := MixedEta.actual_selected_geometry hN hδ n
  ext p
  simp only [rest,MixedEta.complement,mem_sdiff,mem_union]
  constructor
  · rintro ⟨hp,hl⟩
    by_cases hx : p ∈ MixedEta.selected N n (highCells δ n)
    · exact Or.inr hx
    · exact Or.inl ⟨hp,not_or.mpr ⟨hl,hx⟩⟩
  · rintro (⟨hp,h⟩ | hp)
    · exact ⟨hp,fun hl => h (Or.inl hl)⟩
    · exact ⟨hh hp,fun hl => disjoint_left.mp hd hl hp⟩

theorem B_eq_rest_low {N n : ℕ} {δ : ℝ} (hN : 1 < N) (hδ : 0 ≤ δ) :
    B N n δ = truncatedSixthLowerNormalizedMain N δ 0 (rest N n δ) + lowMain N n δ := by
  have hd : Disjoint (MixedEta.complement N n δ) (MixedEta.selected N n (highCells δ n)) := by
    apply disjoint_left.mpr
    intro p hp hh
    exact (mem_sdiff.mp hp).2 (mem_union_right _ hh)
  rw [split_raw,rest_partition hN hδ]
  unfold truncatedSixthLowerNormalizedMain
  rw [sum_union hd]
  ring

end

end LowComplement

end

section

-- Source: HighIncrementDebit

namespace HighIncrement

open Finset Real Wu2008DoubleSieve MixedSixth MixedEta Filter

open scoped Classical Topology

noncomputable section

def gainScalar (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ highCells δ n, gainWeight δ n i *
    truncatedSixthMassRectangleCoefficient δ (loX n i) (hiX n i) (loY n i) (hiY n i)

theorem E_lower {N n : ℕ} {δ : ℝ} (hN : 4 ≤ N) (hδ : 0 ≤ δ)
    (hm : 2*mesh n/truncatedSixthLowerAlpha ≤ reserve/2) :
    (∑ i ∈ highCells δ n, gainWeight δ n i *
      rectangleTheta N δ (loX n i) (hiX n i) (loY n i) (hiY n i)) ≤ E N n δ := by
  have hN1 : 1 < N := by omega
  have heq : truncatedSixthLowerNormalizedMain N δ 0 (selected N n (highCells δ n)) =
      ∑ k ∈ packing N n (highCells δ n), ∑ p ∈ pairBox N n k,
        wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p)*truncatedSixthLowerClassicalTheta N δ p := by
    unfold truncatedSixthLowerNormalizedMain selected
    simp only [mul_zero,sub_zero]
    exact sum_biUnion (physical_pairwise hN1 _)
  have hlab : ∀ k ∈ packing N n (highCells δ n),
      gainWeight δ n (outer k)*theta N n k δ +
        (∑ p ∈ pairBox N n k, wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p)*
          truncatedSixthLowerClassicalTheta N δ p) ≤
      highCoefficient δ n (outer k)*theta N n k δ := by
    intro k hk
    have hi := (packing_mem hk).1
    have hr := (actual_geometry hN1 hδ n).2.2.2.2.2.1 k hk
    have hlo := fine_lower_endpoints hN1 hk
    have hg := high_geometry hi
    have hb : (N:ℝ)^truncatedSixthLowerBeta ≤ (N:ℝ)^y N n k/truncatedSixthMassDelta N :=
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le)
        ((show truncatedSixthLowerBeta ≤ (1:ℝ)/4 by norm_num [truncatedSixthLowerBeta]).trans hg.2.1)).trans hlo.2
    have ha : (N:ℝ)^truncatedSixthLowerAlpha ≤ (N:ℝ)^x N n k/truncatedSixthMassDelta N :=
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1.le) hg.1).trans hlo.1
    have hd : classicalMass N δ (pairBox N n k) ≤ theta N n k δ :=
      theta_dominates_classical hN hδ hr.1 ha hb
    have hcoef0 : 0 ≤ highCoefficient δ n (outer k)-gainWeight δ n (outer k) := by
      have hs := (source_bounds hδ hi).1
      have hc := (gainWeight_pos hδ hi).le
      have hl := log_nonneg (show 1 ≤ source δ n (outer k)-1 by linarith)
      unfold highCoefficient gainWeight source PositiveH.lowerCorrection at *
      dsimp at *
      linarith
    have hs : (∑ p ∈ pairBox N n k, wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p)*
        truncatedSixthLowerClassicalTheta N δ p) ≤
        (highCoefficient δ n (outer k)-gainWeight δ n (outer k))*classicalMass N δ (pairBox N n k) := by
      unfold classicalMass
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      have hpall := (actual_selected_geometry hN1 hδ n).2.1 (mem_biUnion.mpr ⟨k,hk,hp⟩)
      exact mul_le_mul_of_nonneg_right (by linarith [classical_coefficient_upper hN1 hδ hk hp hm])
        (truncatedSixthClosure_classical_theta_nonneg hN hδ hpall)
    have ht := hs.trans (mul_le_mul_of_nonneg_left hd hcoef0)
    nlinarith only [ht]
  have hall := sum_le_sum hlab
  rw [sum_add_distrib] at hall
  have hsum : (∑ k ∈ packing N n (highCells δ n), gainWeight δ n (outer k)*theta N n k δ) =
      ∑ i ∈ highCells δ n, gainWeight δ n i *
        rectangleTheta N δ (loX n i) (hiX n i) (loY n i) (hiY n i) := by
    rw [sum_packing]
    apply sum_congr rfl
    intro i _
    simp only [outer,MixedSixth.inner,x,y,Nat.unpair_pair,theta,rectangleTheta,mul_sum]
  have hmain : (∑ k ∈ packing N n (highCells δ n), highCoefficient δ n (outer k)*theta N n k δ) =
      highMain N n δ := rfl
  rw [hsum,hmain,← heq] at hall
  unfold E
  linarith only [hall]

theorem gainScalar_lower {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (n : ℕ)
    (hm : 2*mesh n/truncatedSixthLowerAlpha ≤ reserve/2) :
    ∀ᶠ N : ℕ in atTop, (gainScalar δ n-ε)*truncatedSixthMassScale N ≤ E N n δ := by
  let W := ∑ i ∈ highCells δ n, gainWeight δ n i
  have hW : 0 ≤ W := sum_nonneg (fun _ hi => (gainWeight_pos hδ hi).le)
  let e := ε/(W+1)
  have he : 0 < e := div_pos hε (by linarith)
  have herr : e*W ≤ ε := by
    have h := (div_le_iff₀ (show 0 < W+1 by linarith)).mpr
      (show ε*W ≤ ε*(W+1) by nlinarith)
    simpa only [e,div_mul_eq_mul_div] using h
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i ∈ highCells δ n,
      (truncatedSixthMassRectangleCoefficient δ (loX n i) (hiX n i) (loY n i) (hiY n i)-e)*
        truncatedSixthMassScale N ≤ rectangleTheta N δ (loX n i) (hiX n i) (loY n i) (hiY n i) := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hg := high_geometry hi
    exact rectangle_theta_sharp hδ (truncatedSixthClosure_lo_lt_hi n (coarse i).1).le
      (truncatedSixthClosure_lo_lt_hi n (coarse i).2).le hg.1
      ((show truncatedSixthLowerBeta ≤ (1:ℝ)/4 by norm_num [truncatedSixthLowerBeta]).trans hg.2.1) hg.2.2 he
  filter_upwards [hall,eventually_ge_atTop (4:ℕ)] with N hN hN4
  have hs := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hN i hi) (gainWeight_pos hδ hi).le)
  have heq : (∑ i ∈ highCells δ n, gainWeight δ n i *
      ((truncatedSixthMassRectangleCoefficient δ (loX n i) (hiX n i) (loY n i) (hiY n i)-e)*
        truncatedSixthMassScale N)) = (gainScalar δ n-e*W)*truncatedSixthMassScale N := by
    unfold gainScalar W
    simp only [sub_mul,mul_sub,← mul_assoc]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul]
    ring
  rw [heq] at hs
  exact (mul_le_mul_of_nonneg_right (by linarith only [herr])
    (truncatedSixthClosure_scale_nonneg hN4)).trans (hs.trans (E_lower hN4 hδ hm))

end

end HighIncrement

end

section

-- Source: LowComplementRest

namespace LowComplement

open Finset Real Wu2008DoubleSieve MixedSixth Filter

open scoped Classical Topology

noncomputable section

theorem classical_term_nonneg {N : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/100)
    (hp : p ∈ truncatedSixthLowerPairs N δ) :
    0 ≤ wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p) * truncatedSixthLowerClassicalTheta N δ p := by
  have hs := truncatedSixthLower_prime_s_bounds (by omega) hδ.le hp
  have ha := (truncatedSixthClosure_coefficient_bounds hδ hδhi false
    (truncatedSixthLowerPrimeS N δ p)).1
  have ha' : 0 ≤ wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p) := by
    simpa only [truncatedSixthClosureCoefficient,Bool.false_eq_true,ite_false,
      truncatedSixthMass_clip_eq hs] using ha
  exact mul_nonneg ha' (truncatedSixthClosure_classical_theta_nonneg hN hδ.le hp)

theorem wedge_subset_rest {N n : ℕ} {δ : ℝ} (hN : 1 < N) (hδ : 0 ≤ δ) :
    truncatedSixthLowerWedgePairs N δ ⊆ rest N n δ := by
  intro p hp
  refine mem_sdiff.mpr ⟨(mem_filter.mp hp).1,?_⟩
  intro hl
  obtain ⟨k,hk,hpk⟩ := mem_biUnion.mp hl
  have hg := (actual_geometry hN hδ n).1 k hk
  exact disjoint_left.mp (truncatedSixthLower_box_disjoint_wedge hN hg) hp hpk

def coarsePairs (N n : ℕ) (j : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  truncatedSixthClosurePairs N (truncatedSixthClosureLo n j.1) (truncatedSixthClosureHi n j.1)
    (truncatedSixthClosureLo n j.2) (truncatedSixthClosureHi n j.2)

theorem coarse_wedge_subset {N n : ℕ} {δ : ℝ} {j : ℕ × ℕ}
    (hN : 1 < N) (hj : j ∈ truncatedSixthClosureInner false δ n) :
    coarsePairs N n j ⊆ truncatedSixthLowerWedgePairs N δ := by
  intro p hp
  have hg := truncatedSixthClosure_inner_geometry hj
  have hl : truncatedSixthLowerC δ/2 < truncatedSixthClosureLo n j.2 := (mem_filter.mp hj).2.1.2
  have hq := (mem_primeWindow.mp (mem_product.mp hp).2).2.2.1
  refine mem_filter.mpr ⟨truncatedSixthClosure_pairs_subset hN hg.1 hg.2.1 hg.2.2 hp,?_⟩
  exact (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hN) hl).trans_le hq

theorem classical_grid_le_rest {N n : ℕ} {δ : ℝ} (hN : 4 ≤ N)
    (hδ : 0 < δ) (hδhi : δ < 1/100) :
    (∑ j ∈ truncatedSixthClosureInner false δ n,
      truncatedSixthClosureWeight false δ n j *
        ∑ p ∈ coarsePairs N n j, truncatedSixthLowerClassicalTheta N δ p) ≤
      truncatedSixthLowerNormalizedMain N δ 0 (rest N n δ) := by
  have hN1 : 1 < N := by omega
  have hsub : (truncatedSixthClosureInner false δ n).biUnion (coarsePairs N n) ⊆ rest N n δ := by
    intro p hp
    obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
    exact wedge_subset_rest hN1 hδ.le (coarse_wedge_subset hN1 hj hp)
  have hd : Set.PairwiseDisjoint (truncatedSixthClosureInner false δ n : Set (ℕ × ℕ))
      (coarsePairs N n) := by
    intro i _ j _ hij
    exact truncatedSixthClosure_grid_pairs_disjoint hN1 hij
  have h1 : (∑ j ∈ truncatedSixthClosureInner false δ n,
      truncatedSixthClosureWeight false δ n j *
        ∑ p ∈ coarsePairs N n j, truncatedSixthLowerClassicalTheta N δ p) ≤
      ∑ j ∈ truncatedSixthClosureInner false δ n,
        ∑ p ∈ coarsePairs N n j,
          wuLowerCoefficient (truncatedSixthLowerPrimeS N δ p)*truncatedSixthLowerClassicalTheta N δ p := by
    apply sum_le_sum
    intro j hj
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hg := truncatedSixthClosure_inner_geometry hj
    exact mul_le_mul_of_nonneg_right (truncatedSixthClosure_classical_weight_le hN1 hδ hδhi hj hp)
      (truncatedSixthClosure_classical_theta_nonneg hN hδ.le
        (truncatedSixthClosure_pairs_subset hN1 hg.1 hg.2.1 hg.2.2 hp))
  rw [← sum_biUnion hd] at h1
  apply h1.trans
  simp only [truncatedSixthLowerNormalizedMain,mul_zero,sub_zero]
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro p hp _
  exact classical_term_nonneg hN hδ hδhi (mem_sdiff.mp hp).1

end

end LowComplement

end

section

-- Source: LowComplementLow

namespace LowComplement

open Finset Real Wu2008DoubleSieve MixedSixth Filter

open scoped Classical Topology

noncomputable section

def lowCoefficient (δ : ℝ) (n i : ℕ) : ℝ :=
  wuLowerCoefficient (truncatedSixthLowerS δ (hiX n i) (hiY n i)) +
    wuImprovementLimit false δ (truncatedSixthLowerS δ (hiX n i) (hiY n i))

theorem lowMain_eq (N n : ℕ) (δ : ℝ) :
    lowMain N n δ = ∑ i ∈ lowCells δ n, lowCoefficient δ n i *
      truncatedSixthMassPackingTheta N δ (loX n i) (hiX n i) (loY n i) (hiY n i) := by
  unfold lowMain
  rw [sum_packing]
  apply sum_congr rfl
  intro i _
  simp only [sourceS,outer,MixedSixth.inner,x,y,Nat.unpair_pair,MixedEta.theta,
    lowCoefficient,truncatedSixthMassPackingTheta,mul_sum]
  simp_rw [MixedEta.theta_swap]

theorem lowCoefficient_nonneg {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    {n i : ℕ} (hi : i ∈ lowCells δ n) : 0 ≤ lowCoefficient δ n i := by
  exact (truncatedSixthLower_effective_bounds hδ hδhi
    (truncatedSixthLower_region_bounds hδ.le (low_geometry hi).2.2.1).2.2.2).1

theorem weight_le_lowCoefficient {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    {n : ℕ} {j : ℕ × ℕ} (hj : j ∈ truncatedSixthClosureInner true δ n) :
    truncatedSixthClosureWeight true δ n j ≤ lowCoefficient δ n (Nat.pair j.1 j.2) := by
  have hg := truncatedSixthClosure_inner_geometry hj
  have hs := (truncatedSixthLower_region_bounds hδ.le hg.2.2).2.2.2
  have h := truncatedSixthClosure_inf_le
    (fun t => (truncatedSixthClosure_coefficient_bounds hδ hδhi true t).1)
    ⟨le_rfl,truncatedSixthClosure_s_order (δ := δ) (truncatedSixthClosure_corners_order n j)⟩
  change truncatedSixthClosureWeight true δ n j ≤ truncatedSixthClosureCoefficient true δ
    (truncatedSixthLowerS δ (truncatedSixthClosureHi n j.1) (truncatedSixthClosureHi n j.2)) at h
  simpa only [lowCoefficient,hiX,hiY,coarse,Nat.unpair_pair,truncatedSixthClosureCoefficient,
    ite_true,truncatedSixthMassEffective,truncatedSixthMass_clip_eq hs] using h

theorem low_sum_dominates {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100) (n : ℕ) :
    truncatedSixthClosureSum true δ n ≤
      ∑ i ∈ lowCells δ n, lowCoefficient δ n i *
        truncatedSixthMassRectangleCoefficient δ (loX n i) (hiX n i) (loY n i) (hiY n i) := by
  unfold lowCells
  rw [sum_image]
  · apply sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_right (weight_le_lowCoefficient hδ hδhi hj)
      (truncatedSixthClosure_rcoef_nonneg hj)
    simpa only [loX,hiX,loY,hiY,coarse,Nat.unpair_pair,truncatedSixthClosureRcoef] using h
  · intro a _ b _ h
    exact Nat.pairEquiv.injective h

theorem low_weighted_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthClosureSum true δ n-ε)*truncatedSixthMassScale N ≤ lowMain N n δ := by
  have hg (i : ℕ) (hi : i ∈ lowCells δ n) :
      loX n i ≤ hiX n i ∧ loY n i ≤ hiY n i ∧
      truncatedSixthLowerAlpha ≤ loX n i ∧ truncatedSixthLowerBeta ≤ loY n i ∧
      truncatedSixthLowerAdmissibleRegion δ (hiX n i) (hiY n i) :=
    ⟨(truncatedSixthClosure_lo_lt_hi n (coarse i).1).le,
      (truncatedSixthClosure_lo_lt_hi n (coarse i).2).le,low_geometry hi⟩
  have ha := truncatedSixthMass_family_theta_sharp hε (lowCells δ n)
    (loX n) (hiX n) (loY n) (hiY n) (lowCoefficient δ n) hg
    (fun _ hi => lowCoefficient_nonneg hδ hδhi hi)
  filter_upwards [ha,eventually_ge_atTop (4:ℕ)] with N hN hN4
  rw [lowMain_eq]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right (low_sum_dominates hδ hδhi n) ε)
    (truncatedSixthClosure_scale_nonneg hN4)).trans hN

end

end LowComplement

end

section

-- Source: HighIncrementIntegral

namespace HighIncrement

open Finset Set Real MeasureTheory Wu2008DoubleSieve MixedSixth MixedPayment

open scoped Classical Topology

noncomputable section

theorem kernel_cell_bound {δ : ℝ} (hδ : 0 ≤ δ) {n i : ℕ}
    (hi : i ∈ highCells δ n) (hm : 2*mesh n ≤ truncatedSixthLowerAlpha)
    {v : ℝ × ℝ} (hv : v ∈ truncatedSixthClosureCell n (coarse i)) :
    HighConsumer.highGainKernel v ≤
      (gainWeight δ n i/(truncatedSixthLowerC δ-loX n i-loY n i))*(v.1⁻¹*v.2⁻¹) := by
  have hg := high_geometry hi
  have hb : (loX n i ≤ v.1 ∧ v.1 < hiX n i) ∧ (loY n i ≤ v.2 ∧ v.2 < hiY n i) := hv
  have hx := truncatedSixthLower_parameters.1.trans_le (hg.1.trans hb.1.1)
  have hy : 0 < v.2 := lt_of_lt_of_le (by norm_num) (hg.2.1.trans hb.2.1)
  have hxy := mul_pos hx hy
  have hD : 0 < truncatedSixthLowerC δ-loX n i-loY n i := by
    have ha := truncatedSixthLower_parameters.1
    linarith [hg.2.2.2.2.2.2,(widths n i).1,(widths n i).2,mesh_pos n]
  by_cases hmem : v ∈ Wu08G6High.highDomain
  · rw [HighConsumer.highGainKernel,indicator_of_mem hmem]
    have hu := (Wu08G6High.high_iff v.1 v.2).mp hmem
    have hzlo : 2*truncatedSixthLowerAlpha ≤ (1:ℝ)/2-v.1-v.2 := by
      change 2*QuarterTrim.alpha ≤ _
      linarith [hu.2.2]
    have hz : 0 < (1:ℝ)/2-v.1-v.2 := by linarith [truncatedSixthLower_parameters.1]
    have hsu : source δ n i ≤ QuarterTrim.u v.1 v.2 := by
      unfold source truncatedSixthLowerS QuarterTrim.u
      change (truncatedSixthLowerC δ-hiX n i-hiY n i)/truncatedSixthLowerAlpha ≤
        (1/2-v.1-v.2)/truncatedSixthLowerAlpha
      apply div_le_div_of_nonneg_right _ truncatedSixthLower_parameters.1.le
      unfold truncatedSixthLowerC
      linarith [hb.1.2,hb.2.2]
    have hc := HighConsumer.correction_antitone (by linarith [(source_bounds hδ hi).1]) hsu
    have hc0 := (reserve_pos.trans_le (reserve_le hδ hi)).le
    have hd : truncatedSixthLowerC δ-loX n i-loY n i ≤ (3/2)*((1:ℝ)/2-v.1-v.2) := by
      unfold truncatedSixthLowerC
      linarith [(widths n i).1,(widths n i).2,hb.1.2,hb.2.2]
    have hcd : PositiveH.lowerCorrection (source δ n i)*
        (truncatedSixthLowerC δ-loX n i-loY n i) ≤ gainWeight δ n i*((1:ℝ)/2-v.1-v.2) := by
      have h := mul_le_mul_of_nonneg_left hd hc0
      unfold gainWeight
      nlinarith only [h]
    calc
      PositiveH.lowerCorrection (QuarterTrim.u v.1 v.2)/(v.1*v.2*(1/2-v.1-v.2)) ≤
          PositiveH.lowerCorrection (source δ n i)/(v.1*v.2*(1/2-v.1-v.2)) :=
        div_le_div_of_nonneg_right hc (mul_pos hxy hz).le
      _ ≤ gainWeight δ n i/((truncatedSixthLowerC δ-loX n i-loY n i)*(v.1*v.2)) := by
        apply (div_le_div_iff₀ (mul_pos hxy hz) (mul_pos hD hxy)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hcd hxy.le]
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · rw [HighConsumer.highGainKernel,indicator_of_notMem hmem]
    exact mul_nonneg (div_nonneg (gainWeight_pos hδ hi).le hD.le) (mul_nonneg (inv_nonneg.mpr hx.le) (inv_nonneg.mpr hy.le))

theorem cell_reciprocal_integral {δ : ℝ} {n i : ℕ} (hi : i ∈ highCells δ n) :
    (∫ v in truncatedSixthClosureCell n (coarse i), v.1⁻¹*v.2⁻¹) =
      log (hiX n i/loX n i)*log (hiY n i/loY n i) := by
  have hg := high_geometry hi
  have hx := truncatedSixthLower_parameters.1.trans_le hg.1
  have hy : 0 < loY n i := lt_of_lt_of_le (by norm_num) hg.2.1
  have hxy (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      (∫ x in Ico a b, x⁻¹) = log (b/a) := by
    rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
    apply integral_inv
    rw [uIcc_of_le hab]
    exact fun h => (not_le_of_gt ha) h.1
  change (∫ v in Ico (loX n i) (hiX n i) ×ˢ Ico (loY n i) (hiY n i), v.1⁻¹*v.2⁻¹) = _
  rw [MeasureTheory.Measure.volume_eq_prod, setIntegral_prod_mul]
  exact congrArg₂ (fun x y : ℝ => x*y)
    (hxy (loX n i) (hiX n i) hx (truncatedSixthClosure_lo_lt_hi n (coarse i).1).le)
    (hxy (loY n i) (hiY n i) hy (truncatedSixthClosure_lo_lt_hi n (coarse i).2).le)

theorem cell_reciprocal_integrable {δ : ℝ} {n i : ℕ} (hi : i ∈ highCells δ n) :
    IntegrableOn (fun v : ℝ × ℝ => v.1⁻¹*v.2⁻¹) (truncatedSixthClosureCell n (coarse i)) := by
  have hg := high_geometry hi
  have hx := truncatedSixthLower_parameters.1.trans_le hg.1
  have hy : 0 < loY n i := lt_of_lt_of_le (by norm_num) hg.2.1
  have hc : ContinuousOn (fun v : ℝ × ℝ => v.1⁻¹*v.2⁻¹)
      (Icc (loX n i) (hiX n i) ×ˢ Icc (loY n i) (hiY n i)) := by
    apply ContinuousOn.mul
    · exact continuous_fst.continuousOn.inv₀ (fun v hv => (hx.trans_le hv.1.1).ne')
    · exact continuous_snd.continuousOn.inv₀ (fun v hv => (hy.trans_le hv.2.1).ne')
  exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (fun _ hv => ⟨⟨hv.1.1,hv.1.2.le⟩,⟨hv.2.1,hv.2.2.le⟩⟩)

theorem cell_gain_integral {δ : ℝ} (hδ : 0 ≤ δ) {n i : ℕ}
    (hi : i ∈ highCells δ n) (hm : 2*mesh n ≤ truncatedSixthLowerAlpha) :
    4*(∫ v in truncatedSixthClosureCell n (coarse i), HighConsumer.highGainKernel v) ≤
      gainWeight δ n i*truncatedSixthMassRectangleCoefficient δ (loX n i) (hiX n i) (loY n i) (hiY n i) := by
  have h := setIntegral_mono_on HighConsumer.highGain_integrable.integrableOn
    ((cell_reciprocal_integrable hi).const_mul (gainWeight δ n i/(truncatedSixthLowerC δ-loX n i-loY n i)))
    (truncatedSixthClosure_cell_measurable n (coarse i)) (fun _ hv => kernel_cell_bound hδ hi hm hv)
  rw [integral_const_mul,cell_reciprocal_integral hi] at h
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 4 by norm_num)
  calc
    _ ≤ 4*((gainWeight δ n i/(truncatedSixthLowerC δ-loX n i-loY n i))*
        (log (hiX n i/loX n i)*log (hiY n i/loY n i))) := hh
    _ = _ := by unfold truncatedSixthMassRectangleCoefficient; ring

theorem cover_gain_le {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (hm : 2*mesh n ≤ truncatedSixthLowerAlpha) :
    4*(∫ v, (highCover δ n).indicator HighConsumer.highGainKernel v) ≤ gainScalar δ n := by
  rw [integral_indicator (highCover_measurable δ n)]
  have hd : (highCells δ n : Set ℕ).PairwiseDisjoint
      (fun i => truncatedSixthClosureCell n (coarse i)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    exact hij (Nat.pairEquiv.symm.injective (truncatedSixthClosure_cell_unique hvi hvj))
  rw [highCover,integral_biUnion_finset _
    (fun i _ => truncatedSixthClosure_cell_measurable n (coarse i)) hd
    (fun _ _ => HighConsumer.highGain_integrable.integrableOn),mul_sum]
  exact sum_le_sum (fun i hi => cell_gain_integral hδ hi hm)

end

end HighIncrement

end

section

-- Source: LowComplementNormalize

namespace LowComplement

open Finset Real Wu2008DoubleSieve MixedSixth Filter

open scoped Classical Topology

noncomputable section

theorem rest_weighted_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthClosureSum false δ n-ε)*truncatedSixthMassScale N ≤
        truncatedSixthLowerNormalizedMain N δ 0 (rest N n δ) := by
  let W := ∑ j ∈ truncatedSixthClosureInner false δ n, truncatedSixthClosureWeight false δ n j
  have hW : 0 ≤ W := sum_nonneg (fun j _ => (truncatedSixthClosure_weight_bounds hδ hδhi false n j).1)
  let e := ε/(W+1)
  have he : 0 < e := div_pos hε (by linarith)
  have herr : e*W ≤ ε := by
    change ε/(W+1)*W ≤ ε
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < W+1 by linarith)).mpr
    nlinarith only [hε]
  have hall : ∀ᶠ N : ℕ in atTop, ∀ j ∈ truncatedSixthClosureInner false δ n,
      (truncatedSixthClosureRcoef δ n j-e)*truncatedSixthMassScale N ≤
        ∑ p ∈ coarsePairs N n j, truncatedSixthLowerClassicalTheta N δ p := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hg := truncatedSixthClosure_inner_geometry hj
    exact truncatedSixthClosure_classical_theta_sharp
      (truncatedSixthClosure_lo_lt_hi n j.1).le (truncatedSixthClosure_lo_lt_hi n j.2).le
      hg.1 hg.2.1 hg.2.2 he
  filter_upwards [hall,eventually_ge_atTop (4:ℕ)] with N hN hN4
  have hs := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hN j hj)
    (truncatedSixthClosure_weight_bounds hδ hδhi false n j).1)
  have heq : (∑ j ∈ truncatedSixthClosureInner false δ n,
      truncatedSixthClosureWeight false δ n j *
        ((truncatedSixthClosureRcoef δ n j-e)*truncatedSixthMassScale N)) =
      (truncatedSixthClosureSum false δ n-e*W)*truncatedSixthMassScale N := by
    unfold truncatedSixthClosureSum W
    simp only [sub_mul,mul_sub,← mul_assoc]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul]
    ring
  rw [heq] at hs
  exact (mul_le_mul_of_nonneg_right (by linarith only [herr])
    (truncatedSixthClosure_scale_nonneg hN4)).trans (hs.trans (classical_grid_le_rest hN4 hδ hδhi))

theorem B_grid_lower {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    (hε : 0 < ε) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (truncatedSixthClosureSum false δ n+truncatedSixthClosureSum true δ n-ε)*
        truncatedSixthMassScale N ≤ B N n δ := by
  filter_upwards [rest_weighted_lower hδ hδhi (half_pos hε) n,
    low_weighted_lower hδ hδhi (half_pos hε) n,eventually_ge_atTop (4:ℕ)] with N hr hl hN
  rw [B_eq_rest_low (by omega) hδ.le]
  linarith only [hr,hl]

theorem sum_eventually_sufficient {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, truncatedSixthLowerFdelta δ+truncatedSixthLowerHadmdelta δ-ε <
      truncatedSixthClosureSum false δ n+truncatedSixthClosureSum true δ n := by
  have hlim := ((truncatedSixthClosure_integral_tendsto hδ hδhi false).const_mul 4).add
    ((truncatedSixthClosure_integral_tendsto hδ hδhi true).const_mul 4)
  have hid : 4*(∫ v : ℝ × ℝ, truncatedSixthClosureKernel false δ v) +
      4*(∫ v : ℝ × ℝ, truncatedSixthClosureKernel true δ v) =
      truncatedSixthLowerFdelta δ+truncatedSixthLowerHadmdelta δ := by
    simp only [truncatedSixthClosure_kernel_eq hδ.le,Bool.false_eq_true,ite_false,ite_true]
    exact (truncatedSixthMass_literal_disjoint_integral hδ hδhi).symm
  rw [hid] at hlim
  filter_upwards [hlim.eventually_const_lt (sub_lt_self _ hε)] with n hn
  apply hn.trans_le
  apply add_le_add
  all_goals
    rw [truncatedSixthClosure_step_integral,mul_sum]
    exact sum_le_sum (fun j hj => truncatedSixthClosure_density_mass_le hδ hδhi hj)

theorem B_delta_normalization {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/100)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (truncatedSixthLowerFdelta δ+truncatedSixthLowerHadmdelta δ-ε)*
        truncatedSixthMassScale N ≤ B N n δ := by
  filter_upwards [sum_eventually_sufficient hδ hδhi (half_pos hε)] with n hn
  filter_upwards [B_grid_lower hδ hδhi (half_pos hε) n,eventually_ge_atTop (4:ℕ)] with N hN hN4
  exact (mul_le_mul_of_nonneg_right (by linarith only [hn])
    (truncatedSixthClosure_scale_nonneg hN4)).trans hN

end

end LowComplement

end

section

-- Source: LowComplementCinf

namespace LowComplement

open Real Wu2008DoubleSieve Filter

open DirectFiniteF6 ActualNineFeedback QuarterTrim

open scoped Classical Topology

noncomputable section

theorem Cinf_Hadm_payment {ε : ℝ} (hε : 0 < ε) :
    ∃ d0 : ℝ, 0 < d0 ∧ d0 ≤ 1/100 ∧ ∀ δ : ℝ, 0 < δ → δ < d0 →
      FeedbackLimit.Cinf-ε ≤ truncatedSixthLowerHadmdelta δ := by
  obtain ⟨k,hk⟩ := (FeedbackLimit.C_tendsto.eventually_const_lt
    (show FeedbackLimit.Cinf-ε/3 < FeedbackLimit.Cinf by linarith)).exists
  let L := loss (transferredLower k)
  have hL : 0 ≤ L := loss_nonneg _
  let t : ℝ := min (1/1000) (ε/(3*(L+1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht' : t ≤ 1/1000 := min_le_left _ _
  have htp : t ≤ ε/(3*(L+1)) := min_le_right _ _
  have hpayt : L*t < ε/3 := by
    have h := (le_div_iff₀ (show 0 < 3*(L+1) by positivity)).mp htp
    nlinarith only [h,ht]
  let d0 : ℝ := min (1/100) (min (t/2) (marginRadius (E k) (ε/3)))
  have hd0 : 0 < d0 := lt_min (by norm_num) (lt_min (half_pos ht)
    (marginRadius_pos (E_nonneg k) (by positivity)))
  refine ⟨d0,hd0,min_le_left _ _,?_⟩
  intro δ hδ hδ0
  have hδt : δ ≤ t/2 := hδ0.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr : δ < marginRadius (E k) (ε/3) :=
    hδ0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpayd := deltaLoss_mul_lt_margin (E_nonneg k) (show 0 < ε/3 by positivity) hδ hδr
  have hp := finite_Gamma_payment ht ht' hδ hδt k
  change C k-L*t-deltaLoss δ*E k ≤ _ at hp
  linarith only [hk,hpayt,hpayd,hp]

theorem B_normalization {ε : ℝ} (hε : 0 < ε) :
    ∃ d0 : ℝ, 0 < d0 ∧ d0 ≤ 1/100 ∧ ∀ δ : ℝ, 0 < δ → δ < d0 →
      ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        (truncatedSixthLowerF6lin+FeedbackLimit.Cinf-ε)*truncatedSixthMassScale N ≤ B N n δ := by
  obtain ⟨a,ha,hahi,hFa⟩ := truncatedSixthZeroDelta_Fdelta_close (show 0 < ε/3 by positivity)
  obtain ⟨b,hb,_,hHb⟩ := Cinf_Hadm_payment (show 0 < ε/3 by positivity)
  refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans hahi,?_⟩
  intro δ hδ hδ0
  have hδa := hδ0.trans_le (min_le_left a b)
  have hδb := hδ0.trans_le (min_le_right a b)
  have hF := (abs_lt.mp (hFa δ hδ hδa)).1
  have hH := hHb δ hδ hδb
  filter_upwards [B_delta_normalization hδ (hδa.trans_le hahi) (show 0 < ε/3 by positivity)] with n hn
  filter_upwards [hn,eventually_ge_atTop (4:ℕ)] with N hN hN4
  exact (mul_le_mul_of_nonneg_right (by linarith only [hF,hH])
    (truncatedSixthClosure_scale_nonneg hN4)).trans hN

end

end LowComplement

end

section

-- Source: HighIncrementTerminal

namespace HighIncrement

open Finset Set Real MeasureTheory Wu2008DoubleSieve MixedSixth MixedPayment Filter

open scoped Classical Topology

noncomputable section

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1:ℝ)/(n+1:ℕ)) atTop (𝓝 (0:ℝ))
  simpa only [Nat.cast_add,Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))

theorem mesh_eventually : ∀ᶠ n : ℕ in atTop,
    2*mesh n ≤ truncatedSixthLowerAlpha ∧
    2*mesh n/truncatedSixthLowerAlpha ≤ reserve/2 := by
  have ht1 : Tendsto (fun n => 2*mesh n) atTop (𝓝 0) := by
    simpa only [mul_zero] using mesh_tendsto.const_mul 2
  have ht2 : Tendsto (fun n => 2*mesh n/truncatedSixthLowerAlpha) atTop (𝓝 0) := by
    simpa only [zero_div] using ht1.div_const truncatedSixthLowerAlpha
  have h1 := ht1.eventually_lt_const truncatedSixthLower_parameters.1
  have h2 := ht2.eventually_lt_const (half_pos reserve_pos)
  filter_upwards [h1,h2] with n hn1 hn2
  exact ⟨hn1.le,hn2.le⟩

theorem highGain_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ d →
      ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ᶠ N : ℕ in atTop,
        (HighConsumer.highGain-ε)*truncatedSixthMassScale N ≤ E N n δ := by
  obtain ⟨d,hd,hdelta⟩ := MixedRecovery.original_highGain_small_delta (show 0 < ε/3 by linarith)
  refine ⟨d/2,half_pos hd,?_⟩
  intro δ hδ hdδ
  have hdlt : δ < d := by linarith
  have hbase := hdelta δ hδ hdlt
  have hcells := (MixedRecovery.original_highGain_cells δ).eventually_const_lt
    (show HighConsumer.highGain-2*(ε/3) <
      4*∫ v, (highRegion δ).indicator HighConsumer.highGainKernel v by linarith)
  have htail : ∀ᶠ n : ℕ in atTop,
      HighConsumer.highGain-2*(ε/3) < gainScalar δ n ∧
      2*mesh n/truncatedSixthLowerAlpha ≤ reserve/2 := by
    filter_upwards [hcells,mesh_eventually] with n hn hm
    exact ⟨hn.trans_le (cover_gain_le hδ n hm.1),hm.2⟩
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp htail
  refine ⟨n0,?_⟩
  intro n hn
  obtain ⟨hg,hm⟩ := hn0 n hn
  filter_upwards [gainScalar_lower hδ (show 0 < ε/3 by linarith) n hm,
    eventually_ge_atTop (4:ℕ)] with N hN hN4
  exact (mul_le_mul_of_nonneg_right (by linarith only [hg])
    (truncatedSixthClosure_scale_nonneg hN4)).trans hN

theorem actual_highGain_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ d →
      ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ᶠ N : ℕ in atTop,
        (HighConsumer.highGain-ε)*truncatedSixthMassScale N ≤
          MixedEta.highMain N n δ - truncatedSixthLowerNormalizedMain N δ 0
            (MixedEta.selected N n (MixedSixth.highCells δ n)) :=
  highGain_lower hε

end

end HighIncrement

end

section

-- Source: LowComplementConsumer

namespace LowComplement

open Real Wu2008DoubleSieve Filter

open scoped Classical Topology

noncomputable section

theorem uniform_eta_payment_capped {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      ∀ δ : ℝ, 0 ≤ δ → ∀ n : ℕ,
        MixedSixth.main N n δ 0-ε*truncatedSixthMassScale N ≤ MixedSixth.main N n δ η := by
  let c : ℝ := 15*MixedEta.etaConstant
  have hc : 0 < c := mul_pos (by norm_num) MixedEta.etaConstant_pos
  let e : ℝ := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  let η : ℝ := e/(c+1)
  have hη : 0 < η := div_pos he (by linarith)
  have hη1 : η ≤ 1 := by
    apply (div_le_one (show 0 < c+1 by linarith)).mpr
    exact (min_le_right ε 1).trans (by linarith)
  have hpay : 15*η*MixedEta.etaConstant ≤ ε := by
    have heq : 15*η*MixedEta.etaConstant=e*c/(c+1) := by dsimp [η,c]; ring
    rw [heq]
    apply le_trans _ (min_le_left ε 1)
    apply (div_le_iff₀ (show 0 < c+1 by linarith)).mpr
    nlinarith only [he]
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^truncatedSixthLowerAlpha) atTop atTop :=
    (tendsto_rpow_atTop truncatedSixthLower_parameters.1).comp tendsto_natCast_atTop_atTop
  refine ⟨η,hη,hη1,?_⟩
  filter_upwards [MixedEta.total_classical_upper,eventually_ge_atTop (4:ℕ),
    ht.eventually_ge_atTop (3:ℝ)] with N hmass hN hlarge
  intro δ hδ n
  have ha := MixedEta.actual_main_eta_lower hN hδ hη.le hlarge n
  have hm := mul_le_mul_of_nonneg_left (hmass δ hδ) (show 0 ≤ 15*η by positivity)
  have hp := mul_le_mul_of_nonneg_right hpay (truncatedSixthClosure_scale_nonneg hN)
  nlinarith only [ha,hm,hp]

end

end LowComplement

end

section

-- Source: W14PaymentV2

noncomputable section

open Real Wu2008DoubleSieve

open SharpMassBalance FifthLogTotalMagnitude

namespace WuTarget.W14

def secondLower : ℝ := 8*lo (103/25)

def fifthQuadratic : ℝ := 2*f0/a+4*slope*b/a^2

def fifthLinear : ℝ := 4*slope*(b-a)/a^2

def fifthLower : ℝ := fifthQuadratic*dLower^2-fifthLinear*dUpper

def block : ℝ := Wu08TerminalAlignment.secondMain+Wu08TerminalAlignment.fifthMain+
  8*PositiveSecondPayment.secondGain+PositiveCoreResume.fifthGain

def exactLower : ℝ := secondLower+fifthLower+
  8*PositiveSecondPayment.secondGain+fifthGainLower

theorem second_lower_with_recurrence :
    secondLower+8*Wu08OriginalFirstSteps.C (103/25) ≤ Wu08TerminalAlignment.secondMain := by
  have h := (endpoint_logs (by norm_num : (3 : ℝ) ≤ 103/25)).1
  norm_num only [show (103/25 : ℝ)-1=78/25 by norm_num] at h
  rw [Wu08TerminalAlignment.second_exact]
  unfold secondLower
  linarith only [h]

theorem fifth_payment_signs :
    0 ≤ fifthQuadratic ∧ 0 ≤ fifthLinear ∧ 0 ≤ dLower := by
  norm_num [fifthQuadratic, fifthLinear, f0, FifthLogTotalMagnitude.slope, lo, dLower,
    FifthClassicalShape.q, SharpLogRecurrence.lowerLog, s0, a, b,
    truncatedSixthLowerAlpha, truncatedSixthLowerBeta]

theorem fifth_lower : fifthLower ≤ Wu08TerminalAlignment.fifthMain := by
  have hl := log_ratio_bounds
  have hs := fifth_payment_signs
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.2.2 hl.1 2) hs.1
  have hn := mul_le_mul_of_nonneg_left hl.2 hs.2.1
  have he : endpoint (f0/a) (slope/a^2) =
      fifthQuadratic*(log b-log a)^2-fifthLinear*(log b-log a) := by
    unfold endpoint fifthQuadratic fifthLinear
    ring
  have hi := integral_bounds.1
  rw [he] at hi
  have hd := FifthActualIntegralRecovery.integral_distance.1
  unfold fifthLower Wu08TerminalAlignment.fifthMain
  linarith only [hp, hn, hi, hd]

theorem block_lower_retained :
    secondLower+fifthLower+8*PositiveSecondPayment.secondGain+
      PositiveCoreResume.fifthGain+8*Wu08OriginalFirstSteps.C (103/25) ≤ block := by
  unfold block
  linarith only [second_lower_with_recurrence, fifth_lower]

theorem second_lower_exact : secondLower = 2397094349/263424000 := by
  norm_num [secondLower, lo, SharpLogRecurrence.lowerLog]

theorem fifth_lower_exact : fifthLower =
    434461939561019874125799419294056644337159802853296197124/
      268438702578293960879080582261444586162642656112408018625 := by
  norm_num [fifthLower, fifthQuadratic, fifthLinear, f0, FifthLogTotalMagnitude.slope,
    lo, dLower, dUpper, FifthClassicalShape.q, JointLogTotalComparison.V,
    SharpLogRecurrence.lowerLog, SharpLogRecurrence.upperLog, s0, a, b,
    truncatedSixthLowerAlpha, truncatedSixthLowerBeta]

theorem second_gain_exact : 8*PositiveSecondPayment.secondGain = 12167/41015625 := by
  norm_num [PositiveSecondPayment.secondGain]

theorem exact_lower_value : exactLower =
    122180445556278729807321768301500737169323609401420476174742971323611/
      11398981066284674754769277845149982906810457749157294102892000000000 := by
  rw [exactLower, second_lower_exact, fifth_lower_exact, second_gain_exact,
    fifth_gain_lower_exact]
  norm_num

theorem exact_lower_gt : (535927/50000 : ℝ) < exactLower := by
  rw [exact_lower_value]
  norm_num

end WuTarget.W14

end

end

section

-- Source: W14Consumer

noncomputable section

open Real Wu2008DoubleSieve Wu08TerminalAlignment

namespace WuTarget.W14

def remainder : ℝ :=
  3*firstMain-thirdMain-fourthMain+sixthMain-
    2*seventhMain-eighthMain-ninthMain-
    Wu08OriginalFourWeights.original10-Wu08OriginalFourWeights.original11+
    FeedbackLimit.Cinf+4*Phase20.rawPsi+4*Phase18.g18

def paidCoefficient : ℝ := (remainder+535927/50000)/4

end WuTarget.W14

end

end

section

-- Source: Wu04BypassRound6

namespace Wu04Bypass

open scoped BigOperators

theorem round6 (i : Fin 9) : v7 i ≤ v0 i + ∑ k : Fin 9, M i k * v6 k := by
  fin_cases i <;> norm_num [v0, v6, v7, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound1

namespace Wu04Bypass

open scoped BigOperators

theorem round1 (i : Fin 9) : v2 i ≤ v0 i + ∑ k : Fin 9, M i k * v1 k := by
  fin_cases i <;> norm_num [v0, v1, v2, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound5

namespace Wu04Bypass

open scoped BigOperators

theorem round5 (i : Fin 9) : v6 i ≤ v0 i + ∑ k : Fin 9, M i k * v5 k := by
  fin_cases i <;> norm_num [v0, v5, v6, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow5

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row5 (k : Fin 9) : M ⟨5, by decide⟩ k ≤ elementaryMatrix ⟨5, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow2

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row2 (k : Fin 9) : M ⟨2, by decide⟩ k ≤ elementaryMatrix ⟨2, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow1

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row1 (k : Fin 9) : M 1 k ≤ elementaryMatrix 1 k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow0

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row0 (k : Fin 9) : M 0 k ≤ elementaryMatrix 0 k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow4

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row4 (k : Fin 9) : M ⟨4, by decide⟩ k ≤ elementaryMatrix ⟨4, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound3

namespace Wu04Bypass

open scoped BigOperators

theorem round3 (i : Fin 9) : v4 i ≤ v0 i + ∑ k : Fin 9, M i k * v3 k := by
  fin_cases i <;> norm_num [v0, v3, v4, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow8

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row8 (k : Fin 9) : M ⟨8, by decide⟩ k ≤ elementaryMatrix ⟨8, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound2

namespace Wu04Bypass

open scoped BigOperators

theorem round2 (i : Fin 9) : v3 i ≤ v0 i + ∑ k : Fin 9, M i k * v2 k := by
  fin_cases i <;> norm_num [v0, v2, v3, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound0

namespace Wu04Bypass

open scoped BigOperators

theorem round0 (i : Fin 9) : v1 i ≤ v0 i + ∑ k : Fin 9, M i k * v0 k := by
  fin_cases i <;> norm_num [v0, v0, v1, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassActual

noncomputable section

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve

open scoped BigOperators

theorem M_le_actual (i k : Fin 9) : M i k ≤ feedbackMatrix i k := by
  fin_cases i
  · exact (matrix_row0 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row1 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row2 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row3 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row4 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row5 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row6 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row7 k).trans (elementaryMatrix_le _ k)
  · exact (matrix_row8 k).trans (elementaryMatrix_le _ k)

theorem paid_update {δ : ℝ}
    (hs : ∀ i, NineFeedbackStrength.publication i +
      matrixApply feedbackMatrix (actualNine δ) i ≤ actualNine δ i)
    {x y : Fin 9 → ℝ} (hx : ∀ k, x k ≤ actualNine δ k)
    (hn : ∀ k, 0 ≤ x k) (hy : ∀ i, y i ≤ v0 i + ∑ k : Fin 9, M i k * x k) :
    ∀ i, y i ≤ actualNine δ i := by
  intro i
  have hm : (∑ k : Fin 9, M i k * x k) ≤ matrixApply feedbackMatrix x i :=
    Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (M_le_actual i k) (hn k))
  have ha := matrixApply_mono feedbackMatrix_nonneg hx i
  have hh := hs i
  rw [← v0_eq_publication] at hh
  linarith only [hy i, hm, ha, hh]

theorem new_nine_actual : ∃ d : ℝ, 0 < d ∧ d ≤ 1/10 ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ i : Fin 9, v8 i ≤ actualNine δ i := by
  obtain ⟨d, hd, hcap, hs⟩ := NineFeedbackStrength.actual_same_delta
  refine ⟨d, hd, hcap, ?_⟩
  intro δ hδ hr
  have hh := hs δ hδ hr
  have hn := actualNine_nonneg hδ (hr.trans hcap)
  have h0 : ∀ i, v0 i ≤ actualNine δ i := by
    rw [v0_eq_publication]
    intro i
    exact (le_add_of_nonneg_right
      (matrixApply_nonneg feedbackMatrix_nonneg hn i)).trans (hh i)
  have h1 := paid_update hh h0 v0_nonneg round0
  have h2 := paid_update hh h1 v1_nonneg round1
  have h3 := paid_update hh h2 v2_nonneg round2
  have h4 := paid_update hh h3 v3_nonneg round3
  have h5 := paid_update hh h4 v4_nonneg round4
  have h6 := paid_update hh h5 v5_nonneg round5
  have h7 := paid_update hh h6 v6_nonneg round6
  have h8 := paid_update hh h7 v7_nonneg round7
  exact h8

end Wu04Bypass

end

end

section

-- Source: W01WeightedGain

noncomputable section

namespace WuTarget.W01

open Set MeasureTheory Wu2008DoubleSieve QuarterTrim

open ActualNineFeedback NodeExtension DirectFiniteF6

open scoped Classical

def lowGain (x : Fin 9 → ℝ) : ℝ := Gamma (matrixApply transferMatrix x) 0

theorem transferred_actual {x : Fin 9 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) (hx : ∀ i, x i ≤ actualNine δ i)
    (j : Fin 21) :
    matrixApply transferMatrix x j ≤ wuImprovementLimit false δ (rNode (j.val+1)) :=
  (matrixApply_mono transferMatrix_nonneg hx j).trans (actual_twentyone_matrix hδ hδhi j)

theorem profile_lower_of_nodes {w : Fin 21 → ℝ} {δ t x y : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/1000) (hδ : 0 < δ) (hδt : δ ≤ t/2)
    (hw : ∀ j, w j ≤ wuImprovementLimit false δ (rNode (j.val+1)))
    (hv : (x,y) ∈ StaircaseShrink.domain t) :
    profile w (u x y) ≤ wuImprovementLimit false δ (truncatedSixthLowerS δ x y) := by
  have hm : AntitoneOn (wuImprovementLimit false δ) (Icc 2 (41/10)) := by
    apply (wuImprovementLimit_lower_antitone hδ (by linarith)).mono
    intro s hs
    exact ⟨hs.1, by linarith [hs.2]⟩
  have hb := StaircaseShrink.source_budgets ht hδ hδt hv
  have hsu := hb.2.2.2.2.2.2.2
  have hs : StaircaseShrink.shiftedU δ x y ∈ Icc 2 (41/10) :=
    ⟨hb.2.2.2.2.2.2.1, hsu.trans (StaircaseShrink.original_u_upper hv)⟩
  change profile w (u x y) ≤ wuImprovementLimit false δ (StaircaseShrink.shiftedU δ x y)
  apply StaircaseShrink.eval_le_of_nodes (rows w) _ hm ?_ hs hsu
    (wuImprovementLimit_nonneg false hδ (by linarith)
      (by linarith [hs.1]) (by linarith [hs.2]))
  intro r hr
  refine ⟨row_endpoint w hr, ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
  change w j ≤ wuImprovementLimit false δ (originalRow j).2.1
  rw [originalRow_node]
  exact hw j

theorem uniform_le_actual_of_nodes {w : Fin 21 → ℝ} {δ t : ℝ}
    (hn : ∀ j, 0 ≤ w j) (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hδ : 0 < δ) (hδt : δ ≤ t/2)
    (hw : ∀ j, w j ≤ wuImprovementLimit false δ (rNode (j.val+1)))
    (v : ℝ × ℝ) :
    uniform w t v ≤ truncatedSixthMassHKernel δ v := by
  by_cases hv : v ∈ StaircaseShrink.domain t
  · have hvt : truncatedSixthLowerAdmissibleRegion t v.1 v.2 := by
      have he := congrArg (fun S : Set (ℝ × ℝ) => v ∈ S) (StaircaseActual.domain_eq ht.le)
      exact he.mp hv
    have hvd := StaircaseActual.region_mono (show δ ≤ t by linarith) hvt
    rw [uniform, ite_eq_left hv, truncatedSixthMassHKernel, ite_eq_left hvd]
    have hb := truncatedSixthLower_region_bounds hδ.le hvd.1
    have hz : v.1*v.2*(truncatedSixthLowerC δ-v.1-v.2) ≤ v.1*v.2*(1/2-v.1-v.2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.1.le hb.2.1.le)
      unfold truncatedSixthLowerC
      linarith
    have hp := profile_nonneg hn (u v.1 v.2)
    have hl := profile_lower_of_nodes ht ht' hδ hδt hw hv
    exact div_le_div₀ (hp.trans hl) hl (StaircaseActual.denominator_pos hδ.le hvd) hz
  · rw [uniform, ite_eq_right hv]
    exact (truncatedSixthMass_kernels_bounds hδ (by linarith) v).2.1

theorem Gamma_payment_of_nodes {w : Fin 21 → ℝ} {δ t : ℝ}
    (hn : ∀ j, 0 ≤ w j) (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hδ : 0 < δ) (hδt : δ ≤ t/2)
    (hw : ∀ j, w j ≤ wuImprovementLimit false δ (rNode (j.val+1))) :
    Gamma w t ≤ truncatedSixthLowerHadmdelta δ := by
  rw [Gamma, (truncatedSixthMass_literal_integrals hδ (by linarith)).2]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (uniform_integrable _ ht.le)
      (truncatedSixthMass_kernels_integrable hδ (by linarith)).2
      (uniform_le_actual_of_nodes hn ht ht' hδ hδt hw)) (by norm_num)

theorem lowGain_trim_payment {x : Fin 9 → ℝ} {δ t : ℝ}
    (hn : ∀ i, 0 ≤ x i) (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hδ : 0 < δ) (hδt : δ ≤ t/2) (hx : ∀ i, x i ≤ actualNine δ i) :
    lowGain x-loss (matrixApply transferMatrix x)*t ≤ truncatedSixthLowerHadmdelta δ := by
  have hw := matrixApply_nonneg transferMatrix_nonneg hn
  have hl := (Gamma_loss hw ht.le ht').2
  have hp := Gamma_payment_of_nodes hw ht ht' hδ hδt
    (transferred_actual hδ (by linarith) hx)
  dsimp [lowGain]
  linarith only [hl, hp]

set_option maxHeartbeats 2000000 in

theorem lowGain_Hadm_payment {x : Fin 9 → ℝ} {d0 ε : ℝ}
    (hn : ∀ i, 0 ≤ x i) (hd0 : 0 < d0)
    (hx : ∀ δ : ℝ, 0 < δ → δ ≤ d0 → ∀ i, x i ≤ actualNine δ i)
    (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ d0 ∧ d ≤ 1/100 ∧
      ∀ δ : ℝ, 0 < δ → δ < d →
        lowGain x-ε ≤ truncatedSixthLowerHadmdelta δ := by
  let L := loss (matrixApply transferMatrix x)
  have hL : 0 ≤ L := loss_nonneg _
  let t : ℝ := min (1/1000) (ε/(L+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht' : t ≤ 1/1000 := min_le_left _ _
  have hpay : L*t < ε := by
    have h := (le_div_iff₀ (show 0 < L+1 by linarith)).mp
      (show t ≤ ε/(L+1) from min_le_right _ _)
    nlinarith only [h, ht]
  refine ⟨min d0 (min (1/100) (t/2)),
    lt_min hd0 (lt_min (by norm_num) (half_pos ht)), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro δ hδ hδd
  have hδ0 : δ ≤ d0 := hδd.le.trans (min_le_left _ _)
  have hδt : δ ≤ t/2 := hδd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hp := lowGain_trim_payment hn ht ht' hδ hδt (hx δ hδ hδ0)
  change lowGain x-L*t ≤ _ at hp
  linarith only [hp, hpay]

end WuTarget.W01

end

end

section

-- Source: W01WeightedNormalization

noncomputable section

namespace WuTarget.W01

open Wu2008DoubleSieve NodeExtension Filter

open scoped Classical Topology

theorem B_normalization {x : Fin 9 → ℝ} {d0 ε : ℝ}
    (hn : ∀ i, 0 ≤ x i) (hd0 : 0 < d0)
    (hx : ∀ δ : ℝ, 0 < δ → δ ≤ d0 → ∀ i, x i ≤ actualNine δ i)
    (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ d0 ∧ d ≤ 1/100 ∧
      ∀ δ : ℝ, 0 < δ → δ < d → ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        (truncatedSixthLowerF6lin+lowGain x-ε)*truncatedSixthMassScale N ≤
          LowComplement.B N n δ := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha,hahi,hFa⟩ := truncatedSixthZeroDelta_Fdelta_close he
  obtain ⟨b,hb,hb0,_,hHb⟩ := lowGain_Hadm_payment hn hd0 hx he
  refine ⟨min a b, lt_min ha hb, (min_le_right _ _).trans hb0,
    (min_le_left _ _).trans hahi, ?_⟩
  intro δ hδ hδd
  have hδa := hδd.trans_le (min_le_left a b)
  have hδb := hδd.trans_le (min_le_right a b)
  have hF := (abs_lt.mp (hFa δ hδ hδa)).1
  have hH := hHb δ hδ hδb
  filter_upwards [LowComplement.B_delta_normalization hδ (hδa.trans_le hahi) he] with n hn
  filter_upwards [hn, eventually_ge_atTop (4:ℕ)] with N hN hN4
  exact (mul_le_mul_of_nonneg_right (by linarith only [hF,hH])
    (truncatedSixthClosure_scale_nonneg hN4)).trans hN

theorem mixed_normalization {x : Fin 9 → ℝ} {d0 ε : ℝ}
    (hn : ∀ i, 0 ≤ x i) (hd0 : 0 < d0)
    (hx : ∀ δ : ℝ, 0 < δ → δ ≤ d0 → ∀ i, x i ≤ actualNine δ i)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ d0 ∧ d ≤ 1/100 ∧
        ∀ δ : ℝ, 0 < δ → δ < d → ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          (truncatedSixthLowerF6lin+lowGain x+HighConsumer.highGain-ε)*
            truncatedSixthMassScale N ≤ MixedSixth.main N n δ η := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha,ha0,hahi,hB⟩ := B_normalization hn hd0 hx he
  obtain ⟨b,hb,hE⟩ := HighIncrement.actual_highGain_lower he
  obtain ⟨η,hη,hη1,hpay⟩ := LowComplement.uniform_eta_payment_capped he
  refine ⟨η,hη,hη1,min a b,lt_min ha hb,
    (min_le_left _ _).trans ha0,(min_le_left _ _).trans hahi,?_⟩
  intro δ hδ hδd
  obtain ⟨n0,hn0⟩ := hE δ hδ.le (hδd.le.trans (min_le_right _ _))
  have hEn := eventually_atTop.mpr ⟨n0,hn0⟩
  filter_upwards [hB δ hδ (hδd.trans_le (min_le_left _ _)),hEn] with n hBn hEn
  filter_upwards [hBn,hEn,hpay] with N hBN hEN hηN
  have hp := hηN δ hδ.le n
  unfold LowComplement.B at hBN
  linarith only [hBN,hEN,hp]

end WuTarget.W01

end

end

section

-- Source: W01WeightedCount

noncomputable section

namespace WuTarget.W01

open Wu2008DoubleSieve Wu08TerminalAlignment NodeExtension Filter

open PositiveTwoPayment PositiveCoreResume PositiveSecondPayment Wu08OriginalFourWeights

open scoped Classical Topology

def ordinaryCoefficient (x : Fin 9 → ℝ) : ℝ :=
  (3*firstMain+secondMain-thirdMain-fourthMain+fifthMain+sixthMain-
    2*seventhMain-eighthMain-ninthMain-original10-original11+
    8*secondGain+fifthGain+lowGain x+4*Phase20.rawPsi+4*Phase18.g18+
    HighConsumer.highGain)/4

theorem ordinaryCoefficient_eq (x : Fin 9 → ℝ) :
    ordinaryCoefficient x = Wu08FourMother.Qoriginal+
      (lowGain x-FeedbackLimit.Cinf+HighConsumer.highGain)/4 := by
  unfold ordinaryCoefficient Wu08FourMother.Qoriginal
  ring

theorem coefficient_cap (x : Fin 9 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ ∀ δ : ℝ, 0 < δ → δ < a →
      4*ordinaryCoefficient x-ε ≤
        FullLogMother.psiCoefficient δ+lowGain x+HighConsumer.highGain-
          FullSourceLog.GammaLog6+increment secondGain fifthGain+
          Wu08FourMother.restoredDebit+8*U8CanonicalMother.L-8*U8CanonicalMother.I := by
  obtain ⟨a,ha,ha1,hcoef⟩ := Wu08FourMother.coefficient_cap hε
  refine ⟨a,ha,ha1,?_⟩
  intro δ hδ hδa
  have h := hcoef δ hδ hδa
  rw [ordinaryCoefficient_eq]
  linarith only [h]

theorem ordinary_P2 {x : Fin 9 → ℝ} {d0 ε dmax : ℝ}
    (hn : ∀ i, 0 ≤ x i) (hd0 : 0 < d0)
    (hx : ∀ δ : ℝ, 0 < δ → δ ≤ d0 → ∀ i, x i ≤ actualNine δ i)
    (hε : 0 < ε) (hdmax : 0 < dmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ < dmax ∧ δ < d0 ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (ordinaryCoefficient x-ε)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) := by
  obtain ⟨η,hη,hη1,b,hb,hb0,_,hm⟩ := mixed_normalization hn hd0 hx hε
  obtain ⟨a,ha,_,hcoef⟩ := coefficient_cap x hε
  obtain ⟨_,_,_,hpair⟩ :=
    Wu08FirstPrimeFour.SmallBoundaryRecovery.original_pair_integral_parameters
      (half_pos hε) (show (0 : ℝ) < 1/2 by norm_num)
  let cap := min dmax (min b (min a (min (1/100) (50*HighBoxRecovery.highEta))))
  have hcap : 0 < cap := by
    dsimp [cap]
    exact lt_min hdmax (lt_min hb (lt_min ha
      (lt_min (by norm_num) (by norm_num [HighBoxRecovery.highEta]))))
  obtain ⟨δ,_,_,_,hδ,hδcap,_,_,_,_,_,_,_,_,hraw⟩ := hpair cap hcap
  have hmax : δ < dmax := hδcap.trans_le (min_le_left _ _)
  have hdb : δ < b := hδcap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hda : δ < a :=
    hδcap.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsmall : δ < min (1/100) (50*HighBoxRecovery.highEta) :=
    hδcap.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd : δ < 1/100 := hsmall.trans_le (min_le_left _ _)
  have hdhi : δ ≤ 50*HighBoxRecovery.highEta := hsmall.le.trans (min_le_right _ _)
  have pair : Wu08FourMother.PairUpper ε := by
    obtain ⟨Tq,_,hq⟩ := hraw 3
    obtain ⟨Tr,_,hr⟩ := Wu08FourMother.raw_error_paid (half_pos hε)
    obtain ⟨Tn,hTn⟩ := exists_nat_ge Tq
    refine ⟨max 4 (max Tn Tr),le_max_left _ _,?_⟩
    intro N hN he
    have hqN := hq N (hTn.trans (by exact_mod_cast (show Tn ≤ N by omega))) he
    have hrN := hr N (by omega)
    change _ ≤ _*U8CanonicalMother.M N+_ at hqN
    linarith only [hqN,hrN]
  obtain ⟨n,hn⟩ := (hm δ hδ hdb).exists
  obtain ⟨Tm,hTm⟩ := eventually_atTop.mp hn
  obtain ⟨Tc,hTc,hcount⟩ := HighConsumer.signed_mixed pair hδ hdhi hd hη hη1 hε
    (MixedSixth.lowNodes δ n) (MixedSixth.lowNodes_bounds hδ.le n)
  refine ⟨δ,hδ,hmax,hdb.trans_le hb0,hd.le,max Tm Tc,
    hTc.trans (le_max_right _ _),?_⟩
  intro N hN he
  have hNc : Tc ≤ N := (le_max_right _ _).trans hN
  have hN512 := hTc.trans hNc
  have hN1 : 1 < N := by omega
  have hc := hcount N hNc he (truncatedSixthMassDelta N)
    (truncatedSixthMass_delta_legal hN1).2.1 (truncatedSixthMass_delta_legal hN1).2.2
    _ _ _ _ _ _ _ _ (MixedSixth.actual_geometry hN1 hδ.le n)
  have hmN := hTm N ((le_max_left _ _).trans hN)
  change (truncatedSixthLowerF6lin+lowGain x+HighConsumer.highGain-ε)*
    U8CanonicalMother.M N ≤ MixedSixth.main N n δ η at hmN
  have hM := (HighSixPhase6.original_scale_positive hN512).le
  change 0 ≤ U8CanonicalMother.M N at hM
  have hscaled := mul_le_mul_of_nonneg_right (hcoef δ hδ hda) hM
  change _ + MixedSixth.main N n δ η ≤
    4*((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
      ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) at hc
  nlinarith only [hc,hmN,hscaled]

end WuTarget.W01

end

end

section

-- Source: W03Table

namespace WuTarget.W03

open QuarterTrim NodeExtension ActualNineFeedback DirectFiniteF6 Wu2008DoubleSieve

open scoped BigOperators

noncomputable section

def paidWeights : Fin 21 → ℝ :=
  ![904256/6350645, 166848/907235, 1431616/6350645, 8027812/31753225,
    321920/1270129, 321920/1270129, 321920/1270129, 321920/1270129,
    321920/1270129, 321920/1270129, 321920/1270129, 321920/1270129,
    321920/1270129, 321920/1270129, 778874224/3270582175, 1251328/6350645,
    987648/6350645, 103424/907235, 460288/6350645, 196608/6350645, 7744/6182575]

theorem paidWeights_eq (j : Fin 21) : paidWeights j = rationalWeight j := by
  fin_cases j <;>
    norm_num [paidWeights, rationalWeight, cellArea, triangleArea, sumUpper, sumLower,
      denominatorCap, alpha, beta, rNode]

theorem paidWeights_le (j : Fin 21) : paidWeights j ≤ weight j := by
  rw [paidWeights_eq]
  exact rationalWeight_le j

theorem paid_weights_consumer {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j) :
    (∑ j : Fin 21, paidWeights j * w j) ≤ Gamma w 0 :=
  lower_weights_consumer paidWeights_le hw

end

end WuTarget.W03

end

section

-- Source: W04ClippedCells

noncomputable section

namespace WuTarget.W04

open Real Set MeasureTheory NodeExtension ActualNineFeedback

open scoped Interval BigOperators

def eKernel (S : ℝ) (k : Fin 9) : ℝ :=
  ∫ t in (S - 2)..3,
    nineProfile (nodeBasis k) t / t * log ((t + 1) / (S - 1))

def clippedCell (S : ℝ) (k : Fin 9) : ℝ :=
  if S - 2 ≤ upperNode k then
    Wu04Bypass.cell S (max (S - 2) (upperLeft k)) (upperNode k)
  else 0

theorem upperLeft_le_upperNode (k : Fin 9) : upperLeft k ≤ upperNode k := by
  have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  unfold upperLeft upperNode
  split_ifs <;> linarith

theorem kernel_integrand_nonneg {S t : ℝ} (hS : 3 ≤ S) (ht : S - 2 ≤ t)
    (k : Fin 9) :
    0 ≤ nineProfile (nodeBasis k) t / t * log ((t + 1) / (S - 1)) := by
  exact mul_nonneg
    (div_nonneg (nineProfile_nonneg (nodeBasis_nonneg k) t) (by linarith))
    (log_nonneg ((one_le_div (by linarith : 0 < S - 1)).mpr (by linarith)))

theorem eKernel_nonneg {S : ℝ} (hS : 3 ≤ S) (hS5 : S ≤ 5) (k : Fin 9) :
    0 ≤ eKernel S k :=
  intervalIntegral.integral_nonneg (by linarith)
    (fun t ht => kernel_integrand_nonneg hS ht.1 k)

theorem clippedCell_le_eKernel {S : ℝ} (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (k : Fin 9) : clippedCell S k ≤ eKernel S k := by
  unfold clippedCell
  split_ifs with h
  · let a := max (S - 2) (upperLeft k)
    have ha : S - 2 ≤ a := le_max_left _ _
    have hal : upperLeft k ≤ a := le_max_right _ _
    have hab : a ≤ upperNode k := max_le h (upperLeft_le_upperNode k)
    have hi := (profile_subinterval
      (profile_div_integrable (nineProfile_integrable (nodeBasis k)))
      (by linarith : 1 ≤ S - 2) (by linarith : S - 2 ≤ 3)).mul_continuousOn
        (log_weight_continuous hS hS5)
    have he :
        (∫ t in a..upperNode k,
          nineProfile (nodeBasis k) t / t * log ((t + 1) / (S - 1))) =
        ∫ t in a..upperNode k, log ((t + 1) / (S - 1)) / t := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_le hab] at ht
      dsimp only
      rw [nineProfile_cell (nodeBasis k) ⟨hal.trans_lt ht.1, ht.2.le⟩]
      simp [nodeBasis, div_eq_mul_inv, mul_comm]
    have hn : 0 ≤ᵐ[volume.restrict (Ioc (S - 2) 3)]
        (fun t => nineProfile (nodeBasis k) t / t * log ((t + 1) / (S - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact kernel_integrand_nonneg hS ht.1.le k
    have hm := intervalIntegral.integral_mono_interval ha hab (upperNode_bounds k).2 hn hi
    rw [he] at hm
    exact (Wu04Bypass.cell_le_integral hS ha hab).trans hm
  · exact eKernel_nonneg hS hS5 k

theorem eKernel_le_eProfile {S : ℝ} (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (k : Fin 9) : eKernel S k ≤ eProfile (nineProfile (nodeBasis k)) S := by
  have ha := (profiles_nonneg
    (fun t _ => nineProfile_nonneg (nodeBasis_nonneg k) t)).1
  have hl : 0 ≤ log (4 / (S - 1)) :=
    log_nonneg ((one_le_div (by linarith : 0 < S - 1)).mpr (by linarith))
  exact le_add_of_nonneg_left (mul_nonneg ha hl)

theorem clippedCell_le_eProfile {S : ℝ} (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (k : Fin 9) : clippedCell S k ≤ eProfile (nineProfile (nodeBasis k)) S :=
  (clippedCell_le_eKernel hS hS5 k).trans (eKernel_le_eProfile hS hS5 k)

end WuTarget.W04

end

end

section

-- Source: W04CoupledMatrix

noncomputable section

namespace WuTarget.W04

open Real Set MeasureTheory NodeExtension ActualNineFeedback Wu2008DoubleSieve

open scoped Interval BigOperators

def coupledExtra (i : Fin 4) (k : Fin 9) : ℝ :=
  4 * clippedCell (coupledRow i).S k / 5

def extraMatrix (i k : Fin 9) : ℝ :=
  if h : i.val < 4 then coupledExtra ⟨i.val, h⟩ k else 0

def augmentedMatrix (i k : Fin 9) : ℝ :=
  Wu04Bypass.M i k + extraMatrix i k

theorem old_cells_add_extra_le_coupled {p : SecondFunctionalParameters}
    (hp : CoupledGeometry p) (hc : p.kappa1 - 2 ≤ upperNode 0) (k : Fin 9) :
    Wu04Bypass.cells (nodeBasis k) p.kappa1 / 5 + 4 * clippedCell p.S k / 5 ≤
      coupledFeedback p (nodeBasis k) := by
  have hg := coupled_geometry_bounds hp
  have h0 := clippedCell_le_eProfile hp.1.three_le_S hp.1.S_le_five k
  have h1 := Wu04Bypass.cells_le_eProfile (nodeBasis_nonneg k) hp.2.1 hc
  have hj0 := profileJ_nonneg (nodeBasis_nonneg k) hg.1 hp.1.three_le_S
    hp.1.S_le_five hg.2.1 hp.2.2.1
  have hj2 := profileJ_nonneg (nodeBasis_nonneg k) hg.2.2.1 hp.1.three_le_S
    hp.1.S_le_five hg.2.2.2.1 hp.2.2.2.1
  have hj3 := profileJ_nonneg (nodeBasis_nonneg k) hg.2.2.2.2.1 hp.1.three_le_S
    hp.1.S_le_five hg.2.2.2.2.2.1 hp.2.2.2.2
  have hd := densityMoment_nonneg p hp.1 (nodeBasis_nonneg k)
  unfold coupledFeedback
  linarith only [h0, h1, hj0, hj2, hj3, hd]

theorem elementary_add_extra_le_feedbackMatrix (i k : Fin 9) :
    Wu04Bypass.elementaryMatrix i k + extraMatrix i k ≤ feedbackMatrix i k := by
  by_cases h : i.val < 4
  · have hp := old_cells_add_extra_le_coupled (coupledRow_geometry ⟨i.val, h⟩)
      (Wu04Bypass.coupled_kappa_cell ⟨i.val, h⟩) k
    simpa only [Wu04Bypass.elementaryMatrix, extraMatrix, coupledExtra,
      feedbackMatrix, feedback, dite_eq_left h, Wu04Bypass.cells_basis] using hp
  · simpa only [extraMatrix, dite_eq_right h, add_zero] using
      (Wu04Bypass.elementaryMatrix_le i k)

theorem oldMatrix_le_elementary (i k : Fin 9) :
    Wu04Bypass.M i k ≤ Wu04Bypass.elementaryMatrix i k := by
  fin_cases i
  · exact Wu04Bypass.matrix_row0 k
  · exact Wu04Bypass.matrix_row1 k
  · exact Wu04Bypass.matrix_row2 k
  · exact Wu04Bypass.matrix_row3 k
  · exact Wu04Bypass.matrix_row4 k
  · exact Wu04Bypass.matrix_row5 k
  · exact Wu04Bypass.matrix_row6 k
  · exact Wu04Bypass.matrix_row7 k
  · exact Wu04Bypass.matrix_row8 k

theorem augmentedMatrix_le_feedbackMatrix (i k : Fin 9) :
    augmentedMatrix i k ≤ feedbackMatrix i k :=
  (add_le_add (oldMatrix_le_elementary i k) (le_refl (extraMatrix i k))).trans
    (elementary_add_extra_le_feedbackMatrix i k)

theorem augmented_apply_le_feedback {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k)
    (i : Fin 9) :
    matrixApply augmentedMatrix z i ≤ matrixApply feedbackMatrix z i :=
  Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_right (augmentedMatrix_le_feedbackMatrix i k) (hz k))

theorem augmented_paid_update {δ : ℝ}
    (hs : ∀ i, NineFeedbackStrength.publication i +
      matrixApply feedbackMatrix (actualNine δ) i ≤ actualNine δ i)
    {x y : Fin 9 → ℝ} (hx : ∀ k, x k ≤ actualNine δ k)
    (hn : ∀ k, 0 ≤ x k)
    (hy : ∀ i, y i ≤ Wu04Bypass.v0 i + matrixApply augmentedMatrix x i) :
    ∀ i, y i ≤ actualNine δ i := by
  intro i
  have hm := augmented_apply_le_feedback hn i
  have ha := matrixApply_mono feedbackMatrix_nonneg hx i
  have hh := hs i
  rw [← Wu04Bypass.v0_eq_publication] at hh
  linarith only [hy i, hm, ha, hh]

end WuTarget.W04

end

end

section

-- Source: W04AcceptedCount

noncomputable section

namespace WuTarget.W04Accepted

open Wu2008DoubleSieve ActualNineFeedback NodeExtension

def enhanced (i : Fin 9) : ℝ :=
  max (Wu04Bypass.v8 i)
    (Wu04Bypass.v0 i + matrixApply W04.augmentedMatrix Wu04Bypass.v8 i)

theorem old_le_enhanced (i : Fin 9) : Wu04Bypass.v8 i ≤ enhanced i :=
  le_max_left _ _

theorem enhanced_nonneg (i : Fin 9) : 0 ≤ enhanced i :=
  (Wu04Bypass.v8_nonneg i).trans (old_le_enhanced i)

theorem enhanced_actual :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/10 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ i, enhanced i ≤ actualNine δ i := by
  obtain ⟨a,ha,ha1,hv⟩ := Wu04Bypass.new_nine_actual
  obtain ⟨b,hb,_,hs⟩ := NineFeedbackStrength.actual_same_delta
  refine ⟨min a b,lt_min ha hb,(min_le_left _ _).trans ha1,?_⟩
  intro δ hδ hδd
  have hnodes := hv δ hδ (hδd.trans (min_le_left _ _))
  have hsys := hs δ hδ (hδd.trans (min_le_right _ _))
  have hu : ∀ i, Wu04Bypass.v0 i +
      matrixApply W04.augmentedMatrix Wu04Bypass.v8 i ≤ actualNine δ i :=
    W04.augmented_paid_update hsys hnodes Wu04Bypass.v8_nonneg (fun _ => le_rfl)
  intro i
  exact max_le (hnodes i) (hu i)

end WuTarget.W04Accepted

end

end

section

-- Source: W15AcceptedCount

noncomputable section

namespace WuTarget.W15Accepted

open Wu2008DoubleSieve Wu08TerminalAlignment ActualNineFeedback NodeExtension

open PositiveTwoPayment PositiveCoreResume PositiveSecondPayment Wu08OriginalFourWeights

def remainingCoefficient (x : Fin 9 → ℝ) : ℝ :=
  (3*firstMain+secondMain-thirdMain-fourthMain+fifthMain+sixthMain-
    2*seventhMain-eighthMain-ninthMain-original10-original11+
    8*secondGain+fifthGain+W01.lowGain x)/4

def paidCoefficient (x : Fin 9 → ℝ) : ℝ :=
  remainingCoefficient x + 2493/4000000

theorem coefficient_split (x : Fin 9 → ℝ) :
    W01.ordinaryCoefficient x = remainingCoefficient x +
      (4*Phase20.rawPsi+4*Phase18.g18+HighConsumer.highGain)/4 := by
  unfold W01.ordinaryCoefficient remainingCoefficient
  ring

theorem paidCoefficient_lt (x : Fin 9 → ℝ) :
    paidCoefficient x < W01.ordinaryCoefficient x := by
  rw [coefficient_split]
  unfold paidCoefficient
  linarith only [W15.independent_rational]

theorem ordinary_P2_paid {x : Fin 9 → ℝ} {d0 ε dmax : ℝ}
    (hn : ∀ i, 0 ≤ x i) (hd0 : 0 < d0)
    (hx : ∀ δ : ℝ, 0 < δ → δ ≤ d0 → ∀ i, x i ≤ actualNine δ i)
    (hε : 0 < ε) (hdmax : 0 < dmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ < dmax ∧ δ < d0 ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (paidCoefficient x-ε)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) := by
  obtain ⟨δ,hδ,hmax,hδ0,hsmall,T,hT,h⟩ := W01.ordinary_P2 hn hd0 hx hε hdmax
  refine ⟨δ,hδ,hmax,hδ0,hsmall,T,hT,?_⟩
  intro N hN he
  have hM := (HighSixPhase6.original_scale_positive (hT.trans hN)).le
  change 0 ≤ U8CanonicalMother.M N at hM
  exact (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (paidCoefficient_lt x).le ε) hM).trans (h N hN he)

end WuTarget.W15Accepted

end

end

section

-- Source: WParentScalarCount

namespace WuTarget.ParentScalarCount

open Wu2008DoubleSieve ActualNineFeedback NodeExtension

theorem from_finite_vector {x : Fin 9 → ℝ} {q d0 ε dmax : ℝ}
    (hn : ∀ i, 0 ≤ x i) (hd0 : 0 < d0)
    (hx : ∀ δ : ℝ, 0 < δ → δ ≤ d0 → ∀ i, x i ≤ actualNine δ i)
    (hq : q ≤ W01.ordinaryCoefficient x) (hε : 0 < ε) (hdmax : 0 < dmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ < dmax ∧ δ < d0 ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (q-ε)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) := by
  obtain ⟨δ,hδ,hmax,hδ0,hsmall,T,hT,h⟩ := W01.ordinary_P2 hn hd0 hx hε hdmax
  refine ⟨δ,hδ,hmax,hδ0,hsmall,T,hT,?_⟩
  intro N hN he
  have hM := (HighSixPhase6.original_scale_positive (hT.trans hN)).le
  change 0 ≤ U8CanonicalMother.M N at hM
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hq ε) hM).trans (h N hN he)

theorem from_enhanced {q ε dmax : ℝ}
    (hq : q ≤ W01.ordinaryCoefficient W04Accepted.enhanced)
    (hε : 0 < ε) (hdmax : 0 < dmax) :
    ∃ δ : ℝ, 0 < δ ∧ δ < dmax ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (q-ε)*U8CanonicalMother.M N ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ) := by
  obtain ⟨d,hd,_,hx⟩ := W04Accepted.enhanced_actual
  obtain ⟨δ,hδ,hmax,_,hsmall,T,hT,h⟩ :=
    from_finite_vector W04Accepted.enhanced_nonneg hd hx hq hε hdmax
  exact ⟨δ,hδ,hmax,hsmall,T,hT,h⟩

end WuTarget.ParentScalarCount

end

section

-- Source: W14AcceptedCount

noncomputable section

namespace WuTarget.W14Accepted

open Wu2008DoubleSieve Wu08TerminalAlignment Wu08OriginalFourWeights

def signedCore (x : Fin 9 → ℝ) : ℝ :=
  (3*firstMain-thirdMain-fourthMain+sixthMain-
    2*seventhMain-eighthMain-ninthMain-original10-original11+W01.lowGain x)/4

def retainedSlack : ℝ :=
  2*Wu08OriginalFirstSteps.C (103/25) +
    (PositiveCoreResume.fifthGain-W14.fifthGainLower)/4

def remainingCoefficient (x : Fin 9 → ℝ) : ℝ := signedCore x + retainedSlack

def paidCoefficient (x : Fin 9 → ℝ) : ℝ :=
  remainingCoefficient x + 535927/200000 + 2493/4000000

theorem retainedSlack_nonneg : 0 ≤ retainedSlack := by
  have hC := Wu08OriginalFirstSteps.C_nonneg (by norm_num : (4 : ℝ) ≤ 103/25)
  unfold retainedSlack
  linarith only [hC, W14.fifth_gain_lower]

theorem previous_split (x : Fin 9 → ℝ) :
    W15Accepted.remainingCoefficient x = signedCore x + W14.block/4 := by
  unfold W15Accepted.remainingCoefficient signedCore W14.block
  ring

theorem block_with_retained_slack :
    (535927/200000 : ℝ) + retainedSlack < W14.block/4 := by
  have h := W14.block_lower_retained
  have he := W14.exact_lower_gt
  unfold W14.exactLower at he
  unfold retainedSlack
  linarith only [h, he]

theorem paid_lt_previous (x : Fin 9 → ℝ) :
    paidCoefficient x < W15Accepted.paidCoefficient x := by
  unfold paidCoefficient remainingCoefficient W15Accepted.paidCoefficient
  rw [previous_split]
  linarith only [block_with_retained_slack]

theorem paid_lt_actual (x : Fin 9 → ℝ) :
    paidCoefficient x < W01.ordinaryCoefficient x :=
  (paid_lt_previous x).trans (W15Accepted.paidCoefficient_lt x)

end WuTarget.W14Accepted

end

end

section

-- Source: W11AcceptedCount

noncomputable section

namespace WuTarget.W11Accepted

open Wu2008DoubleSieve Wu08TerminalAlignment Wu08OriginalFourWeights

def selectedCredit : ℝ :=
  max (3*firstMain-W11.pairUpper) W11.correlatedCredit

theorem selectedCredit_le_actual : selectedCredit ≤ 3*firstMain-thirdMain-fourthMain := by
  unfold selectedCredit
  apply max_le
  · linarith only [W11.actual_pair_upper]
  · exact W11.actual_correlated_lower

theorem correlated_credit_le : W11.correlatedCredit ≤ selectedCredit :=
  le_max_right _ _

def outsideCoefficient (x : Fin 9 → ℝ) : ℝ :=
  (sixthMain-2*seventhMain-eighthMain-ninthMain-original10-original11+W01.lowGain x)/4 +
    W14Accepted.retainedSlack

def remainingCoefficient (x : Fin 9 → ℝ) : ℝ := selectedCredit/4 + outsideCoefficient x

def paidCoefficient (x : Fin 9 → ℝ) : ℝ :=
  remainingCoefficient x + 535927/200000 + 2493/4000000

theorem previous_split (x : Fin 9 → ℝ) :
    W14Accepted.remainingCoefficient x =
      (3*firstMain-thirdMain-fourthMain)/4 + outsideCoefficient x := by
  unfold W14Accepted.remainingCoefficient W14Accepted.signedCore outsideCoefficient
  ring

theorem paid_le_previous (x : Fin 9 → ℝ) :
    paidCoefficient x ≤ W14Accepted.paidCoefficient x := by
  unfold paidCoefficient remainingCoefficient W14Accepted.paidCoefficient
  rw [previous_split]
  linarith only [selectedCredit_le_actual]

theorem paid_lt_actual (x : Fin 9 → ℝ) :
    paidCoefficient x < W01.ordinaryCoefficient x :=
  (paid_le_previous x).trans_lt (W14Accepted.paid_lt_actual x)

end WuTarget.W11Accepted

end

end

section

-- Source: W12AcceptedCount

noncomputable section

namespace WuTarget.W12Accepted

open Wu2008DoubleSieve Wu08TerminalAlignment Wu08OriginalFourWeights

def debitSlack : ℝ := (W12.debitCeiling-W12.analyticUpper)/4

theorem debitSlack_pos : 0 < debitSlack := by
  have h := W12.analyticUpper_le_rationalUpper.trans_lt W12.rationalUpper_lt_debitCeiling
  exact div_pos (sub_pos.mpr h) (by norm_num)

def otherCoefficient (x : Fin 9 → ℝ) : ℝ :=
  (W11Accepted.selectedCredit+sixthMain-original10-original11+W01.lowGain x)/4 +
    W14Accepted.retainedSlack

def remainingCoefficient (x : Fin 9 → ℝ) : ℝ := otherCoefficient x + debitSlack

def paidCoefficient (x : Fin 9 → ℝ) : ℝ :=
  remainingCoefficient x + 535927/200000 + 2493/4000000 - 2956239/1000000

theorem paid_eq_unrounded (x : Fin 9 → ℝ) :
    paidCoefficient x = otherCoefficient x-W12.analyticUpper/4+
      535927/200000+2493/4000000 := by
  unfold paidCoefficient remainingCoefficient debitSlack W12.debitCeiling
  ring

theorem paid_le_previous (x : Fin 9 → ℝ) :
    paidCoefficient x ≤ W11Accepted.paidCoefficient x := by
  have h := W12.weightedDebit_le_analyticUpper
  unfold W12.weightedDebit at h
  rw [paid_eq_unrounded]
  unfold otherCoefficient W11Accepted.paidCoefficient W11Accepted.remainingCoefficient
    W11Accepted.outsideCoefficient
  linarith only [h]

theorem paid_lt_actual (x : Fin 9 → ℝ) :
    paidCoefficient x < W01.ordinaryCoefficient x :=
  (paid_le_previous x).trans_lt (W11Accepted.paid_lt_actual x)

end WuTarget.W12Accepted

end

end

section

-- Source: W02Tail

noncomputable section

namespace WuTarget.W02

open Real Set MeasureTheory NodeExtension

open scoped Interval BigOperators

def tailLeft (S : ℝ) (k : Fin 9) : ℝ := max (upperLeft k) (S - 2)

def tailIntegral (S : ℝ) (k : Fin 9) : ℝ :=
  if tailLeft S k ≤ upperNode k then
    ∫ t in tailLeft S k..upperNode k, log ((t + 1) / (S - 1)) / t
  else 0

def tailCell (S : ℝ) (k : Fin 9) : ℝ :=
  if tailLeft S k ≤ upperNode k then
    Wu04Bypass.cell S (tailLeft S k) (upperNode k)
  else 0

theorem logMoment_basis_eq {S : ℝ} (_hS : 3 ≤ S) (hS5 : S ≤ 5) (k : Fin 9) :
    logMoment (nodeBasis k) S = tailIntegral S k := by
  have he (t : ℝ) :
      nineProfile (nodeBasis k) t / t * log ((t + 1) / (S - 1)) =
        (Ioc (upperLeft k) (upperNode k)).indicator
          (fun t => log ((t + 1) / (S - 1)) / t) t := by
    rw [nineProfile_basis]
    by_cases ht : t ∈ Ioc (upperLeft k) (upperNode k)
    · simp only [indicator_of_mem ht]
      ring
    · simp only [indicator_of_notMem ht, zero_div, zero_mul]
  have hs : Ioc (upperLeft k) (upperNode k) ∩ Ioc (S - 2) 3 =
      Ioc (tailLeft S k) (upperNode k) := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, tailLeft, max_lt_iff]
    constructor
    · rintro ⟨⟨hl, hu⟩, ⟨hlo, _⟩⟩
      exact ⟨⟨hl, hlo⟩, hu⟩
    · rintro ⟨⟨hl, hlo⟩, hu⟩
      exact ⟨⟨hl, hu⟩, ⟨hlo, hu.trans (upperNode_bounds k).2⟩⟩
  unfold logMoment
  simp_rw [he]
  rw [intervalIntegral.integral_of_le (by linarith : S - 2 ≤ 3),
    MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, hs]
  unfold tailIntegral
  split_ifs with hab
  · exact (intervalIntegral.integral_of_le hab).symm
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hab)]
    simp

theorem tailCell_nonneg {S : ℝ} (_hS : 3 ≤ S) (k : Fin 9) :
    0 ≤ tailCell S k := by
  unfold tailCell
  split_ifs with hab
  · have ha : S - 2 ≤ tailLeft S k := le_max_right _ _
    have hb : 0 < upperNode k := lt_of_lt_of_le (by norm_num) (upperNode_bounds k).1
    unfold Wu04Bypass.cell
    apply div_nonneg
    · exact mul_nonneg (sub_nonneg.mpr hab) (by linarith)
    · positivity
  · exact le_rfl

theorem tailCell_le_logMoment {S : ℝ} (hS : 3 ≤ S) (hS5 : S ≤ 5) (k : Fin 9) :
    tailCell S k ≤ logMoment (nodeBasis k) S := by
  rw [logMoment_basis_eq hS hS5]
  unfold tailCell tailIntegral
  split_ifs with hab
  · exact Wu04Bypass.cell_le_integral hS (le_max_right _ _) hab
  · exact le_rfl

theorem eProfile_basis_decomposition {S : ℝ} (hS : 3 ≤ S) (hS5 : S ≤ 5) (k : Fin 9) :
    eProfile (nineProfile (nodeBasis k)) S =
      aProfile (nineProfile (nodeBasis k)) * log (4 / (S - 1)) + tailIntegral S k := by
  change _ + logMoment (nodeBasis k) S = _
  rw [logMoment_basis_eq hS hS5]

def logLower (a b : ℝ) : ℝ := (b - a) / b

theorem logLower_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ logLower a b :=
  div_nonneg (sub_nonneg.mpr hab) (ha.trans_le hab).le

theorem logLower_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    logLower a b ≤ log (b / a) := by
  have hb := ha.trans_le hab
  have hh := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at hh
  rw [log_div hb.ne' ha.ne']
  have he : logLower a b = 1 - a / b := by
    unfold logLower
    field_simp
  rw [he]
  linarith only [hh]

end WuTarget.W02

end

end

section

-- Source: TerminalEPartial

noncomputable section

namespace TerminalE

open Real Wu2008DoubleSieve SharpLogRecurrence

def q (x : ℝ) : ℝ := x^2+8*x+1

def k : ℝ := 155/42

def a : ℝ := 64/105

def b : ℝ := -1/30

def c : ℝ := -128/105

def d : ℝ := -64/945

def e : ℝ := 128/315

def f : ℝ := 64/315

def g : ℝ := -500/21

def h : ℝ := -10*(k+a+b+c/2+d/4+e/8+f/16)-g

end TerminalE

end

end
