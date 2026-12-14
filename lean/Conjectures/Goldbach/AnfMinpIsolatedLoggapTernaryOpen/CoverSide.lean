import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverBudgets
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CoverCommonShift

namespace Goldbach.IsolatedLoggap

open Filter Finset ErdosStraus.PrimeEstimates.Mertens
open scoped BigOperators Classical Topology

noncomputable def paperCoverSteps (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) : Finset ℕ :=
  (coverScaleIndices δ ξ x).biUnion (fun j => coverRetainedSteps δ ξ M ε K x j m i a)

private noncomputable def paperCoverIndex (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) (q : ℕ) : ℕ :=
  if h : q ∈ paperCoverSteps δ ξ M ε K x m i a then Classical.choose (mem_biUnion.mp h) else 0

private theorem paperCoverIndex_spec {δ ξ M ε : ℝ} {K : ℕ} {x : ℝ} {m : ℤ} {i : ℕ}
    {a : ResidueChoices (coverSmallPrimes δ x)} {q : ℕ}
    (hq : q ∈ paperCoverSteps δ ξ M ε K x m i a) :
    paperCoverIndex δ ξ M ε K x m i a q ∈ coverScaleIndices δ ξ x ∧
      q ∈ coverRetainedSteps δ ξ M ε K x (paperCoverIndex δ ξ M ε K x m i a q) m i a := by
  simpa only [paperCoverIndex,dite_eq_left hq] using Classical.choose_spec (mem_biUnion.mp hq)

noncomputable def paperCoverLength (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) (q : ℕ) : ℕ :=
  ⌊(K:ℝ)*ξ^(paperCoverIndex δ ξ M ε K x m i a q)⌋₊

noncomputable def paperCoverLaw (δ ξ M ε : ℝ) (K : ℕ) (x : ℝ) (m : ℤ) (i : ℕ)
    (a : ResidueChoices (coverSmallPrimes δ x)) (V : Finset ℤ) : CoverLaw :=
  let j := paperCoverIndex δ ξ M ε K x m i a
  progressionCoverLaw V (paperCoverSteps δ ξ M ε K x m i a)
    (fun q => coverFirstPrimes δ ξ M x (j q))
    (fun q => coverSievePrimes (ξ^(j q)) (coverScaleZ δ x) M)
    (coverStartCount δ K x) (coverStartLower δ K x)
    (paperCoverLength δ ξ M ε K x m i a)
    (fun q => coverFirstResidues δ ξ M x (j q) m i a)
    (fun q => coverSecondResidues δ ξ M x (j q) m i a)

theorem mem_paperCoverSteps_prime_interval {δ ξ M ε : ℝ} {K : ℕ} {x : ℝ} {m : ℤ} {i : ℕ}
    {a : ResidueChoices (coverSmallPrimes δ x)} {q : ℕ}
    (hξ : 1 < ξ) (hy : 0 < coverScaleY δ x) (hz : 0 < coverScaleZ δ x) (hx : 0 < x)
    (hscale : ∀ j ∈ coverScaleIndices δ ξ x,
      2*coverScaleY δ x/x ≤ ξ^j ∧ ξ^j ≤ coverScaleY δ x/(ξ*coverScaleZ δ x))
    (hq : q ∈ paperCoverSteps δ ξ M ε K x m i a) :
    q.Prime ∧ q % 4=i % 4 ∧ coverScaleZ δ x < q ∧ (q:ℝ) ≤ x/2 := by
  obtain ⟨j,hj,hq'⟩ := mem_biUnion.mp hq
  have hξ' : 0 < ξ := by linarith
  have hH : 0 < ξ^j := pow_pos hξ' _
  have h := (mem_coverWindowPrimes hξ' hy.le hH).mp
    (coverRetainedSteps_subset δ ξ M ε K x j m i a hq')
  obtain ⟨hh₁,hh₂⟩ := hscale j hj
  have hlo : coverScaleZ δ x ≤ (coverScaleY δ x/ξ^j)/ξ := by
    apply (le_div_iff₀ hξ').2
    apply (le_div_iff₀ hH).2
    have hd := (le_div_iff₀ (mul_pos hξ' hz)).1 hh₂
    linarith only [hd,show (coverScaleZ δ x*ξ)*ξ^j = ξ^j*(ξ*coverScaleZ δ x) by ring]
  have hhi : coverScaleY δ x/ξ^j ≤ x/2 := by
    apply (div_le_iff₀ hH).2
    have hd := (div_le_iff₀ hx).1 hh₁
    linarith only [hd,show x/2 * ξ^j = (ξ^j*x)/2 by ring]
  exact ⟨h.2.2.2,h.2.2.1,hlo.trans_lt h.1,h.2.1.trans hhi⟩

set_option maxHeartbeats 800000 in

private theorem eventually_paper_sideCoverData {δ ξ M ε : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hM : 0 < M)
    (hε : 0 < ε) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ (m : ℤ) (i : ℕ) (a : ResidueChoices (coverSmallPrimes δ x))
      (V : Finset ℤ),
      V ⊆ coverSurvivors δ x m i a →
      (∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
        v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
          v ∉ coverPruningExceptions δ ξ M ε K x j m i a) →
      let L := paperCoverLaw δ ξ M ε K x m i a V
      let j := paperCoverIndex δ ξ M ε K x m i a
      let P₁ := fun q => coverFirstPrimes δ ξ M x (j q)
      let P₂ := fun q => coverSievePrimes (ξ^(j q)) (coverScaleZ δ x) M
      let Y := coverStartCount δ K x
      let l := coverStartLower δ K x
      let J := paperCoverLength δ ξ M ε K x m i a
      let a₁ := fun q => coverFirstResidues δ ξ M x (j q) m i a
      let a₂ := fun q => coverSecondResidues δ ξ M x (j q) m i a
      let C := coverClosedScaleSum δ ξ M K x i
      (∀ q ∈ L.steps, CoversStarts V {q} (J q) Y l) ∧
      (∀ q ∈ L.steps, coverScaleY δ x/2 ≤ stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q) ∧
      (∀ v ∈ V, |(∑ q ∈ L.steps, L.probability q (fun e => v ∈ e)) - C| ≤
        6*(1/(Real.log x)^(δ*(1+ε)))*C) := by
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hξ' : 0 < ξ := by linarith
  have hlogpow := (tendsto_rpow_atTop (mul_pos hδ (show 0 < 1+ε by linarith))).comp
    Real.tendsto_log_atTop
  filter_upwards [eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ,
    eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,hlogpow.eventually_ge_atTop 2]
    with x hR hx hlog hge
  intro m i a V hV hclean
  let y := coverScaleY δ x
  let z := coverScaleZ δ x
  let S := coverScaleIndices δ ξ x
  let G := fun j => coverRetainedSteps δ ξ M ε K x j m i a
  let Q := paperCoverSteps δ ξ M ε K x m i a
  let index := paperCoverIndex δ ξ M ε K x m i a
  let Y := coverStartCount δ K x
  let l := coverStartLower δ K x
  let J := fun j : ℕ => ⌊(K:ℝ)*ξ^j⌋₊
  let P₁ := coverFirstPrimes δ ξ M x
  let P₂ := fun j : ℕ => coverSievePrimes (ξ^j) z M
  let a₁ := fun j : ℕ => coverFirstResidues δ ξ M x j m i a
  let a₂ := fun j : ℕ => coverSecondResidues δ ξ M x j m i a
  let T := fun j q => stepWeightSum (P₁ j) (P₂ j) Y l (J j) (a₁ j) (a₂ j) q
  let W := fun (v : ℤ) j q => ∑ h ∈ Icc 1 (J j), anchoredWeight (P₁ j) (P₂ j) (a₁ j) (a₂ j) q v (J j) h
  let D := fun j => anchorCenter (P₂ j) (coverWindowPrimes ξ y (ξ^j) i) (J j) / Y
  let C := coverClosedScaleSum δ ξ M K x i
  let e := 1/(Real.log x)^(δ*(1+ε))
  have hy : 0 < y := (by linarith : 0 < x).trans_le hR.1
  have hyY : y ≤ (Y:ℝ) := coverScaleY_le_coverStartCount δ K x
  have hY : 0 < (Y:ℝ) := hy.trans_le hyY
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hge
  have hrate (j : ℕ) (hj : j ∈ S) : 1/(ξ^j)^(1+ε) ≤ e := by
    have hj' := (hR.2.2.2.2.2 j hj).1
    have he₀ : 0 ≤ (Real.log x)^δ := by positivity
    exact relative_tolerance_of_scale_lower_bound (by linarith) (by linarith only [hj',he₀]) (by linarith)
  have hindex_eq (j q : ℕ) (hj : j ∈ S) (hq : q ∈ G j) : index q = j := by
    have hi := paperCoverIndex_spec (mem_biUnion.mpr ⟨j,hj,hq⟩ : q ∈ Q)
    by_contra hn
    have hdis (j₁ j₂ : ℕ) (h : j₁ < j₂) : Disjoint (G j₁) (G j₂) :=
      (coverWindowPrimes_disjoint_of_lt (i := i) (i' := i) hξ hy.le h).mono
        (coverRetainedSteps_subset δ ξ M ε K x j₁ m i a)
        (coverRetainedSteps_subset δ ξ M ε K x j₂ m i a)
    rcases lt_or_gt_of_ne hn with h | h
    · exact disjoint_left.mp (hdis _ _ h) hi.2 hq
    · exact disjoint_left.mp (hdis _ _ h) hq hi.2
  have hwin {q : ℕ} (hq : q ∈ Q) :
      q ∈ coverWindowPrimes ξ y (ξ^(index q)) i :=
    coverRetainedSteps_subset δ ξ M ε K x (index q) m i a (paperCoverIndex_spec hq).2
  have hqprime (q : ℕ) (hq : q ∈ Q) : q.Prime :=
    ((mem_coverWindowPrimes hξ' hy.le (pow_pos hξ' _)).mp (hwin hq)).2.2.2
  have hVrange (v : ℤ) (hv : v ∈ V) : v ∈ coverRange δ x := (mem_filter.mp (hV hv)).1
  have hstarts (q : ℕ) (hq : q ∈ Q) : CoversStarts V {q} (J (index q)) Y l := by
    intro v hv q' hq'
    have hh : q'=q := mem_singleton.mp hq'
    subst q'
    exact coverStarts δ ξ K x (index q) i hξ' v (hVrange v hv) q (hwin hq)
  have hmass (q : ℕ) (hq : q ∈ Q) : |T (index q) q-Y| ≤ y*e := by
    obtain ⟨hj,hq'⟩ := paperCoverIndex_spec hq
    have hh := coverRetainedSteps_weight δ ξ M ε K x (index q) m i a hq'
    have h := mul_le_mul_of_nonneg_left (hrate (index q) hj) hy.le
    exact hh.trans (by simpa only [mul_one_div] using h)
  have hlower (q : ℕ) (hq : q ∈ Q) : y/2 ≤ T (index q) q := by
    have hh := (abs_le.mp (hmass q hq)).1
    linarith only [hh,hyY,mul_le_mul_of_nonneg_left he' hy.le]
  have hmassY (q : ℕ) (hq : q ∈ Q) : |T (index q) q-Y| ≤ e*Y := by
    simpa only [mul_comm e] using (hmass q hq).trans (mul_le_mul_of_nonneg_right hyY he)
  have hcenter : (∑ j ∈ S, D j) = C := by
    rw [show C = _ from coverClosedScaleSum_eq δ ξ M K x i hK' hy]
    simp only [sum_div,D,J,P₂,anchorCenter,Y,coverStartCount_eq]
    exact sum_congr rfl (fun _ _ => by rw [mul_comm _ (_ : ℝ)])
  have hD (j : ℕ) : 0 ≤ D j := by
    have hσ := (sieveDensity_pos_le_one (P₂ j) (fun p hp => coverSecondPrimes_prime hp)).1
    unfold D anchorCenter
    positivity
  have hnonneg (v : ℤ) (q : ℕ) (hq : q ∈ Q) : 0 ≤ W v (index q) q :=
    sum_nonneg (fun h _ => anchoredWeight_nonneg (P₁ (index q)) (P₂ (index q))
      (a₁ (index q)) (a₂ (index q)) q v (J (index q)) h (fun p hp => coverSecondPrimes_prime hp))
  have hpairs : (↑S : Set ℕ).PairwiseDisjoint G := by
    intro j _ k _ hne
    have hmono (j k : ℕ) (h : j<k) :=
      (coverWindowPrimes_disjoint_of_lt (i := i) (i' := i) hξ hy.le h).mono
        (coverRetainedSteps_subset δ ξ M ε K x j m i a)
        (coverRetainedSteps_subset δ ξ M ε K x k m i a)
    exact (lt_or_gt_of_ne hne).elim (hmono j k) (fun h => (hmono k j h).symm)
  have hdegree' (v : ℤ) (hv : v ∈ V) :
      |(∑ q ∈ Q, coverProbability V (P₁ (index q)) (P₂ (index q)) Y l
        (J (index q)) (a₁ (index q)) (a₂ (index q)) q (fun e => v ∈ e))-C| ≤ 6*e*C := by
    have hraw : |(∑ q ∈ Q, W v (index q) q/Y)-C| ≤ 2*e*C := by
      have hsum : (∑ q ∈ Q, W v (index q) q/Y) = ∑ j ∈ S, ∑ q ∈ G j, W v j q/Y := by
        change (∑ q ∈ S.biUnion G, W v (index q) q/Y) = _
        rw [sum_biUnion hpairs]
        exact sum_congr rfl (fun j hj => sum_congr rfl (fun q hq => by rw [hindex_eq j q hj hq]))
      rw [hsum,← hcenter]
      apply sum_relative_anchor_error S (fun j => ∑ q ∈ G j, W v j q/Y) D
      intro j hj
      obtain ⟨hraw,hlost⟩ := hclean j hj v hv
      have hs := (coverVertex_pruned_anchor_input δ ξ M ε K x j m i a v hξ' (hV hv) hraw hlost).2
      exact hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrate j hj) (by norm_num)) (hD j))
    have hn := normalized_anchor_degree Q (fun q => W v (index q) q)
      (fun q => T (index q) q) hY he he' (fun q hq => hnonneg v q hq) hmassY hraw
    have hs :
        (∑ q ∈ Q, coverProbability V (P₁ (index q)) (P₂ (index q)) Y l (J (index q))
          (a₁ (index q)) (a₂ (index q)) q (fun e => v ∈ e)) =
        ∑ q ∈ Q, W v (index q) q/T (index q) q := by
      apply sum_congr rfl
      intro q hq
      exact coverProbability_vertex_eq V _ _ Y l _ _ _ (hqprime q hq).pos hv
        (coverSurvivors_survives δ ξ M x (index q) m i a (hV hv))
        (fun h hh => hstarts q hq v hv q (mem_singleton_self q) h hh)
    rw [hs]
    exact hn.trans_eq (by ring)
  refine ⟨hstarts, hlower, ?_⟩
  simp only [paperCoverLaw, progressionCoverLaw_probability]
  exact hdegree'


theorem eventually_paper_sideCoverLaw_normalized {δ ξ M ε : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hM : 0 < M)
    (hε : 0 < ε) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ (m : ℤ) (i : ℕ) (a : ResidueChoices (coverSmallPrimes δ x))
      (V : Finset ℤ), V ⊆ coverSurvivors δ x m i a →
      (∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
        v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
          v ∉ coverPruningExceptions δ ξ M ε K x j m i a) →
      let L := paperCoverLaw δ ξ M ε K x m i a V
      (∀ q ∈ L.steps, ∀ u ∈ range L.startCount, 0 ≤ L.mass q u) ∧
      (∀ q ∈ L.steps, ∑ u ∈ range L.startCount, L.mass q u = 1) ∧
      (∀ v ∈ V, |(∑ q ∈ L.steps, L.probability q (fun e => v ∈ e)) -
        coverClosedScaleSum δ ξ M K x i| ≤
        6*(1/(Real.log x)^(δ*(1+ε)))*coverClosedScaleSum δ ξ M K x i) := by
  filter_upwards [eventually_paper_sideCoverData hδ hδ₂ hξ hM hε hK,
    eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ, eventually_gt_atTop (0:ℝ)]
    with x hdata hR hx
  intro m i a V hV hclean
  obtain ⟨_, hT, hdegree⟩ := hdata m i a V hV hclean
  let index := paperCoverIndex δ ξ M ε K x m i a
  let P₁ := fun q => coverFirstPrimes δ ξ M x (index q)
  let P₂ := fun q => coverSievePrimes (ξ^(index q)) (coverScaleZ δ x) M
  let a₁ := fun q => coverFirstResidues δ ξ M x (index q) m i a
  let a₂ := fun q => coverSecondResidues δ ξ M x (index q) m i a
  let J := paperCoverLength δ ξ M ε K x m i a
  let Y := coverStartCount δ K x
  let l := coverStartLower δ K x
  let T := fun q => stepWeightSum (P₁ q) (P₂ q) Y l (J q) (a₁ q) (a₂ q) q
  let L := paperCoverLaw δ ξ M ε K x m i a V
  have hTpos (q : ℕ) (hq : q ∈ L.steps) : 0 < T q :=
    (half_pos (hx.trans_le hR.1)).trans_le (hT q hq)
  refine ⟨?_, ?_, hdegree⟩
  · intro q hq u _
    obtain ⟨hσ, hσ'⟩ := sieveDensity_pos_le_one (P₂ q) (fun _ hp => coverSecondPrimes_prime hp)
    exact div_nonneg (weight_bounds (P₂ q) (a₂ q) _
      ((card_filter_le _ _).trans (progression_card_le q (l+u) (J q))) hσ hσ').1 (hTpos q hq).le
  · intro q hq
    change (∑ u ∈ range Y, weight (P₂ q) (a₂ q) (retained (P₁ q) (a₁ q) q (l+u) (J q)) / T q) = 1
    rw [← sum_div]
    exact div_self (hTpos q hq).ne'


theorem eventually_paper_sideCoverLaw_lower {δ ξ M ε D : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hM : 0 < M)
    (hε : 0 < ε) (hK : 0 < K) (hD : D < gabdullinCoverLimit δ M K ξ) :
    ∀ᶠ x : ℝ in atTop, ∀ (m : ℤ) (i : ℕ), i=1 ∨ i=3 →
      ∀ (a : ResidueChoices (coverSmallPrimes δ x)) (V : Finset ℤ), V ⊆ coverSurvivors δ x m i a →
      (∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
        v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
          v ∉ coverPruningExceptions δ ξ M ε K x j m i a) →
      let L := paperCoverLaw δ ξ M ε K x m i a V
      (∀ q ∈ L.steps, ∀ u ∈ range L.startCount, 0 ≤ L.mass q u) ∧
      (∀ q ∈ L.steps, ∑ u ∈ range L.startCount, L.mass q u = 1) ∧
      (∀ v ∈ V, D ≤ ∑ q ∈ L.steps, L.probability q (fun e => v ∈ e)) := by
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  let e (x : ℝ) := 1/(Real.log x)^(δ*(1+ε))
  have he : Tendsto e atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (mul_pos hδ (by linarith only [hε] : 0 < 1+ε))).comp
      Real.tendsto_log_atTop).const_div_atTop 1
  have hcenter (i : ℕ) (hi : i=1 ∨ i=3) :
      ∀ᶠ x : ℝ in atTop, D < coverClosedScaleSum δ ξ M K x i - 6*e x*coverClosedScaleSum δ ξ M K x i := by
    have hC := tendsto_gabdullin_coverClosedScaleSum hδ hδ₂ hξ hM hK' hi
    have h := hC.sub (((tendsto_const_nhds (x := (6:ℝ))).mul he).mul hC)
    exact h.eventually_const_lt (by simpa only [mul_zero, zero_mul, sub_zero] using hD)
  filter_upwards [eventually_paper_sideCoverLaw_normalized hδ hδ₂ hξ hM hε hK,
    hcenter 1 (Or.inl rfl), hcenter 3 (Or.inr rfl)] with x hlaw h₁ h₃
  intro m i hi a V hV hclean
  obtain ⟨hnn, hsum, hdegree⟩ := hlaw m i a V hV hclean
  refine ⟨hnn, hsum, ?_⟩
  intro v hv
  have hd := (abs_le.mp (hdegree v hv)).1
  have hCi : D < coverClosedScaleSum δ ξ M K x i - 6*e x*coverClosedScaleSum δ ξ M K x i := by
    rcases hi with rfl | rfl
    · exact h₁
    · exact h₃
  dsimp only [e] at hCi
  linarith only [hCi, hd]


theorem eventually_paper_sideCoverInput {δ ξ M ε k : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hδ₂ : δ < 1/2) (hξ : 1 < ξ) (hM : 0 < M)
    (hε : 0 < ε) (hk : 0 < k) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, ∀ (m : ℤ) (i : ℕ) (a : ResidueChoices (coverSmallPrimes δ x))
      (V : Finset ℤ), V ⊆ coverSurvivors δ x m i a →
      (V.card:ℝ) ≤ 9*sieveDensity (coverSmallPrimes δ x)*coverScaleY δ x →
      (∀ j ∈ coverScaleIndices δ ξ x, ∀ v ∈ V,
        v ∉ coverRawExceptions δ ξ M ε K x j m i a ∧
          v ∉ coverPruningExceptions δ ξ M ε K x j m i a) →
      let C := coverClosedScaleSum δ ξ M K x i
      let η := k/(Real.log x)^δ
      (10:ℝ)^(2*δ) ≤ C → C ≤ 100 → η < C →
      CoverInput (paperCoverLaw δ ξ M ε K x m i a V) (coverScaleY δ x) δ K C η := by
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hξ' : 0 < ξ := by linarith
  filter_upwards [eventually_paper_sideCoverData hδ hδ₂ hξ hM hε hK,
    eventually_coverPaper_crude_ranges hδ hδ₂ hM hξ, eventually_progressionCoverInput hδ hξ hK',
    eventually_covering_tolerance (A := 600) hδ hε hk,
    (tendsto_paper_cover_cutoff hδ hδ₂ hξ).eventually eventually_coverVertex_card_le,
    eventually_mem_coverScaleIndices hδ hξ, eventually_gt_atTop (1:ℝ)]
    with x hdata hR hin htol hvertices hsc hx
  intro m i a V hV hvol hclean
  dsimp only
  intro hClo hChi hη
  obtain ⟨hstarts, hlower, hdegree⟩ := hdata m i a V hV hclean
  let y := coverScaleY δ x
  let z := coverScaleZ δ x
  let Q := paperCoverSteps δ ξ M ε K x m i a
  let index := paperCoverIndex δ ξ M ε K x m i a
  let Y := coverStartCount δ K x
  let l := coverStartLower δ K x
  let J := fun j : ℕ => ⌊(K:ℝ)*ξ^j⌋₊
  let P₁ := coverFirstPrimes δ ξ M x
  let P₂ := fun j : ℕ => coverSievePrimes (ξ^j) z M
  let a₁ := fun j : ℕ => coverFirstResidues δ ξ M x j m i a
  let a₂ := fun j : ℕ => coverSecondResidues δ ξ M x j m i a
  let C := coverClosedScaleSum δ ξ M K x i
  let η := k/(Real.log x)^δ
  let e := 1/(Real.log x)^(δ*(1+ε))
  have he : 0 ≤ e := one_div_nonneg.mpr (Real.rpow_nonneg (Real.log_nonneg hx.le) _)
  have hy : 0 < y := (by linarith : 0 < x).trans_le hR.1
  have hwin {q : ℕ} (hq : q ∈ Q) : q ∈ coverWindowPrimes ξ y (ξ^(index q)) i :=
    coverRetainedSteps_subset δ ξ M ε K x (index q) m i a (paperCoverIndex_spec hq).2
  have hVrange (v : ℤ) (hv : v ∈ V) : v ∈ coverRange δ x := (mem_filter.mp (hV hv)).1
  have hdegree' (v : ℤ) (hv : v ∈ V) :
      |(∑ q ∈ Q, coverProbability V (P₁ (index q)) (P₂ (index q)) Y l
        (J (index q)) (a₁ (index q)) (a₂ (index q)) q (fun e => v ∈ e))-C| ≤ η := by
    have hd := hdegree v hv
    simp only [paperCoverLaw, progressionCoverLaw_probability] at hd
    apply hd.trans
    calc
      6*e*C ≤ 6*e*100 := mul_le_mul_of_nonneg_left hChi (by positivity)
      _ = 600/(Real.log x)^(δ*(1+ε)) := by dsimp [e]; ring
      _ ≤ η := (htol y hR.1).1
  have hfloor : 1/((Real.log y)^δ*Real.log (Real.log y)) ≤ η := (htol y hR.1).2
  have hy' : 0 < ⌈x*(Real.log x)^δ⌉₊ := Nat.cast_pos.mp
    (show (0:ℝ) < (⌈x*(Real.log x)^δ⌉₊:ℕ) from hy)
  have hvc : (V.card:ℝ) ≤ y := hvertices V y hy.le hvol
  refine hin V Q (fun q => P₁ (index q)) (fun q => P₂ (index q)) Y l
    (fun q => J (index q)) (fun q => a₁ (index q)) (fun q => a₂ (index q)) i C η hy' hvc
    (fun v hv => mem_Icc.mp (hVrange v hv)) ?_ ?_
    (fun q _ v hv => coverSurvivors_survives δ ξ M x (index q) m i a (hV hv))
    hstarts hlower hdegree' hClo hChi hη hfloor
  · intro q hq
    exact ⟨index q,(paperCoverIndex_spec hq).1,
      Nat.floor_le (mul_nonneg hK'.le (pow_pos hξ' _).le),hwin hq⟩
  · intro q hq p hp
    have hp' := mem_primesUpTo.mp (mem_sdiff.mp hp).1
    refine ⟨hp'.1,?_⟩
    have hz : 0 < z := (div_pos (by linarith : 0 < x) (Real.log_pos hx)).trans_le hR.2.2.2.1
    have hq' := mem_paperCoverSteps_prime_interval hξ hy hz (by linarith)
      (fun j hj => (hsc j).mp hj) hq
    have hp'' : (p:ℝ) ≤ z := (Nat.cast_le.mpr hp'.2).trans (Nat.floor_le hz.le)
    have hzY : z ≤ y := (hq'.2.2.1.le.trans hq'.2.2.2).trans (by linarith [hR.1])
    exact_mod_cast (show (p:ℝ) ≤ (⌈x*(Real.log x)^δ⌉₊:ℕ) from hp''.trans hzY)

end Goldbach.IsolatedLoggap
