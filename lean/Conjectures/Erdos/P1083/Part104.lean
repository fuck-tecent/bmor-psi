import Mathlib
import Conjectures.Erdos.P1083.Part102

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.CoveringEnvelope
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem covering_envelope_component_rank (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : ProjectiveFamily.Family d)
      (hC : TrackD.IsDirectionalFamily C) (L : ℕ) (hL : 1 ≤ L)
      (G : CoveringEnvelopeComponents C L) (h : ℕ),
      c * (ProjectiveFamily.degree (envelopeDimensionPart G.components h) : ℝ) * (L : ℝ)^h ≤
        (ProjectiveFamily.degree C : ℝ) * (L + 1 : ℝ) ∧
      ∀ (p : Point d) (Q : Finset (RPoint d)), rowDirections p Q ⊆
        (ProjectiveFamily.locus (envelopeDimensionPart G.components h)).points → ∀ E : ℕ,
        (rowDirectionRank p Q E : ℝ) ≤
          (ProjectiveFamily.degree (envelopeDimensionPart G.components h) : ℝ) * ((E+h).choose h : ℝ) := by
  classical
  obtain ⟨c, hc, hlow⟩ := TrackA.poly_hilbert_projective_at_L d
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  refine ⟨(c : ℝ), hcR, ?_⟩
  intro C hC L hL G h
  let V := envelopeDimensionPart G.components h
  have hpure : ProjectiveFamily.IsPure V h := by
    intro W hW
    obtain ⟨hWG, hdim⟩ := Finset.mem_filter.mp hW
    exact ⟨(G.spec W hWG).1, hdim⟩
  have hdefined : ProjectiveFamily.ComponentsDefinedInDegree V L := by
    obtain ⟨E, hE, hcomp⟩ := G.defined
    refine ⟨E, hE, ?_⟩
    intro W hW
    exact hcomp W (Finset.mem_filter.mp hW).1
  have hlists : TrackA.FromProjectiveLists V L := by
    refine ⟨1, fun _ => V, fun _ => L, ?_⟩
    constructor
    · intro a
      exact ⟨hL, hdefined⟩
    constructor
    · intro W
      simp
    · simp
  have hVenv : ∀ W ∈ V, W.Subvariety (coveringDirectionEnvelope C L) := by
    intro W hW
    change (coveringDirectionEnvelope C L).ideal ≤ W.ideal
    rw [← G.locus, ← ProjectiveVariety.vanishingIdeal_points,
      ← ProjectiveVariety.vanishingIdeal_points W]
    apply MvPolynomial.vanishingIdeal_anti_mono (k := ℂ)
    rintro v ⟨hv, hpW⟩
    refine ⟨hv, ?_⟩
    rw [ProjectiveFamily.points_locus]
    exact Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr
      ⟨(Finset.mem_filter.mp hW).1, hpW⟩⟩
  have hlower := hlow V h L hpure hL hlists
  have hmono := projective_family_hilbert_mono V (coveringDirectionEnvelope C L) hVenv L
  rw [covering_direction_envelope_rank] at hmono
  have hCpure : ProjectiveFamily.IsPure C 1 :=
    fun W hW => ⟨(hC W hW).1, (hC W hW).2.1⟩
  have hupperC := TrackA.poly_hilbert_projective_upper C 1 hCpure L
  have hupperCQ : (ProjectiveFamily.hilbert C L : ℚ) ≤
      ProjectiveFamily.degree C * (L + 1 : ℚ) := by simpa using hupperC
  have hupperCR : (ProjectiveFamily.hilbert C L : ℝ) ≤
      (ProjectiveFamily.degree C : ℝ) * (L + 1 : ℝ) := by exact_mod_cast hupperCQ
  have hlowerR : (c : ℝ) * (ProjectiveFamily.degree V : ℝ) * (L : ℝ)^h ≤
      (ProjectiveFamily.hilbert V L : ℝ) := by exact_mod_cast hlower
  have hmonoR : (ProjectiveFamily.hilbert V L : ℝ) ≤
      (ProjectiveFamily.hilbert C L : ℝ) := by exact_mod_cast hmono
  refine ⟨hlowerR.trans (hmonoR.trans hupperCR), ?_⟩
  intro p Q hQ E
  have hpoint := row_direction_rank_le p Q (ProjectiveFamily.locus V) hQ E
  have hupper := TrackA.poly_hilbert_projective_upper V h hpure E
  have hupperR : (ProjectiveFamily.hilbert V E : ℝ) ≤
      (ProjectiveFamily.degree V : ℝ) * ((E+h).choose h : ℝ) := by exact_mod_cast hupper
  exact (show (rowDirectionRank p Q E : ℝ) ≤ (ProjectiveFamily.hilbert V E : ℝ) by
    exact_mod_cast hpoint).trans hupperR
theorem covering_envelope_curve_family (d : ℕ) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ (C : ProjectiveFamily.Family d)
      (hC : TrackD.IsDirectionalFamily C) (L : ℕ) (hL : 1 ≤ L)
      (G : CoveringEnvelopeComponents C L),
      ProjectiveFamily.IsPure (envelopeDimensionPart G.components 1) 1 ∧
      TrackA.FromProjectiveLists (envelopeDimensionPart G.components 1) L ∧
      (ProjectiveFamily.degree (envelopeDimensionPart G.components 1) : ℝ) ≤
        Cf * (ProjectiveFamily.degree C : ℝ) := by
  classical
  obtain ⟨c, hc, hbounds⟩ := covering_envelope_component_rank d
  refine ⟨2 / c, by positivity, ?_⟩
  intro C hC L hL G
  let V := envelopeDimensionPart G.components 1
  have hpure : ProjectiveFamily.IsPure V 1 := by
    intro W hW
    obtain ⟨hWG, hdim⟩ := Finset.mem_filter.mp hW
    exact ⟨(G.spec W hWG).1, hdim⟩
  have hdefined : ProjectiveFamily.ComponentsDefinedInDegree V L := by
    obtain ⟨E, hE, hcomp⟩ := G.defined
    refine ⟨E, hE, ?_⟩
    intro W hW
    exact hcomp W (Finset.mem_filter.mp hW).1
  have hlists : TrackA.FromProjectiveLists V L := by
    refine ⟨1, fun _ => V, fun _ => L, ?_⟩
    constructor
    · intro a
      exact ⟨hL, hdefined⟩
    constructor
    · intro W
      simp
    · simp
  refine ⟨hpure, hlists, ?_⟩
  have hdegreeQ : 0 ≤ ProjectiveFamily.degree C := by
    unfold ProjectiveFamily.degree
    exact Finset.sum_nonneg (fun W _ => projective_degree_nonneg W)
  have hdegreeR : 0 ≤ (ProjectiveFamily.degree C : ℝ) := by exact_mod_cast hdegreeQ
  have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : 0 < (L : ℝ) := by linarith
  have hlow := (hbounds C hC L hL G 1).1
  simp only [pow_one] at hlow
  have htwo : (ProjectiveFamily.degree C : ℝ) * (L + 1 : ℝ) ≤
      (2 * (ProjectiveFamily.degree C : ℝ)) * (L : ℝ) := by nlinarith
  have hcancel : c * (ProjectiveFamily.degree V : ℝ) ≤
      2 * (ProjectiveFamily.degree C : ℝ) :=
    le_of_mul_le_mul_right (hlow.trans htwo) hLpos
  calc
    _ ≤ (2 * (ProjectiveFamily.degree C : ℝ)) / c :=
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hcancel)
    _ = _ := by ring
theorem covering_envelope_large_labels_small {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (S : LimitingSeparatedProfile regime)
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε)
    (u : ProfilePlateau S) (hu : u.val.val + 1 = d)
    (a b₀ κ m : ℝ) (hm : 0 < m)
    (ha : a ≤ profilePlateauLeft S u) (hκ : profilePlateauLeft S u - a ≤ κ)
    (hb₀ : profilePlateauLeft S u < b₀ ∧ b₀ < S.b u.val)
    (hcluster : (d : ℝ) * κ ≤ m / 4)
    (hendpoint : (d : ℝ) * (profileLastTime S - b₀) < m / 4)
    (hrank : DirectionRowRankMargin H a m) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p ∈ regime.P i, ∀ Q : Finset (RPoint d),
        DenseSurvivingDirectionRow H i (TrackD.toC p) Q 0 →
      ∀ G : CoveringEnvelopeComponents (F.family i p)
        ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width b₀⌋₊,
        ((coveringEnvelopeLargeLabels G (TrackD.toC p) Q).card : ℝ) ≤
          ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) := by
  classical
  obtain ⟨c, hc, hbounds⟩ := covering_envelope_component_rank d
  let c' : ℝ := c / (4 : ℝ)^d
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hmquarter : 0 < m / 4 := by positivity
  have hmhalf : 0 < m / 2 := by positivity
  have hindex : u.val.val = d - 1 := by omega
  have hfin : u.val = (⟨d - 1, by have := regime.dimension_ge_three; omega⟩ : Fin d) :=
    Fin.ext hindex
  have huLast : S.b u.val = profileLastTime S := by
    simpa only [profileLastTime] using congrArg S.b hfin
  obtain ⟨hz, hb⟩ := limiting_plateau_boundary S u b₀ hb₀
  intro ρ hρ
  let ρ' : ℝ := ρ / (d + 1 : ℝ)
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  filter_upwards [hrank ρ' hρ', target_test_degree S a, target_test_degree S b₀,
    target_absorb_lower_constant S c' (m / 4) hc' hmquarter,
    endpoint_rank_target_dominates_cones F S 1 (m / 2) b₀ (by norm_num) hmhalf
      (by simpa only [huLast] using hb₀.2) (by linarith)]
    with i hprior htesta htestb hconstant hdominates
  intro p hpP Q hrow G
  by_contra hnot
  have hlarge : ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤
      ((coveringEnvelopeLargeLabels G (TrackD.toC p) Q).card : ℝ) :=
    (lt_of_not_ge hnot).le
  obtain ⟨h, hh2, hhd, Q', hQ'large, hcard, hdirs⟩ :=
    covering_large_labels_dimension_group (by have := regime.dimension_ge_three; omega)
      G (TrackD.toC p) Q
  have hQ'Q : Q' ⊆ Q := hQ'large.trans (Finset.filter_subset _ _)
  have hQ'mass : ρ' * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q'.card := by
    have htotal := hlarge.trans hcard
    change (ρ / (d + 1 : ℝ)) *
      (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q'.card
    calc
      _ = (ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ)) /
          (d + 1 : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr
        (by simpa only [mul_comm] using htotal)
  obtain ⟨hp, htypical, hQ, hneq, hsurvives, _⟩ := hrow
  have hrow' : DenseSurvivingDirectionRow H i (TrackD.toC p) Q' ρ' :=
    ⟨hp, htypical, hQ'Q.trans hQ, fun q hq => hneq q (hQ'Q hq),
      fun q hq => hsurvives q (hQ'Q hq), hQ'mass⟩
  let x := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width b₀
  let y := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width a
  let L : ℕ := ⌊x⌋₊
  let E : ℕ := ⌊y⌋₊
  let V : ℝ := (ProjectiveFamily.degree (F.family i p) : ℝ) * (L + 1 : ℝ)
  have hL : 1 ≤ L := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr
    (by simpa only [Nat.cast_one] using htestb)
  have hdegreeQ : 0 ≤ ProjectiveFamily.degree (F.family i p) := by
    unfold ProjectiveFamily.degree
    exact Finset.sum_nonneg (fun W _ => projective_degree_nonneg W)
  have hdegreeR : 0 ≤ (ProjectiveFamily.degree (F.family i p) : ℝ) := by
    exact_mod_cast hdegreeQ
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hparts := hbounds (F.family i p) (F.directional i p hpP) L hL G h
  have hupper := hparts.2 (TrackD.toC p) Q' hdirs E
  have hborrow : c * (rowDirectionRank (TrackD.toC p) Q' E : ℝ) * (L : ℝ)^h ≤
      V * ((E+h).choose h : ℝ) := by
    calc
      _ ≤ c * ((ProjectiveFamily.degree (envelopeDimensionPart G.components h) : ℝ) *
          ((E+h).choose h : ℝ)) * (L : ℝ)^h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hc.le)
          (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (c * (ProjectiveFamily.degree (envelopeDimensionPart G.components h) : ℝ) *
          (L : ℝ)^h) * ((E+h).choose h : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hparts.1 (Nat.cast_nonneg _)
  have hcompare : c' * (rowDirectionRank (TrackD.toC p) Q' E : ℝ) * (x / y)^h ≤ V :=
    borrowed_floor_growth d h hhd c (rowDirectionRank (TrackD.toC p) Q' E) V x y
      hc.le (Nat.cast_nonneg _) hV htestb htesta hborrow
  have hstart := hprior (TrackD.toC p) Q' hrow'
  have hstep := direction_target_propagate_step (regime.B_pos i) (regime.A_pos i)
    (S.sequence.width_pos i).2.le ha hb₀.1.le hκ S.b u.val.val h u.val.isLt.le
    (by omega) hz hb hconstant hstart (by
      simpa only [E, x, y, TrackD.cfgB, Regime.B, Regime.N] using hcompare)
  have hstep' : profileDirectionRankTarget S i b₀ *
      Real.exp ((m - m / 4 - (d : ℝ) * κ) * (S.sequence.target i).width) ≤ V := by
    simpa only [profileDirectionRankTarget, TrackD.cfgB, Regime.B, Regime.N] using hstep
  have htarget : 0 ≤ profileDirectionRankTarget S i b₀ := by
    unfold profileDirectionRankTarget
    exact div_nonneg
      (mul_nonneg (TrackD.RankCore.sigma_nonneg (regime.B_pos i).le _ _ _)
        (TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _).le) (regime.A_pos i).le
  have hlower : profileDirectionRankTarget S i b₀ *
      Real.exp ((m / 2) * (S.sequence.target i).width) ≤ V :=
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
        (S.sequence.width_pos i).2.le)) htarget).trans hstep'
  have hfloor : (L : ℝ) ≤ x := Nat.floor_le (by dsimp [x]; linarith)
  have hupperV : V ≤ (F.delta i * regime.N i / regime.A i) * (x + 1) := by
    calc
      _ ≤ (ProjectiveFamily.degree (F.family i p) : ℝ) * (x + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hdegreeR
      _ ≤ _ := mul_le_mul_of_nonneg_right (F.degree i p hpP) (by dsimp [x]; linarith)
  have hstrict : V < profileDirectionRankTarget S i b₀ *
      Real.exp ((m / 2) * (S.sequence.target i).width) :=
    hupperV.trans_lt (by simpa only [one_mul, x] using hdominates)
  exact (not_lt_of_ge hlower) hstrict
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalNarrowInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def coveringProjectionFailures {j : ℕ} (D : TrackA.SeparatedDepthData regime j)
    (i : ℕ) (p : Point d) (Q : Finset (RPoint d))
    (C : ProjectiveFamily.Family d) (L : ℕ) : Finset (RPoint d) :=
  Q.filter fun q => ¬ (radialImage p (D.owner i (TrackD.toC q))).Subvariety
    (coveringDirectionEnvelope C L)
theorem row_envelope_sub_covering (p : Point d) (Q : Finset (RPoint d))
    (C : ProjectiveFamily.Family d) (L : ℕ)
    (hQ : rowDirections p Q ⊆ (ProjectiveFamily.locus C).points) :
    (rowDirectionEnvelope p Q L).Subvariety (coveringDirectionEnvelope C L) := by
  classical
  let Trow := rowDirections p Q
  let Tcover := (ProjectiveFamily.locus C).points
  let Erow := Bridges.homogeneousEquations Trow L
  let Ecover := Bridges.homogeneousEquations Tcover L
  let Vrow := rowDirectionEnvelope p Q L
  let Vcover := coveringDirectionEnvelope C L
  have hspec_row := (Bridges.projective_envelope d Trow L).choose_spec
  have hspec_cover := (Bridges.projective_envelope d Tcover L).choose_spec
  have hVrow : Vrow.points = {z | ∀ f ∈ Erow, MvPolynomial.eval z.rep f = 0} := hspec_row.1
  have hVcover : Vcover.points = {z | ∀ f ∈ Ecover, MvPolynomial.eval z.rep f = 0} :=
    hspec_cover.1
  have hEsub : Ecover ⊆ Erow := by
    intro f hf
    obtain ⟨hfhom, hfvan⟩ := hf
    refine ⟨hfhom, ?_⟩
    intro v hv
    obtain ⟨hv0, hp_row⟩ := hv
    have hp_cover : Projectivization.mk ℂ v hv0 ∈ Tcover := hQ hp_row
    exact hfvan v ⟨hv0, hp_cover⟩
  have hPsub : Vrow.points ⊆ Vcover.points := by
    intro z hz
    have hzrow : z ∈ {z | ∀ f ∈ Erow, MvPolynomial.eval z.rep f = 0} :=
      hVrow ▸ hz
    rw [hVcover]
    intro f hf
    exact hzrow f (hEsub hf)
  have hrep_sub : ProjectiveVariety.nonzeroRepresentatives Vrow.points ⊆
      ProjectiveVariety.nonzeroRepresentatives Vcover.points := by
    intro v hv
    obtain ⟨hv0, hp⟩ := hv
    exact ⟨hv0, hPsub hp⟩
  show Vcover.ideal ≤ Vrow.ideal
  have hVrow_eq : Vrow.ideal = ProjectiveVariety.vanishingIdeal Vrow.points :=
    (ProjectiveVariety.vanishingIdeal_points Vrow).symm
  have hVcover_eq : Vcover.ideal = ProjectiveVariety.vanishingIdeal Vcover.points :=
    (ProjectiveVariety.vanishingIdeal_points Vcover).symm
  rw [hVrow_eq, hVcover_eq]
  exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrep_sub
theorem narrow_final_plateau_ineligible (S : LimitingSeparatedProfile regime)
    (hnarrow : Tendsto (fun i => (S.sequence.source i).width /
      (S.sequence.target i).width) atTop (𝓝 0))
    (u : ProfilePlateau S) (hu : u.val.val + 1 = d) :
    ¬ StrictPlateauEligible S u := by
  intro hElig
  unfold StrictPlateauEligible at hElig
  have hnotlt : ¬ (u.val.val + 1 < d) := by omega
  rcases hElig with hlt | hwide
  · exact hnotlt hlt
  ·
    have hprod : Tendsto
        (fun i => (S.sequence.source i).width / (S.sequence.target i).width *
          ((S.sequence.target i).width / (S.sequence.source i).width))
        atTop (𝓝 (0 * 0)) :=
      hnarrow.mul hwide
    simp only [zero_mul] at hprod
    have hone : (fun i => (S.sequence.source i).width / (S.sequence.target i).width *
          ((S.sequence.target i).width / (S.sequence.source i).width)) =
        fun _ => (1 : ℝ) := by
      funext i
      have hs : (S.sequence.source i).width ≠ 0 :=
        ne_of_gt (S.sequence.width_pos i).1
      have ht : (S.sequence.target i).width ≠ 0 :=
        ne_of_gt (S.sequence.width_pos i).2
      field_simp
    rw [hone] at hprod
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hprod hconst
    exact zero_ne_one h01
def HomogeneousCurveRegularityCertificate {n : ℕ}
    (F bad : ProjectiveFamily.Family (n + 1)) (E : List (Poly (n + 1)))
    (g : Poly (n + 1)) (C D : ℕ) : Prop :=
  CurveRegularityCertificate F bad E g C D ∧
  g.IsHomogeneous ((n - 1) * (D - 1)) ∧
  g ∈ Submodule.span ℂ (TrackA.jacobianMinors E (n - 1))
theorem homogeneous_curve_regularity_budget (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : ProjectiveFamily.Family (n + 1)) (L D : ℕ),
      ProjectiveFamily.IsPure F 1 → 1 ≤ L → TrackA.FromProjectiveLists F L → C * L ≤ D →
      ∀ (Cf Cr δ a η s : ℝ), 0 < Cf → 0 < Cr → 0 ≤ δ → 0 ≤ a →
      (ProjectiveFamily.degree F : ℝ) ≤ Cf * δ * a →
      (L : ℝ) / (D : ℝ) ≤ Cr * Real.exp (-η * s) →
      ∃ (bad : ProjectiveFamily.Family (n + 1)) (E : List (Poly (n + 1))) (g : Poly (n + 1)),
        HomogeneousCurveRegularityCertificate F bad E g C D ∧
        (ProjectiveFamily.degree bad : ℝ) ≤
          ((C : ℝ) * Cf * Cr) * δ * a * Real.exp (-η * s) := by
  obtain ⟨C, hC, hregular⟩ := TrackA.poly_regularity_projective n
  refine ⟨C, hC, ?_⟩
  intro F L D hF hL hLists hD Cf Cr δ a η s hCf hCr hδ ha hdegree hratio
  obtain ⟨bad, E, g, hbad, hdegBad, hE, hgDeg, hgHom, hgSpan, hgGood, hGerm⟩ :=
    hregular F 1 L D hn hF hL hLists hD
  refine ⟨bad, E, g, ⟨⟨hbad, hE, hgDeg, hgGood, ?_⟩, hgHom, hgSpan⟩, ?_⟩
  · intro p hp hgp
    simpa only [Nat.cast_ofNat, Nat.reduceAdd] using hGerm p hp hgp
  · have hdeg : (ProjectiveFamily.degree bad : ℝ) ≤
        (C : ℝ) * (ProjectiveFamily.degree F : ℝ) * (L : ℝ) / (D : ℝ) := by
      exact_mod_cast hdegBad
    have hC₀ : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have hratio₀ : 0 ≤ (L : ℝ) / (D : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      _ ≤ (C : ℝ) * (ProjectiveFamily.degree F : ℝ) * ((L : ℝ) / (D : ℝ)) := by
        simpa only [mul_div_assoc] using hdeg
      _ ≤ (C : ℝ) * (Cf * δ * a) * ((L : ℝ) / (D : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdegree hC₀) hratio₀
      _ ≤ (C : ℝ) * (Cf * δ * a) * (Cr * Real.exp (-η * s)) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
structure FinalNarrowBatchData {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    [Fintype (ProfilePlateau S)] where
  finalPlateau : ProfilePlateau S
  final_index : finalPlateau.val.val + 1 = d
  a : ℝ
  b₀ : ℝ
  b_eq : ℝ
  b_test : ℝ
  κ : ℝ
  m : ℝ
  ε : ℝ
  margin_pos : 0 < m
  epsilon_pos : 0 < ε
  epsilon_gap : ε < b_eq - b₀
  before : a ≤ profilePlateauLeft S finalPlateau
  cluster_gap : profilePlateauLeft S finalPlateau - a ≤ κ
  cluster_loss : (d : ℝ) * κ ≤ m / 4
  plateau_time : profilePlateauLeft S finalPlateau < b₀ ∧ b₀ < S.b finalPlateau.val
  reserved_times : b₀ < b_eq ∧ b_eq < b_test ∧ b_test < S.b finalPlateau.val
  endpoint_gap : (d : ℝ) * (profileLastTime S - b₀) < m / 4
  kind : ProfilePlateau S → DepthRateKind
  kind_allowed : ∀ u, profileDepthRateAllowed S u.val.val u.val.isLt (kind u)
  final_rate : kind finalPlateau = .narrow
  H : ProfileDepthBatchData T S id kind (fun _ => ε)
  preceding_rank : DirectionRowRankMargin H a m
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalNarrowBatch
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem selected_final_narrow_batch {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    [Fintype (ProfilePlateau S)]
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i}) :
    Nonempty (FinalNarrowBatchData T S) := by
  classical
  obtain ⟨hnarrow, hopen⟩ := separated_profile_forces_narrow_final_curve T S hsource htarget
  let u : ProfilePlateau S :=
    ⟨⟨d - 1, by have := regime.dimension_ge_three; omega⟩,
      ⟨by change 1 ≤ d - 1; have := regime.dimension_ge_three; omega,
        by simpa using hopen⟩⟩
  have hu : u.val.val + 1 = d := by dsimp [u]; have := regime.dimension_ge_three; omega
  have huLast : S.b u.val = profileLastTime S := rfl
  obtain ⟨η, originalKind, hη, hallowed, hlogs⟩ := exists_uniform_plateau_rate_margin S
  obtain ⟨κ₀, hκ₀, hfirst, _, _⟩ := S.balance
  let m₀ : ℝ := min (η / 2) (-S.b ⟨0, by have := regime.dimension_ge_three; omega⟩)
  have hm₀ : 0 < m₀ := lt_min (by positivity) (by linarith)
  have hmη : m₀ ≤ η / 2 := min_le_left _ _
  have hmfirst : m₀ ≤ -S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ :=
    min_le_right _ _
  obtain ⟨hpositive, hfour, _⟩ := plateau_rank_margin_bounds (d := d) m₀ hm₀
  let q : ℝ := plateauRankMargin m₀ d
  have hq : 0 < q := (hpositive d).1
  have hfourq : 4 * q ≤ m₀ := by
    have hh := hfour 0 d (by have := regime.dimension_ge_three; omega)
    simpa only [q, plateauRankMargin, pow_zero, div_one] using hh
  let κ : ℝ := q / (d + 1 : ℝ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨a, ha, hcluster, hprevious⟩ := exists_preceding_open_test S u κ hκ
  obtain ⟨b₀, hb₀l, hb₀r, hendpoint⟩ := exists_final_testing_time S u huLast
    (2 * q) (by positivity)
  let b_eq : ℝ := (b₀ + S.b u.val) / 2
  let b_test : ℝ := (b_eq + S.b u.val) / 2
  have htimes : b₀ < b_eq ∧ b_eq < b_test ∧ b_test < S.b u.val := by
    dsimp [b_eq, b_test]
    constructor
    · linarith
    constructor <;> linarith
  have hgap : 0 < b_eq - b₀ := sub_pos.mpr htimes.1
  let ε : ℝ := min (η / 8) ((b_eq - b₀) / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεsmall : ε ≤ η / 4 := by
    have hle : ε ≤ η / 8 := min_le_left _ _
    linarith
  have hεgap : ε < b_eq - b₀ := by
    have hle : ε ≤ (b_eq - b₀) / 2 := min_le_right _ _
    linarith
  let kind (v : ProfilePlateau S) : DepthRateKind :=
    if StrictPlateauEligible S v then originalKind v else .narrow
  have hkind : ∀ v, profileDepthRateAllowed S v.val.val v.val.isLt (kind v) := by
    intro v
    by_cases hv : StrictPlateauEligible S v
    · simpa only [kind, if_pos hv] using hallowed v
    · simpa only [kind, if_neg hv, profileDepthRateAllowed] using hnarrow
  have hkindfinal : kind u = .narrow := by
    simp only [kind, if_neg (narrow_final_plateau_ineligible S hnarrow u hu)]
  obtain ⟨H⟩ := selected_profile_depth_batch T S hsource htarget
    (id : ProfilePlateau S → ProfilePlateau S) kind (fun _ => ε) (fun _ => hε) hkind
  have hlogs' : ∀ v, StrictPlateauEligible S (id v) →
      profileRateEndpointLog S (id v) (kind v) ≤ -η := by
    intro v hv
    change StrictPlateauEligible S v at hv
    change profileRateEndpointLog S v (kind v) ≤ -η
    simpa only [kind, if_pos hv] using hlogs v hv
  have hind := separated_direction_rank_induction S H (fun v => ⟨v, rfl⟩)
    η m₀ hη hm₀ hmη hmfirst (fun _ => ⟨hε, hεsmall⟩) hlogs'
  have htarget (i : ℕ) (t : ℝ) : 0 ≤ profileDirectionRankTarget S i t := by
    unfold profileDirectionRankTarget
    exact div_nonneg
      (mul_nonneg (TrackD.RankCore.sigma_nonneg (regime.B_pos i).le _ _ _)
        (TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _).le) (regime.A_pos i).le
  have hmono {t x y : ℝ} (hxy : x ≤ y) (h : DirectionRowRankMargin H t y) :
      DirectionRowRankMargin H t x := by
    intro ρ hρ
    filter_upwards [h ρ hρ] with i hi
    intro p Q hrow
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy (S.sequence.width_pos i).2.le))
      (htarget i t)).trans (hi p Q hrow)
  have hprior : DirectionRowRankMargin H a (4 * q) := by
    rcases hprevious with hinitial | ⟨v, hvu, hv, hav, hav'⟩
    · have hfoura : 4 * q ≤ -a := by linarith
      intro ρ hρ
      filter_upwards [initial_direction_rank_full S a hinitial ρ hρ,
        initial_profile_rank_margin S a hinitial] with i hfull hmargin
      intro p Q hrow
      obtain ⟨hp, htypical, hQ, hneq, hsurvives, hdense⟩ := hrow
      have hcard : ρ * ((S.sequence.target i).pts.card : ℝ) ≤ Q.card := by
        simpa only [Finset.card_image_of_injective _ profile_toC_injective] using hdense
      rw [hfull p Q hQ hneq hcard]
      exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfoura
          (S.sequence.width_pos i).2.le)) (htarget i a)).trans hmargin
    · apply hmono (by simpa only [q] using hfour v.val.val d v.val.isLt)
      exact hind v hv a ⟨hav, hav'⟩
  have hclusterLoss : (d : ℝ) * κ ≤ (4 * q) / 4 := by
    have hden : 0 < (d + 1 : ℝ) := by positivity
    have heq : κ * (d + 1 : ℝ) = q := by
      dsimp [κ]
      exact div_mul_cancel₀ _ hden.ne'
    nlinarith
  refine ⟨{
    finalPlateau := u
    final_index := hu
    a := a
    b₀ := b₀
    b_eq := b_eq
    b_test := b_test
    κ := κ
    m := 4 * q
    ε := ε
    margin_pos := by positivity
    epsilon_pos := hε
    epsilon_gap := hεgap
    before := ha.le
    cluster_gap := hcluster
    cluster_loss := hclusterLoss
    plateau_time := ⟨hb₀l, hb₀r⟩
    reserved_times := htimes
    endpoint_gap := by linarith
    kind := kind
    kind_allowed := hkind
    final_rate := hkindfinal
    H := H
    preceding_rank := hprior }⟩
theorem final_narrow_large_labels_small {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {S : LimitingSeparatedProfile regime}
    [Fintype (ProfilePlateau S)] (K : FinalNarrowBatchData T S) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p ∈ regime.P i, ∀ Q : Finset (RPoint d),
        DenseSurvivingDirectionRow K.H i (TrackD.toC p) Q 0 →
      ∀ G : CoveringEnvelopeComponents (F.family i p)
        ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀⌋₊,
        ((coveringEnvelopeLargeLabels G (TrackD.toC p) Q).card : ℝ) ≤
          ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) := by
  exact covering_envelope_large_labels_small S K.H K.finalPlateau K.final_index
    K.a K.b₀ K.κ K.m K.margin_pos K.before K.cluster_gap K.plateau_time
    K.cluster_loss K.endpoint_gap K.preceding_rank
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalCurvePlacement
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem covering_projection_failures_small (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (D : TrackA.SeparatedDepthData regime u.val.val)
    (hD : DepthFromProfile S D) (τ : ℝ)
    (hτ : profilePlateauLeft S u < τ ∧ τ < S.b u.val) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p : Point d, ∀ Q : Finset (RPoint d), Q ⊆ (S.sequence.target i).pts →
        (∀ q ∈ Q, TrackD.toC q ≠ p) → ∀ C : ProjectiveFamily.Family d,
        rowDirections p Q ⊆ (ProjectiveFamily.locus C).points →
        ((coveringProjectionFailures D i p Q C
          ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊).card : ℝ)
          ≤ ρ * (S.sequence.target i).pts.card := by
  classical
  intro ρ hρ
  filter_upwards [direction_envelope_failures_small S u D hD τ (by
    simpa only [profilePlateauLeft] using hτ) ρ hρ] with i hi
  intro p Q hQ hneq C hcover
  let L : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
  have henv := row_envelope_sub_covering p Q C L hcover
  have hsub : coveringProjectionFailures D i p Q C L ⊆ directionEnvelopeFailures D i p Q L := by
    intro q hq
    obtain ⟨hqQ, houtside⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨hqQ, ?_⟩
    intro hinside
    apply houtside
    exact le_trans henv hinside
  have hcard : ((coveringProjectionFailures D i p Q C L).card : ℝ) ≤
      ((directionEnvelopeFailures D i p Q L).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hi p Q hQ hneq)
theorem covering_retained_curve_members {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (S : LimitingSeparatedProfile regime)
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (a : α)
    (hlast : (plateau a).val.val + 1 = d) (τ : ℝ) :
    ∀ᶠ i in atTop, ∀ p : Point d, ∀ Q : Finset (RPoint d),
      DenseSurvivingDirectionRow H i p Q 0 → ∀ C : ProjectiveFamily.Family d,
      ∀ G : CoveringEnvelopeComponents C
        ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊,
      ∀ q ∈ Q,
        q ∉ coveringProjectionFailures (H.data (plateau a)) i p Q C
          ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊ →
        q ∉ coveringEnvelopeLargeLabels G p Q →
        radialImage p ((H.data (plateau a)).owner i (TrackD.toC q)) ∈
          envelopeDimensionPart G.components 1 := by
  classical
  let D := H.data (plateau a)
  have hfrom := H.from_profile (plateau a)
  filter_upwards [H.batch.dimension] with i hdim
  intro p Q hrow C G q hq hcapture hlarge
  obtain ⟨hp, htypical, hQ, hneq, hsurvives, _⟩ := hrow
  have hqTarget : TrackD.toC q ∈ (S.sequence.target i).pts.image TrackD.toC :=
    Finset.mem_image.mpr ⟨q, hQ hq, rfl⟩
  have hqD : TrackD.toC q ∈ D.targets i := by
    rw [(hfrom.2.2.2 i).2.1]
    exact hqTarget
  have hretained : D.owner i (TrackD.toC q) ∈ D.retained i (H.batch.bad a i) p :=
    H.batch.owner_retained i p (TrackD.toC q) hqTarget (hsurvives q hq) a
  let W := radialImage p (D.owner i (TrackD.toC q))
  have hWdim : W.dimension = 1 := by
    have hh := hdim a p hp htypical _ hretained
    have heq : d - (plateau a).val.val = 1 := by omega
    simpa only [heq] using hh
  have hW : W.IsIrreducible := radialImage_irreducible p _
    (D.carrier_pure i _ (D.owner_member i _ hqD)).1
    ⟨TrackD.toC q, D.owner_contains i _ hqD, hneq q hq⟩
  have hWenv : W.Subvariety (coveringDirectionEnvelope C
      ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊) := by
    by_contra houtside
    exact hcapture (Finset.mem_filter.mpr ⟨hq, houtside⟩)
  obtain ⟨V, hVG, hWV, hdimWV, hequal⟩ := Request.projective_irreducible_container
    _ G.components (fun V hV => (G.spec V hV).1) G.locus W hW hWenv
  let z := radialProjection p (TrackD.toC q) (hneq q hq)
  have hzW : z ∈ W.points := ProjectiveVariety.subset_closure _
    ⟨TrackD.toC q, D.owner_contains i _ hqD, hneq q hq, rfl⟩
  have hzV : z ∈ V.points := by
    intro x hx he f hf
    exact hzW x hx he f (hWV hf)
  have hVsmall : ¬ 2 ≤ V.dimension := by
    intro hVlarge
    exact hlarge (Finset.mem_filter.mpr ⟨hq,
      ⟨hneq q hq, V, hVG, hVlarge, hzV⟩⟩)
  have hVdim : V.dimension = 1 := by omega
  have hWVeq : W = V := hequal (hWdim.trans hVdim.symm)
  change W ∈ envelopeDimensionPart G.components 1
  rw [hWVeq]
  exact Finset.mem_filter.mpr ⟨hVG, hVdim⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalRegularityInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def realCenter (p : Point d) : RPoint d := WithLp.toLp 2 (fun k => (p k).re)
def finalNarrowTestDegree {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {S : LimitingSeparatedProfile regime}
    [Fintype (ProfilePlateau S)] (K : FinalNarrowBatchData T S) (τ : ℝ) (i : ℕ) : ℕ :=
  ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
theorem final_narrow_regularization_degrees {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {S : LimitingSeparatedProfile regime}
    [Fintype (ProfilePlateau S)] (K : FinalNarrowBatchData T S) (C : ℕ) :
    ∀ᶠ i in atTop,
      1 ≤ finalNarrowTestDegree K K.b₀ i ∧
      C * finalNarrowTestDegree K K.b₀ i ≤ finalNarrowTestDegree K K.b_eq i ∧
      (finalNarrowTestDegree K K.b₀ i : ℝ) / (finalNarrowTestDegree K K.b_eq i : ℝ) ≤
        4 * Real.exp (-(K.b_eq - K.b₀) * (S.sequence.target i).width) := by
  have hlt : K.b₀ < K.b_eq := K.reserved_times.1
  have heta : (0 : ℝ) < K.b_eq - K.b₀ := sub_pos.mpr hlt
  have hs_grows := S.sequence.target_grows
  have hT0_ge1 : ∀ᶠ i in atTop, 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width K.b₀ :=
    target_test_degree S K.b₀
  have hshift : ∀ i, TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width K.b_eq =
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀ *
        Real.exp ((K.b_eq - K.b₀) * (S.sequence.target i).width) := by
    intro i
    exact TrackD.RankCore.testDeg_shift _ _ _ _
  have hrounded := eventually_rounded_test_degrees C
    (fun i => (S.sequence.target i).width)
    (fun i => TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀)
    (fun i => TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b_eq)
    (K.b_eq - K.b₀) hs_grows heta hT0_ge1 hshift
  have hs_pos_all : ∀ i, (0 : ℝ) < (S.sequence.target i).width :=
    fun i => (S.sequence.width_pos i).2
  filter_upwards [hrounded, hT0_ge1] with i hround hT0
  obtain ⟨hceil1, hceil_thresh, hceil_ratio⟩ := hround
  have hT0_nonneg : (0 : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width K.b₀ :=
    le_trans (by norm_num) hT0
  have hfloor_ge1 : 1 ≤ finalNarrowTestDegree K K.b₀ i := by
    unfold finalNarrowTestDegree
    have hmono := Nat.floor_mono hT0
    simpa using hmono
  have hfloor_le_ceil : (finalNarrowTestDegree K K.b₀ i : ℝ) ≤
      (⌈TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀⌉₊ : ℝ) := by
    unfold finalNarrowTestDegree
    have hfl : (⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
          (S.sequence.target i).width K.b₀⌋₊ : ℝ) ≤
        TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀ :=
      Nat.floor_le hT0_nonneg
    have hce : TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀ ≤
        (⌈TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀⌉₊ : ℝ) :=
      Nat.le_ceil (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀)
    exact hfl.trans hce
  have hBpos : (0 : ℝ) < TrackD.cfgB (regime.P i) := by
    unfold TrackD.cfgB
    exact Real.rpow_pos_of_pos (regime.N_pos i) _
  have hL1_pos : (0 : ℝ) < (finalNarrowTestDegree K K.b_eq i : ℝ) := by
    have hT1_ge1 : (1 : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width K.b_eq := by
      have hmono := TrackD.RankCore.testDeg_mono hBpos.le (hs_pos_all i).le hlt.le
      exact hT0.trans hmono
    unfold finalNarrowTestDegree
    have hmono := Nat.floor_mono hT1_ge1
    have h1 : (1 : ℕ) ≤ ⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width K.b_eq⌋₊ := by simpa using hmono
    have h1R : (1 : ℝ) ≤ (⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width K.b_eq⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hthresh : C * finalNarrowTestDegree K K.b₀ i ≤
      finalNarrowTestDegree K K.b_eq i := by
    have hreal : (C : ℝ) * (finalNarrowTestDegree K K.b₀ i : ℝ) ≤
        (finalNarrowTestDegree K K.b_eq i : ℝ) := by
      calc (C : ℝ) * (finalNarrowTestDegree K K.b₀ i : ℝ)
          ≤ (C : ℝ) * (⌈TrackD.testDeg (TrackD.cfgB (regime.P i))
              (S.sequence.target i).width K.b₀⌉₊ : ℝ) :=
            mul_le_mul_of_nonneg_left hfloor_le_ceil (Nat.cast_nonneg _)
        _ ≤ (⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
              (S.sequence.target i).width K.b_eq⌋₊ : ℝ) := by
            exact_mod_cast hceil_thresh
        _ = (finalNarrowTestDegree K K.b_eq i : ℝ) := rfl
    have hnat : C * finalNarrowTestDegree K K.b₀ i ≤
        finalNarrowTestDegree K K.b_eq i := by
      exact_mod_cast hreal
    exact hnat
  have hratio : (finalNarrowTestDegree K K.b₀ i : ℝ) /
        (finalNarrowTestDegree K K.b_eq i : ℝ) ≤
      4 * Real.exp (-(K.b_eq - K.b₀) * (S.sequence.target i).width) := by
    have hle : (finalNarrowTestDegree K K.b₀ i : ℝ) /
          (finalNarrowTestDegree K K.b_eq i : ℝ) ≤
        (⌈TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width K.b₀⌉₊ : ℝ) /
          (⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
            (S.sequence.target i).width K.b_eq⌋₊ : ℝ) := by
      apply div_le_div_of_nonneg_right _ hL1_pos.le
      · exact hfloor_le_ceil
    exact hle.trans hceil_ratio
  exact ⟨hfloor_ge1, hthresh, hratio⟩
theorem final_narrow_depth_lower {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {S : LimitingSeparatedProfile regime}
    [Fintype (ProfilePlateau S)] (K : FinalNarrowBatchData T S) :
    let D := K.H.data K.finalPlateau
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p ∈ D.centers i, p ∉ K.H.batch.badCenters i →
      ∀ J : AffineFamily.Family d, J ⊆ D.retained i (K.H.batch.bad K.finalPlateau i) p →
        ρ * ((D.targets i).card : ℝ) ≤ D.submass i J →
        D.degreeBudget i / D.narrowRate i * Real.exp (-K.ε * D.s i) ≤
          (ProjectiveFamily.degree (TrackA.projectedFamily p J) : ℝ) := by
  intro D ρ hρ
  have hfrom : DepthFromProfile S D := K.H.from_profile K.finalPlateau
  have hRate : ∀ i, profileDepthRate S K.finalPlateau.val.val (K.kind K.finalPlateau) i =
      D.narrowRate i := by
    intro i
    rw [K.final_rate]
    unfold profileDepthRate TrackA.SeparatedDepthData.narrowRate
    rw [hfrom.1, hfrom.2.2.1]
  have hcenters : ∀ i, D.centers i =
      (S.sequence.source i).pts.image TrackD.toC := fun i => (hfrom.2.2.2 i).1
  have htargets : ∀ i, D.targets i =
      (S.sequence.target i).pts.image TrackD.toC := fun i => (hfrom.2.2.2 i).2.1
  have hdeg := K.H.batch.degree ρ hρ
  filter_upwards [hdeg] with i hi
  intro p hp hnot J hJ hmass
  have hp' : p ∈ (S.sequence.source i).pts.image TrackD.toC := by
    rw [← hcenters i]
    exact hp
  have hmass' : ρ * ((((S.sequence.target i).pts.image TrackD.toC).card : ℕ) : ℝ) ≤
      D.submass i J := by
    rw [← htargets i]
    exact hmass
  have hi' := hi K.finalPlateau p hp' hnot J hJ hmass'
  have hRw : D.degreeBudget i /
        profileDepthRate S K.finalPlateau.val.val (K.kind K.finalPlateau) i *
        Real.exp (-K.ε * D.s i) ≤
        (ProjectiveFamily.degree (TrackA.projectedFamily p J) : ℝ) := by
    have h1 := hi'
    simpa using h1
  rw [hRate i] at hRw
  exact hRw
theorem homogeneous_final_curve_regularity (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℕ, 0 < C ∧
      ∀ {j : ℕ} {regime : Regime (n + 1)}
        (D : TrackA.SeparatedDepthData regime j) (hlast : j + 1 = n + 1)
        (Cf Cr ε η : ℝ), 0 < Cf → 0 < Cr → ε < η →
      ∀ (bad : ℕ → Finset (Point (n + 1) × AffineVariety (n + 1)))
        (badCenters : ℕ → Finset (Point (n + 1))),
        (∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
          ∀ p ∈ D.centers i, p ∉ badCenters i →
          ∀ J : AffineFamily.Family (n + 1), J ⊆ D.retained i (bad i) p →
            ρ * ((D.targets i).card : ℝ) ≤ D.submass i J →
            D.degreeBudget i / D.narrowRate i * Real.exp (-ε * D.s i) ≤
              (ProjectiveFamily.degree (TrackA.projectedFamily p J) : ℝ)) →
      ∀ (δ : ℕ → ℝ), (∀ᶠ i in atTop, 0 ≤ δ i ∧ δ i ≤ 1) →
      ∀ (L T : ℕ → ℕ) (F : ℕ → Point (n + 1) → ProjectiveFamily.Family (n + 1)),
        (∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ badCenters i →
          ProjectiveFamily.IsPure (F i p) 1 ∧ 1 ≤ L i ∧
          TrackA.FromProjectiveLists (F i p) (L i) ∧ C * L i ≤ T i ∧
          (ProjectiveFamily.degree (F i p) : ℝ) ≤ Cf * δ i * (regime.N i / regime.A i) ∧
          (L i : ℝ) / (T i : ℝ) ≤ Cr * Real.exp (-η * D.s i)) →
      ∃ (badFamily : ℕ → Point (n + 1) → ProjectiveFamily.Family (n + 1))
        (E : ℕ → Point (n + 1) → List (Poly (n + 1)))
        (g : ℕ → Point (n + 1) → Poly (n + 1)),
        (∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ badCenters i →
          HomogeneousCurveRegularityCertificate (F i p) (badFamily i p) (E i p) (g i p) C (T i) ∧
          (ProjectiveFamily.degree (badFamily i p) : ℝ) ≤
            ((C : ℝ) * Cf * Cr) * δ i * (regime.N i / regime.A i) *
              Real.exp (-η * D.s i)) ∧
        Framework.UniformLittleO
          (fun i => {p : Point (n + 1) // p ∈ D.centers i ∧ p ∉ badCenters i})
          (fun i p => (((D.targets i).filter (fun q => D.owner i q ∈
            exceptional_carriers D i (bad i) p.val (badFamily i p.val))).card : ℝ))
          (fun i _ => (D.targets i).card) := by
  classical
  obtain ⟨C, hC, hregular⟩ := homogeneous_curve_regularity_budget n hn
  refine ⟨C, hC, ?_⟩
  intro j regime D hlast Cf Cr ε η hCf hCr hgap bad badCenters hlower δ hδ L T F hF
  let Q := fun i p =>
    ProjectiveFamily.IsPure (F i p) 1 ∧ 1 ≤ L i ∧
    TrackA.FromProjectiveLists (F i p) (L i) ∧ C * L i ≤ T i ∧
    (ProjectiveFamily.degree (F i p) : ℝ) ≤ Cf * δ i * (regime.N i / regime.A i) ∧
    (L i : ℝ) / (T i : ℝ) ≤ Cr * Real.exp (-η * D.s i) ∧ 0 ≤ δ i
  have hchoices : ∀ i p,
      ∃ (badF : ProjectiveFamily.Family (n + 1)) (E : List (Poly (n + 1))) (g : Poly (n + 1)),
        Q i p → HomogeneousCurveRegularityCertificate (F i p) badF E g C (T i) ∧
          (ProjectiveFamily.degree badF : ℝ) ≤
            ((C : ℝ) * Cf * Cr) * δ i * (regime.N i / regime.A i) *
              Real.exp (-η * D.s i) := by
    intro i p
    by_cases hQ : Q i p
    · obtain ⟨hpure, hL, hlists, hT, hdegree, hratio, hδ₀⟩ := hQ
      obtain ⟨badF, E, g, hcert, hbound⟩ :=
        hregular (F i p) (L i) (T i) hpure hL hlists hT
          Cf Cr (δ i) (regime.N i / regime.A i) η (D.s i)
          hCf hCr hδ₀ (div_pos (regime.N_pos i) (regime.A_pos i)).le hdegree hratio
      exact ⟨badF, E, g, fun _ => ⟨hcert, hbound⟩⟩
    · exact ⟨∅, [], 0, fun h => (hQ h).elim⟩
  choose badFamily E g hchoice using hchoices
  have hcert : ∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ badCenters i →
      HomogeneousCurveRegularityCertificate (F i p) (badFamily i p) (E i p) (g i p) C (T i) ∧
      (ProjectiveFamily.degree (badFamily i p) : ℝ) ≤
        ((C : ℝ) * Cf * Cr) * δ i * (regime.N i / regime.A i) * Real.exp (-η * D.s i) := by
    filter_upwards [hF, hδ] with i hi hδi
    intro p hp hgood
    obtain ⟨hpure, hL, hlists, hT, hdegree, hratio⟩ := hi p hp hgood
    exact hchoice i p ⟨hpure, hL, hlists, hT, hdegree, hratio, hδi.1⟩
  refine ⟨badFamily, E, g, hcert, ?_⟩
  have hupper : ∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ badCenters i →
      (ProjectiveFamily.degree (badFamily i p) : ℝ) ≤
        ((C : ℝ) * Cf * Cr) * δ i * (regime.N i / regime.A i) * Real.exp (-η * D.s i) := by
    filter_upwards [hcert] with i hi
    exact fun p hp hgood => (hi p hp hgood).2
  have hmass := final_narrow_exceptional_mass D hlast ((C : ℝ) * Cf * Cr) ε η
    (by positivity) hgap bad badCenters hlower δ hδ badFamily hupper
  simpa only [submass_eq_assigned_card] using hmass
def properMinorZeroTargets {j : ℕ} (D : TrackA.SeparatedDepthData regime j)
    (i : ℕ) (p : Point d) (Q : Finset (RPoint d)) (g : Poly d) : Finset (RPoint d) :=
  Q.filter fun q => g ∉ (radialImage p (D.owner i (TrackD.toC q))).ideal ∧
    MvPolynomial.eval (TrackD.toC q - p) g = 0
theorem retained_minor_label_nonzero {j r : ℕ}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) (p : Point d)
    (Q : Finset (RPoint d)) (g : Poly d) (hg : g.IsHomogeneous r)
    (q : RPoint d) (hq : q ∈ Q) (hneq : TrackD.toC q ≠ p)
    (hproper : g ∉ (radialImage p (D.owner i (TrackD.toC q))).ideal)
    (hzero : q ∉ properMinorZeroTargets D i p Q g) :
    MvPolynomial.eval (radialProjection p (TrackD.toC q) hneq).rep g ≠ 0 := by
  have hv : TrackD.toC q - p ≠ 0 := sub_ne_zero.mpr hneq
  have heval_ne : MvPolynomial.eval (TrackD.toC q - p) g ≠ 0 := by
    intro heq
    apply hzero
    rw [properMinorZeroTargets, Finset.mem_filter]
    exact ⟨hq, hproper, heq⟩
  have hiff := Bridges.homogeneous_eval_zero_mk_iff g hg (TrackD.toC q - p) hv
  have hproj : radialProjection p (TrackD.toC q) hneq =
      Projectivization.mk ℂ (TrackD.toC q - p) hv := rfl
  rw [hproj]
  intro hrep0
  exact heval_ne (hiff.mp hrep0)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalNarrowRegularity
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem selected_final_narrow_regularity {n : ℕ} {regime : Regime (n + 1)}
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {S : LimitingSeparatedProfile regime} [Fintype (ProfilePlateau S)]
    (K : FinalNarrowBatchData T S)
    (G : ∀ i p, CoveringEnvelopeComponents (F.family i (realCenter p))
      (finalNarrowTestDegree K K.b₀ i)) :
    let D := K.H.data K.finalPlateau
    ∃ C : ℕ, 0 < C ∧
      ∃ (badFamily : ℕ → Point (n + 1) → ProjectiveFamily.Family (n + 1))
        (E : ℕ → Point (n + 1) → List (Poly (n + 1)))
        (g : ℕ → Point (n + 1) → Poly (n + 1)),
        (∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ K.H.batch.badCenters i →
          HomogeneousCurveRegularityCertificate (envelopeDimensionPart (G i p).components 1)
            (badFamily i p) (E i p) (g i p) C (finalNarrowTestDegree K K.b_eq i)) ∧
        Framework.UniformLittleO
          (fun i => {p : Point (n + 1) // p ∈ D.centers i ∧ p ∉ K.H.batch.badCenters i})
          (fun i p => (((D.targets i).filter (fun q => D.owner i q ∈
            exceptional_carriers D i (K.H.batch.bad K.finalPlateau i) p.val
              (badFamily i p.val))).card : ℝ))
          (fun i _ => (D.targets i).card) := by
  classical
  dsimp only
  let D := K.H.data K.finalPlateau
  have hfrom : DepthFromProfile S D := K.H.from_profile K.finalPlateau
  have hn : 1 ≤ n := by have := regime.dimension_ge_three; omega
  obtain ⟨C, hC, hregular⟩ := homogeneous_final_curve_regularity n hn
  obtain ⟨Cf, hCf, hcover⟩ := covering_envelope_curve_family (n + 1)
  let L := finalNarrowTestDegree K K.b₀
  let R := finalNarrowTestDegree K K.b_eq
  let curves := fun i p => envelopeDimensionPart (G i p).components 1
  have hδ : ∀ᶠ i in atTop, 0 ≤ F.delta i ∧ F.delta i ≤ 1 := by
    filter_upwards [F.delta_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
      with i hi
    exact ⟨(F.delta_pos i).le, hi.le⟩
  have hinputs : ∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ K.H.batch.badCenters i →
      ProjectiveFamily.IsPure (curves i p) 1 ∧ 1 ≤ L i ∧
      TrackA.FromProjectiveLists (curves i p) (L i) ∧ C * L i ≤ R i ∧
      (ProjectiveFamily.degree (curves i p) : ℝ) ≤
        Cf * F.delta i * (regime.N i / regime.A i) ∧
      (L i : ℝ) / (R i : ℝ) ≤
        4 * Real.exp (-(K.b_eq - K.b₀) * D.s i) := by
    filter_upwards [final_narrow_regularization_degrees K C] with i hi
    intro p hp _hgood
    have hpImage : p ∈ (S.sequence.source i).pts.image TrackD.toC := by
      rw [← (hfrom.2.2.2 i).1]
      exact hp
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hpImage
    have hreal : realCenter p = r := by
      rw [← heq]
      ext k
      change ((r k : ℂ).re) = r k
      exact Complex.ofReal_re (r k)
    have hpP : realCenter p ∈ regime.P i := by
      rw [hreal]
      exact (S.sequence.base_good i).1.subset hr
    obtain ⟨hpure, hlists, hdegree⟩ := hcover
      (F.family i (realCenter p)) (F.directional i _ hpP) (L i) hi.1 (G i p)
    refine ⟨hpure, hi.1, hlists, hi.2.1, ?_, ?_⟩
    · calc
        _ ≤ Cf * (ProjectiveFamily.degree (F.family i (realCenter p)) : ℝ) := hdegree
        _ ≤ Cf * (F.delta i * regime.N i / regime.A i) :=
          mul_le_mul_of_nonneg_left (F.degree i _ hpP) hCf.le
        _ = _ := by ring
    · simpa only [hfrom.1] using hi.2.2
  obtain ⟨badFamily, E, g, hcert, hmass⟩ := hregular D K.final_index
    Cf 4 K.ε (K.b_eq - K.b₀) hCf (by norm_num) K.epsilon_gap
    (K.H.batch.bad K.finalPlateau) K.H.batch.badCenters
    (final_narrow_depth_lower K) F.delta hδ L R curves hinputs
  refine ⟨C, hC, badFamily, E, g, ?_, hmass⟩
  filter_upwards [hcert] with i hi
  exact fun p hp hgood => (hi p hp hgood).1
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalMinorCuts
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem final_homogeneous_minor_zeros_small (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (D : TrackA.SeparatedDepthData regime u.val.val)
    (hD : DepthFromProfile S D) (τ_eq τ_test : ℝ) (heq : τ_eq ≤ τ_test)
    (hτ : profilePlateauLeft S u < τ_test ∧ τ_test < S.b u.val) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p : Point d, ∀ Q : Finset (RPoint d), Q ⊆ (S.sequence.target i).pts →
      ∀ g : Poly d,
        g.IsHomogeneous ((d - 2) *
          (⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ_eq⌋₊ - 1)) →
        ((properMinorZeroTargets D i p Q g).card : ℝ) ≤
          ρ * (S.sequence.target i).pts.card := by
  classical
  intro ρ hρ
  obtain ⟨ξ, hξ, hplateau⟩ := target_plateau_margin S u τ_test (by
    simpa only [profilePlateauLeft] using hτ)
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (by have := regime.dimension_ge_three; omega : 1 ≤ d)
  obtain ⟨θ₁, hθ₁, η, hη, hηξ, s₁, hcuts⟩ := TrackD.prof_regularity_cuts_with_margin d
    regime.dimension_ge_three ρ hρ ξ hξ (d : ℝ) hd
  filter_upwards [S.sequence.good θ₁ hθ₁ η hη 1 le_rfl,
    hplateau, S.sequence.target_grows.eventually_ge_atTop s₁, target_test_degree S τ_test]
    with i hgood hplateaui hwidth htest
  intro p Q hQ g hg
  let L : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ_eq⌋₊
  let r : ℕ := (d - 2) * (L - 1)
  have hminor : r ≤ d * L := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hfloor : (L : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width τ_eq := Nat.floor_le (by
    unfold TrackD.testDeg TrackD.cfgB
    positivity)
  have hmono : TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ_eq ≤
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ_test :=
    TrackD.RankCore.testDeg_mono (by unfold TrackD.cfgB; positivity)
      (S.sequence.width_pos i).2.le heq
  have hchoices : ∀ Y : AffineVariety d, ∃ f : Poly d,
      f.totalDegree ≤ r ∧
      (g ∉ (radialImage p Y).ideal → f ∉ Y.ideal) ∧
      ∀ x : Point d, MvPolynomial.eval x f = MvPolynomial.eval (x - p) g :=
    fun Y => Request.bounded_radial_pullback p Y g hg
  choose f hfdegree hfproper hfeval using hchoices
  have hdegree : ∀ Y : AffineVariety d, ((f Y).totalDegree : ℝ) ≤
      (d : ℝ) * TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ_test := by
    intro Y
    have hnat : ((f Y).totalDegree : ℝ) ≤ (d : ℝ) * (L : ℝ) := by
      exact_mod_cast (hfdegree Y).trans hminor
    exact hnat.trans (mul_le_mul_of_nonneg_left (hfloor.trans hmono) (Nat.cast_nonneg d))
  have hcap := hcuts (regime.P i) (S.sequence.target i) hgood.2 hwidth
    u.val.val u.val.isLt τ_test hplateaui htest f hdegree
  have hsub : properMinorZeroTargets D i p Q g ⊆
      (S.sequence.target i).pts.filter (fun q =>
        ∃ Y ∈ (S.sequence.target i).path.localCarriers u.val.val (TrackD.toC q),
          f Y ∉ Y.ideal ∧ MvPolynomial.eval (TrackD.toC q) (f Y) = 0) := by
    intro q hq
    obtain ⟨hqQ, hproper, hzero⟩ := Finset.mem_filter.mp hq
    have hqTarget := hQ hqQ
    have hqD : TrackD.toC q ∈ D.targets i := by
      rw [(hD.2.2.2 i).2.1]
      exact Finset.mem_image.mpr ⟨q, hqTarget, rfl⟩
    have hlocal : D.owner i (TrackD.toC q) ∈
        (S.sequence.target i).path.localCarriers u.val.val (TrackD.toC q) :=
      ⟨(hD.2.2.2 i).2.2.2.1 q hqTarget, D.owner_contains i _ hqD⟩
    exact Finset.mem_filter.mpr ⟨hqTarget, D.owner i (TrackD.toC q), hlocal,
      hfproper _ hproper, by rw [hfeval]; exact hzero⟩
  have hcard : ((properMinorZeroTargets D i p Q g).card : ℝ) ≤
      (((S.sequence.target i).pts.filter (fun q =>
        ∃ Y ∈ (S.sequence.target i).path.localCarriers u.val.val (TrackD.toC q),
          f Y ∉ Y.ideal ∧ MvPolynomial.eval (TrackD.toC q) (f Y) = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans hcap
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalCurveInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem covering_member_sub_envelope (C : ProjectiveFamily.Family d) (L : ℕ)
    (V : ProjectiveVariety d) (hV : V ∈ C) :
    V.Subvariety (coveringDirectionEnvelope C L) := by
  have hspec := (Bridges.projective_envelope d (ProjectiveFamily.locus C).points L).choose_spec
  have hpoints : V.points ⊆ (coveringDirectionEnvelope C L).points := by
    intro p hp
    rw [coveringDirectionEnvelope, hspec.1]
    change ∀ f ∈ Bridges.homogeneousEquations (ProjectiveFamily.locus C).points L,
      MvPolynomial.eval p.rep f = 0
    intro f hf
    change f.IsHomogeneous L ∧ _ at hf
    apply hf.2
    have hpC : p ∈ (ProjectiveFamily.locus C).points := by
      rw [ProjectiveFamily.points_locus]
      exact Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hp⟩⟩
    exact ⟨p.rep_nonzero,
      by simpa only [Projectivization.mk_rep] using hpC⟩
  change (coveringDirectionEnvelope C L).ideal ≤ V.ideal
  rw [← V.vanishingIdeal_points,
    ← ProjectiveVariety.vanishingIdeal_points (coveringDirectionEnvelope C L)]
  apply MvPolynomial.vanishingIdeal_anti_mono
  rintro x ⟨hx, hxV⟩
  exact ⟨hx, hpoints hxV⟩
def realExceptionalTargets {j : ℕ} (D : TrackA.SeparatedDepthData regime j)
    (i : ℕ) (bad : Finset (Point d × AffineVariety d)) (p : Point d)
    (Q : Finset (RPoint d)) (badFamily : ProjectiveFamily.Family d) : Finset (RPoint d) :=
  Q.filter fun q => D.owner i (TrackD.toC q) ∈ exceptional_carriers D i bad p badFamily
theorem real_exceptional_targets_card_le {j : ℕ} (D : TrackA.SeparatedDepthData regime j)
    (i : ℕ) (bad : Finset (Point d × AffineVariety d)) (p : Point d)
    (Q : Finset (RPoint d)) (badFamily : ProjectiveFamily.Family d)
    (hQ : Q.image TrackD.toC ⊆ D.targets i) :
    ((realExceptionalTargets D i bad p Q badFamily).card : ℝ) ≤
      (((D.targets i).filter (fun q => D.owner i q ∈
        exceptional_carriers D i bad p badFamily)).card : ℝ) := by
  classical
  let A := realExceptionalTargets D i bad p Q badFamily
  let B := (D.targets i).filter (fun q => D.owner i q ∈
    exceptional_carriers D i bad p badFamily)
  have himage : A.image TrackD.toC ⊆ B := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hqA : q ∈ Q ∧ D.owner i (TrackD.toC q) ∈
        exceptional_carriers D i bad p badFamily := by
      simpa only [A, realExceptionalTargets, Finset.mem_filter] using hq
    change TrackD.toC q ∈ (D.targets i).filter _
    exact Finset.mem_filter.mpr
      ⟨hQ (Finset.mem_image.mpr ⟨q, hqA.1, rfl⟩), hqA.2⟩
  have hcard : A.card ≤ B.card := by
    calc
      A.card = (A.image TrackD.toC).card := by
        symm
        exact Finset.card_image_of_injective _ profile_toC_injective
      _ ≤ B.card := Finset.card_le_card himage
  exact_mod_cast hcard
theorem four_removals_leave_label (Q B₁ B₂ B₃ B₄ : Finset (RPoint d))
    (hgap : (B₁.card : ℝ) + B₂.card + B₃.card + B₄.card < Q.card) :
    ∃ q ∈ Q, q ∉ B₁ ∧ q ∉ B₂ ∧ q ∉ B₃ ∧ q ∉ B₄ := by
  classical
  by_contra h
  have hsub : Q ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
    intro q hq
    by_contra hu
    apply h
    exact ⟨q, hq, by simpa only [Finset.mem_union, not_or, and_assoc] using hu⟩
  have hcard : Q.card ≤ B₁.card + B₂.card + B₃.card + B₄.card := by
    calc
      Q.card ≤ (B₁ ∪ B₂ ∪ B₃ ∪ B₄).card := Finset.card_le_card hsub
      _ ≤ (B₁ ∪ B₂ ∪ B₃).card + B₄.card := Finset.card_union_le _ _
      _ ≤ ((B₁ ∪ B₂).card + B₃.card) + B₄.card := by
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (B₁.card + B₂.card + B₃.card) + B₄.card := by
        exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hcardR : (Q.card : ℝ) ≤ (B₁.card : ℝ) + B₂.card + B₃.card + B₄.card := by
    exact_mod_cast hcard
  linarith
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalCurveIdentification
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem regular_covering_label_projects_into {n j : ℕ} {regime : Regime (n + 1)}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) (p : RPoint (n + 1))
    (Q : Finset (RPoint (n + 1))) (C : ProjectiveFamily.Family (n + 1))
    (hC : TrackD.IsDirectionalFamily C) (L : ℕ) (G : CoveringEnvelopeComponents C L)
    (bad : ProjectiveFamily.Family (n + 1)) (E : List (Poly (n + 1)))
    (g : Poly (n + 1)) (Creg Treg : ℕ)
    (hcert : CurveRegularityCertificate (envelopeDimensionPart G.components 1)
      bad E g Creg Treg)
    (q : RPoint (n + 1)) (hq : q ∈ Q) (hqD : TrackD.toC q ∈ D.targets i)
    (hneq : TrackD.toC q ≠ TrackD.toC p) (hcovered : TrackD.DirIn C p q)
    (hlarge : q ∉ coveringEnvelopeLargeLabels G (TrackD.toC p) Q)
    (hmember : radialImage (TrackD.toC p) (D.owner i (TrackD.toC q)) ∈
      envelopeDimensionPart G.components 1)
    (hg : MvPolynomial.eval (radialProjection (TrackD.toC p) (TrackD.toC q) hneq).rep g ≠ 0) :
    TrackD.ProjectsInto C p (D.owner i (TrackD.toC q)) := by
  classical
  let z := radialProjection (TrackD.toC p) (TrackD.toC q) hneq
  let W := radialImage (TrackD.toC p) (D.owner i (TrackD.toC q))
  obtain ⟨hne, hzC⟩ := hcovered
  obtain ⟨γ, hγ, hzγ⟩ := (by
    simpa only [z, TrackD.familyPoints, Set.mem_iUnion, exists_prop] using hzC :
      ∃ γ ∈ C, z ∈ γ.points)
  obtain ⟨V, hVG, hγV, hdim, hequal⟩ := Request.projective_irreducible_container
    _ G.components (fun V hV => (G.spec V hV).1) G.locus γ (hC γ hγ).1
    (covering_member_sub_envelope C L γ hγ)
  have hzV : z ∈ V.points := by
    intro x hx he f hf
    exact hzγ x hx he f (hγV hf)
  have hVsmall : ¬ 2 ≤ V.dimension := by
    intro hVlarge
    exact hlarge (Finset.mem_filter.mpr ⟨hq, hneq, V, hVG, hVlarge, hzV⟩)
  have hγdim : γ.dimension = 1 := (hC γ hγ).2.1
  have hVdim : V.dimension = 1 := by omega
  have hγVeq : γ = V := hequal (hγdim.trans hVdim.symm)
  have hγmember : γ ∈ envelopeDimensionPart G.components 1 := by
    rw [hγVeq]
    exact Finset.mem_filter.mpr ⟨hVG, hVdim⟩
  have hzW : z ∈ W.points := ProjectiveVariety.subset_closure _
    ⟨TrackD.toC q, D.owner_contains i _ hqD, hneq, rfl⟩
  have hzF : z ∈ (ProjectiveFamily.locus (envelopeDimensionPart G.components 1)).points := by
    rw [ProjectiveFamily.points_locus]
    exact Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨hmember, hzW⟩⟩
  obtain ⟨_hbad, _hE, _hdeg, _hproper, hregular⟩ := hcert
  have hsame : W = γ := (hregular z hzF hg).2.2.2 W hmember γ hγmember hzW hzγ
  change W.points ⊆ TrackD.familyPoints C
  intro y hy
  simp only [TrackD.familyPoints, Set.mem_iUnion]
  exact ⟨γ, hγ, by rw [← hsame]; exact hy⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalCurveSurvivor
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem final_narrow_regular_row_survives {n : ℕ} {regime : Regime (n + 1)}
    {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (S : LimitingSeparatedProfile regime) [Fintype (ProfilePlateau S)]
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i})
    (K : FinalNarrowBatchData T S)
    (G : ∀ i (p : RPoint (n + 1)), CoveringEnvelopeComponents (F.family i p)
      (finalNarrowTestDegree K K.b₀ i))
    (badFamily : ℕ → Point (n + 1) → ProjectiveFamily.Family (n + 1))
    (E : ℕ → Point (n + 1) → List (Poly (n + 1)))
    (g : ℕ → Point (n + 1) → Poly (n + 1)) (Creg : ℕ)
    (hcert : ∀ᶠ i in atTop, ∀ p ∈ (S.sequence.source i).pts,
      TrackD.toC p ∉ K.H.batch.badCenters i →
      HomogeneousCurveRegularityCertificate (envelopeDimensionPart (G i p).components 1)
        (badFamily i (TrackD.toC p)) (E i (TrackD.toC p)) (g i (TrackD.toC p))
        Creg (finalNarrowTestDegree K K.b_eq i))
    (hmass : let D := K.H.data K.finalPlateau
      Framework.UniformLittleO
        (fun i => {p : Point (n + 1) // p ∈ D.centers i ∧ p ∉ K.H.batch.badCenters i})
        (fun i p => (((D.targets i).filter (fun q => D.owner i q ∈
          exceptional_carriers D i (K.H.batch.bad K.finalPlateau i) p.val
            (badFamily i p.val))).card : ℝ))
        (fun i _ => (D.targets i).card)) :
    ∀ᶠ i in atTop, ∃ p ∈ regime.P i, ∃ q,
      (p, q) ∈ profileBatchGraph K.H i ∧
      TrackD.ProjectsInto (F.family i p) p
        ((K.H.data K.finalPlateau).owner i (TrackD.toC q)) := by
  classical
  let D := K.H.data K.finalPlateau
  have hfrom : DepthFromProfile S D := K.H.from_profile K.finalPlateau
  obtain ⟨hgraph, _, _⟩ := selected_profile_batch_graph T S hsource htarget K.H
  have hρ : 0 < (1 / 64 : ℝ) := by norm_num
  have hrowρ : 0 < (1 / 8 : ℝ) := by norm_num
  have htestTime : profilePlateauLeft S K.finalPlateau < K.b_test ∧
      K.b_test < S.b K.finalPlateau.val :=
    ⟨lt_trans K.plateau_time.1 (lt_trans K.reserved_times.1 K.reserved_times.2.1),
      K.reserved_times.2.2⟩
  filter_upwards [hgraph, hcert, hmass (1 / 64) hρ,
    covering_projection_failures_small S K.finalPlateau D hfrom K.b₀ K.plateau_time (1 / 64) hρ,
    final_narrow_large_labels_small K (1 / 64) hρ,
    final_homogeneous_minor_zeros_small S K.finalPlateau D hfrom K.b_eq K.b_test
      K.reserved_times.2.1.le htestTime (1 / 64) hρ,
    covering_retained_curve_members S K.H K.finalPlateau K.final_index K.b₀]
      with i hgraph_i hcert_i hmass_i hcapture_i hlarge_i hzero_i hmembers_i
  let X := (S.sequence.source i).pts
  let Y := (S.sequence.target i).pts
  let Γ := profileBatchGraph K.H i
  have hN : 0 < TrackD.cfgN (regime.P i) := by
    simpa only [TrackD.cfgN, Regime.N] using regime.N_pos i
  have hXpos : 0 < (X.card : ℝ) :=
    (mul_pos hN (Real.exp_pos _)).trans_le (S.sequence.base_good i).1.size
  have hYpos : 0 < (Y.card : ℝ) :=
    (mul_pos hN (Real.exp_pos _)).trans_le (S.sequence.base_good i).2.size
  have hX : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
  have hY : Y.Nonempty := Finset.card_pos.mp (by exact_mod_cast hYpos)
  have hΓ : Γ ⊆ X ×ˢ Y := by
    intro pq hpq
    have hterminal := (Finset.mem_filter.mp hpq).1
    obtain ⟨hp, hq, _, _, _⟩ := (mem_terminalSelectedGraph T i pq.1 pq.2).mp hterminal
    exact Finset.mem_product.mpr
      ⟨by simpa only [hsource i, TrackD.poolPts, Finset.singleton_biUnion] using hp,
        by simpa only [htarget i, TrackD.poolPts, Finset.singleton_biUnion] using hq⟩
  have hgraph' : (1 / 8 : ℝ) * (X.card : ℝ) * Y.card ≤ Γ.card := by
    simpa only [Finset.card_image_of_injective _ profile_toC_injective] using hgraph_i
  obtain ⟨p, hpX, hrowDense⟩ :=
    exists_dense_physical_graph_row X Y Γ hΓ hX hY (1 / 8) hrowρ hgraph'
  let Q := Y.filter (fun q => (p, q) ∈ Γ)
  change (1 / 8 : ℝ) * Y.card ≤ Q.card at hrowDense
  have hQnonempty : Q.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos hrowρ hYpos).trans_le hrowDense)
  have hedges : ∀ q ∈ Q, (p, q) ∈ profileBatchGraph K.H i :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hrowDenseC : (1 / 8 : ℝ) *
      (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q.card := by
    simpa only [Finset.card_image_of_injective _ profile_toC_injective] using hrowDense
  obtain ⟨hpP, hrow, hcovered⟩ := profile_batch_row_facts T S hsource htarget K.H
    i p Q hQnonempty hedges (1 / 8) hrowDenseC
  obtain ⟨hpCenter, hpGood, hQ, hneq, hsurvives, _⟩ := hrow
  have hrow0 : DenseSurvivingDirectionRow K.H i (TrackD.toC p) Q 0 :=
    ⟨hpCenter, hpGood, hQ, hneq, hsurvives, by simp⟩
  have hpD : TrackD.toC p ∈ D.centers i := by
    rw [(hfrom.2.2.2 i).1]
    exact hpCenter
  have hQimage : Q.image TrackD.toC ⊆ D.targets i := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    rw [(hfrom.2.2.2 i).2.1]
    exact Finset.mem_image.mpr ⟨q, hQ hq, rfl⟩
  have htargetCard : (D.targets i).card = Y.card := by
    rw [(hfrom.2.2.2 i).2.1]
    exact Finset.card_image_of_injective _ profile_toC_injective
  have hcertP := hcert_i p hpX hpGood
  have hgHom := hcertP.2.1
  have hgHom' : (g i (TrackD.toC p)).IsHomogeneous ((n + 1 - 2) *
      (finalNarrowTestDegree K K.b_eq i - 1)) := by
    simpa only [show n + 1 - 2 = n - 1 by omega] using hgHom
  let B₁ := coveringProjectionFailures D i (TrackD.toC p) Q (F.family i p)
    (finalNarrowTestDegree K K.b₀ i)
  let B₂ := coveringEnvelopeLargeLabels (G i p) (TrackD.toC p) Q
  let B₃ := realExceptionalTargets D i (K.H.batch.bad K.finalPlateau i)
    (TrackD.toC p) Q (badFamily i (TrackD.toC p))
  let B₄ := properMinorZeroTargets D i (TrackD.toC p) Q (g i (TrackD.toC p))
  have hcover : rowDirections (TrackD.toC p) Q ⊆ (ProjectiveFamily.locus (F.family i p)).points := by
    rintro z ⟨q, hq, hne, rfl⟩
    obtain ⟨hne', hz⟩ := hcovered q hq
    simpa only [TrackD.familyPoints, ProjectiveFamily.points_locus] using hz
  have hB₁ : (B₁.card : ℝ) ≤ (1 / 64 : ℝ) * Y.card :=
    hcapture_i (TrackD.toC p) Q hQ hneq (F.family i p) hcover
  have hB₂ : (B₂.card : ℝ) ≤ (1 / 64 : ℝ) * Y.card := by
    have hl := hlarge_i p hpP Q hrow0 (G i p)
    have hc : ((S.sequence.target i).pts.image TrackD.toC).card = Y.card :=
      Finset.card_image_of_injective _ profile_toC_injective
    rw [hc] at hl
    exact hl
  have hB₃ : (B₃.card : ℝ) ≤ (1 / 64 : ℝ) * Y.card := by
    have hb := real_exceptional_targets_card_le D i (K.H.batch.bad K.finalPlateau i)
      (TrackD.toC p) Q (badFamily i (TrackD.toC p)) hQimage
    have hm := hmass_i ⟨TrackD.toC p, hpD, hpGood⟩
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at hm
    change (((D.targets i).filter (fun q => D.owner i q ∈
      exceptional_carriers D i (K.H.batch.bad K.finalPlateau i) (TrackD.toC p)
        (badFamily i (TrackD.toC p)))).card : ℝ) ≤
      (1 / 64 : ℝ) * ((D.targets i).card : ℝ) at hm
    rw [htargetCard] at hm
    exact hb.trans hm
  have hB₄ : (B₄.card : ℝ) ≤ (1 / 64 : ℝ) * Y.card :=
    hzero_i (TrackD.toC p) Q hQ (g i (TrackD.toC p)) hgHom'
  have hgap : (B₁.card : ℝ) + B₂.card + B₃.card + B₄.card < Q.card := by
    linarith
  obtain ⟨q, hq, hq₁, hq₂, hq₃, hq₄⟩ := four_removals_leave_label Q B₁ B₂ B₃ B₄ hgap
  have hqD : TrackD.toC q ∈ D.targets i := hQimage (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hmember := hmembers_i (TrackD.toC p) Q hrow0 (F.family i p) (G i p)
    q hq hq₁ hq₂
  have hretained : D.owner i (TrackD.toC q) ∈
      D.retained i (K.H.batch.bad K.finalPlateau i) (TrackD.toC p) :=
    K.H.batch.owner_retained i (TrackD.toC p) (TrackD.toC q)
      (Finset.mem_image.mpr ⟨q, hQ hq, rfl⟩) (hsurvives q hq) K.finalPlateau
  have hnotBad : radialImage (TrackD.toC p) (D.owner i (TrackD.toC q)) ∉
      badFamily i (TrackD.toC p) := by
    intro hbad
    exact hq₃ (Finset.mem_filter.mpr ⟨hq, Finset.mem_filter.mpr ⟨hretained, hbad⟩⟩)
  have hproper := hcertP.1.2.2.2.1 _ hmember hnotBad
  have hgLabel := retained_minor_label_nonzero D i (TrackD.toC p) Q
    (g i (TrackD.toC p)) hgHom q hq (hneq q hq) hproper hq₄
  refine ⟨p, hpP, q, hedges q hq, ?_⟩
  exact regular_covering_label_projects_into D i p Q (F.family i p) (F.directional i p hpP)
    (finalNarrowTestDegree K K.b₀ i) (G i p) (badFamily i (TrackD.toC p))
    (E i (TrackD.toC p)) (g i (TrackD.toC p)) Creg (finalNarrowTestDegree K K.b_eq i)
    hcertP.1 q hq hqD (hneq q hq) (hcovered q hq) hq₂ hmember hgLabel
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.FinalCurveContradiction
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
theorem final_narrow_profile_contradiction {n : ℕ} {regime : Regime (n + 1)}
    {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (S : LimitingSeparatedProfile regime) [Fintype (ProfilePlateau S)]
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i}) : False := by
  classical
  obtain ⟨K⟩ := selected_final_narrow_batch T S hsource htarget
  let G : ∀ i (p : RPoint (n + 1)), CoveringEnvelopeComponents (F.family i p)
      (finalNarrowTestDegree K K.b₀ i) :=
    fun i p => Classical.choice (exists_covering_envelope_components
      regime.dimension_ge_three (F.family i p) (finalNarrowTestDegree K K.b₀ i))
  let Gcx : ∀ i p, CoveringEnvelopeComponents (F.family i (realCenter p))
      (finalNarrowTestDegree K K.b₀ i) := fun i p => G i (realCenter p)
  obtain ⟨Creg, _hCreg, badFamily, E, g, hcert, hmass⟩ :=
    selected_final_narrow_regularity K Gcx
  let D := K.H.data K.finalPlateau
  have hfrom := K.H.from_profile K.finalPlateau
  have hphysical : ∀ᶠ i in atTop, ∀ p ∈ (S.sequence.source i).pts,
      TrackD.toC p ∉ K.H.batch.badCenters i →
      HomogeneousCurveRegularityCertificate (envelopeDimensionPart (G i p).components 1)
        (badFamily i (TrackD.toC p)) (E i (TrackD.toC p)) (g i (TrackD.toC p))
        Creg (finalNarrowTestDegree K K.b_eq i) := by
    filter_upwards [hcert] with i hi
    intro p hp hgood
    have hpD : TrackD.toC p ∈ D.centers i := by
      rw [(hfrom.2.2.2 i).1]
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hreal : realCenter (TrackD.toC p) = p := by
      ext k
      change ((p k : ℂ).re) = p k
      exact Complex.ofReal_re (p k)
    have hcomponents : (Gcx i (TrackD.toC p)).components = (G i p).components := by
      change (G i (realCenter (TrackD.toC p))).components = (G i p).components
      exact congrArg (fun r : RPoint (n + 1) => (G i r).components) hreal
    have hc := hi (TrackD.toC p) hpD hgood
    rw [hcomponents] at hc
    exact hc
  obtain ⟨i, p, _hpP, q, hedge, hproject⟩ :=
    (final_narrow_regular_row_survives T S hsource htarget K G badFamily E g
      Creg hphysical hmass).exists
  have hlast : K.finalPlateau.val.val = n + 1 - 1 := by
    have := K.final_index
    omega
  exact K.H.terminal_excluded K.finalPlateau hlast i p q
    (Finset.mem_filter.mp hedge).1 hproject
theorem separated_profile_contradiction {d : ℕ} {regime : Regime d}
    {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (S : LimitingSeparatedProfile regime) [Fintype (ProfilePlateau S)]
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i}) : False := by
  cases d with
  | zero =>
      have hd := regime.dimension_ge_three
      omega
  | succ n =>
      exact final_narrow_profile_contradiction T S hsource htarget
end
end DistinctDistances.SparseCones
end
