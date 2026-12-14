import Mathlib
import Conjectures.Erdos.P1083.Part032
import Conjectures.Erdos.P1083.Part089
import Conjectures.Erdos.P1083.Part104
import Conjectures.Erdos.P1083.Part115

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.OuterDegree
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem outer_lift_degree_bound (C X Y : AffineVariety d) (p q : Point d)
    (γ : ProjectiveVariety d)
    (hC : C.IsIrreducible) (hCdim : C.dimension = 1) (hq : q ∈ C.points)
    (hCY : C.Subvariety Y)
    (huniq : p ∈ C.points → Y = X)
    (hsmooth : X.IsSmoothAt p)
    (htan : q - p ∉ X.tangentSpace p)
    (r : ℕ) (hdeg : GenericallyFiniteRadialDegree p C r)
    (himg : (radialImage p C).dimension = 1)
    (himgdeg : (radialImage p C).degree ≤ γ.degree) :
    (C.degree : ℚ) ≤ 2 * γ.degree * (r : ℚ) := by
  have hr_nonneg : (0 : ℚ) ≤ (r : ℚ) := Nat.cast_nonneg r
  have hγ_nonneg : (0 : ℚ) ≤ γ.degree :=
    OAI.PiExponentJets.W22.actualMultiplicity_nonneg _ _ _ le_rfl
  by_cases hp : p ∈ C.points
  · have hCX : C.Subvariety X := huniq hp ▸ hCY
    obtain ⟨_, hsecond⟩ :=
      TrackA.poly_tangent_projection C X hC hCdim hCX p hp hsmooth ⟨q, hq, htan⟩
    have hhalf := hsecond r hdeg himg
    have hle : C.degree / 2 ≤ (r : ℚ) * γ.degree :=
      le_trans hhalf (mul_le_mul_of_nonneg_left himgdeg hr_nonneg)
    have h2 : C.degree ≤ 2 * ((r : ℚ) * γ.degree) := by linarith
    calc C.degree ≤ 2 * ((r : ℚ) * γ.degree) := h2
      _ = 2 * γ.degree * (r : ℚ) := by ring
  · have hmult : C.multiplicity p = 0 := C.multiplicity_eq_zero_off p hp
    have hrad := TrackA.poly_projection_radial C hC 1 le_rfl hCdim p himg r hdeg
    rw [hmult, sub_zero] at hrad
    have hle : (r : ℚ) * (radialImage p C).degree ≤ (r : ℚ) * γ.degree :=
      mul_le_mul_of_nonneg_left himgdeg hr_nonneg
    have hrγ_nonneg : (0 : ℚ) ≤ (r : ℚ) * γ.degree :=
      mul_nonneg hr_nonneg hγ_nonneg
    calc C.degree = (r : ℚ) * (radialImage p C).degree := hrad.symm
      _ ≤ (r : ℚ) * γ.degree := hle
      _ ≤ 2 * γ.degree * (r : ℚ) := by
          have : (r : ℚ) * γ.degree ≤ 2 * ((r : ℚ) * γ.degree) := by linarith
          calc (r : ℚ) * γ.degree ≤ 2 * ((r : ℚ) * γ.degree) := this
            _ = 2 * γ.degree * (r : ℚ) := by ring
theorem outer_row_sparse (row : Finset (RPoint d))
    (Cs : Finset (AffineVariety d))
    (hcover : ∀ q ∈ row, ∃ C ∈ Cs, TrackD.toC q ∈ C.points)
    (hcurves : ∀ C ∈ Cs, C.IsIrreducible ∧ C.dimension = 1)
    (Dtot : ℝ) (hDtot : ∑ C ∈ Cs, ((C.degree : ℚ) : ℝ) ≤ Dtot)
    (C0 M0 : ℝ) (hC0 : 0 ≤ C0) (hM0 : 0 ≤ M0)
    (hsample : ∀ C ∈ Cs, ((row.filter
      (fun q => TrackD.toC q ∈ C.points)).card : ℝ) ≤
      C0 * ((C.degree : ℚ) : ℝ) * M0) :
    ((row.card : ℝ)) ≤ C0 * M0 * Dtot := by
  have hsub : row ⊆ Cs.biUnion (fun C => row.filter (fun q => TrackD.toC q ∈ C.points)) := by
    intro q hq
    obtain ⟨C, hC, hqC⟩ := hcover q hq
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_filter.mpr ⟨hq, hqC⟩⟩
  have h1 : (row.card : ℝ) ≤
      ∑ C ∈ Cs, ((row.filter (fun q => TrackD.toC q ∈ C.points)).card : ℝ) := by
    have h := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h
  calc (row.card : ℝ)
      ≤ ∑ C ∈ Cs, ((row.filter (fun q => TrackD.toC q ∈ C.points)).card : ℝ) := h1
    _ ≤ ∑ C ∈ Cs, C0 * ((C.degree : ℚ) : ℝ) * M0 := Finset.sum_le_sum hsample
    _ = C0 * M0 * ∑ C ∈ Cs, ((C.degree : ℚ) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun C _ => by ring
    _ ≤ C0 * M0 * Dtot := mul_le_mul_of_nonneg_left hDtot (mul_nonneg hC0 hM0)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterChartRows
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem outer_subvariety_points {n : ℕ} {V W : AffineVariety n} (h : V.Subvariety W) :
    V.points ⊆ W.points :=
  MvPolynomial.zeroLocus_anti_mono h
theorem outer_sum_biUnion_le_of_nonneg {ι α : Type*} (s : Finset ι) (t : ι → Finset α)
    (f : α → ℚ) (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := by
      apply Finset.sum_nonneg
      intro a ha
      exact hf i (Finset.mem_insert_self i s) a (Finset.mem_inter.mp ha).1
    have ih' := ih (fun i' hi' a ha => hf i' (Finset.mem_insert_of_mem hi') a ha)
    linarith
theorem outer_affine_degree_nonneg {n : ℕ} {V : AffineVariety n}
    (hV : V.IsIrreducible) : 0 ≤ V.degree := by
  have h := OAI.QuarticPowerFree.one_le_affineDegree V.ideal (Ideal.IsPrime.ne_top hV)
  exact le_trans (by norm_num) h
section
variable {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
  {M : CommonPoolProfile T}
theorem CommonPhysicalSequence.exists_piece {jW : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M jW τ) (i : ℕ) {q : RPoint d}
    (hq : q ∈ W.sources i ∪ W.targets i) :
    ∃ X ∈ T.sources i ∪ T.targets i, q ∈ X.pts := by
  rcases Finset.mem_union.mp hq with h | h
  · simp only [CommonPhysicalSequence.sources, retainedCommonPool, Finset.mem_filter,
      TrackD.poolPts, Finset.mem_biUnion] at h
    obtain ⟨⟨X, hX, hqX⟩, _⟩ := h
    exact ⟨X, Finset.mem_union_left _ hX, hqX⟩
  · simp only [CommonPhysicalSequence.targets, retainedCommonPool, Finset.mem_filter,
      TrackD.poolPts, Finset.mem_biUnion] at h
    obtain ⟨⟨X, hX, hqX⟩, _⟩ := h
    exact ⟨X, Finset.mem_union_right _ hX, hqX⟩
theorem CommonPhysicalSequence.owner_poolCarrier {jW : ℕ} {τ : ℝ}
    (W : CommonPhysicalSequence T M jW τ) (i : ℕ) {q : RPoint d}
    (hq : q ∈ W.sources i ∪ W.targets i) :
    TrackD.PoolCarrier (T.sources i ∪ T.targets i) jW (W.owner i q) ∧
      TrackD.toC q ∈ (W.owner i q).points := by
  obtain ⟨X, hX, hqX⟩ := W.exists_piece i hq
  obtain ⟨hcarr, hmem⟩ := W.supported i X hX q hqX
  exact ⟨⟨X, hX, hcarr, q, hqX, hmem⟩, hmem⟩
variable {k i j : ℕ} {i₀ : Fin d} {ρ ε ρ' τ : ℝ}
theorem OuterChartCert.owner_facts (c : OuterChartCert T M k i j i₀ ρ ε ρ' τ)
    {pq : RPoint d × RPoint d} (h : pq ∈ c.G) :
    (c.W.owner i pq.1).IsIrreducible ∧ (c.W.owner i pq.1).dimension = k ∧
    (c.W.owner i pq.2).IsIrreducible ∧ (c.W.owner i pq.2).dimension = k ∧
    TrackD.toC pq.1 ∈ (c.W.owner i pq.1).points ∧
    TrackD.toC pq.2 ∈ (c.W.owner i pq.2).points ∧
    pq.1 ∈ c.W.sources i ∪ c.W.targets i ∧ pq.2 ∈ c.W.sources i ∪ c.W.targets i := by
  obtain ⟨r, hr, h1, h2⟩ := c.hown pq h
  obtain ⟨hs, ht, _⟩ := c.hGpoolsList pq h
  have hs' : pq.1 ∈ c.W.sources i ∪ c.W.targets i := Finset.mem_union_left _ hs
  have ht' : pq.2 ∈ c.W.sources i ∪ c.W.targets i := Finset.mem_union_right _ ht
  rw [c.hWownF pq.1, c.hWownF pq.2, h1, h2]
  have hm1 := (c.W.owner_poolCarrier i hs').2
  have hm2 := (c.W.owner_poolCarrier i ht').2
  rw [c.hWownF pq.1, h1] at hm1
  rw [c.hWownF pq.2, h2] at hm2
  exact ⟨(c.pool.hRirr r hr).1, (c.pool.hRdim r hr).1, (c.pool.hRirr r hr).2,
    (c.pool.hRdim r hr).2, hm1, hm2, hs', ht'⟩
theorem OuterChartCert.selected (c : OuterChartCert T M k i j i₀ ρ ε ρ' τ)
    {pq : RPoint d × RPoint d} (h : pq ∈ c.G) :
    TrackD.SelectedIncidence (regime.P i) (F.family i) (T.terminal i)
      (selectionTolerance (T.precision i)) pq.1 pq.2 := by
  have h' := c.hGsub h
  simp only [outerSelectedGraph, Finset.mem_filter] at h'
  exact h'.2
variable {Bdeg : ℝ}
theorem outer_chart_lift
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (sys : @OuterTestSystem d)
    (hP1 : ∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d,
      cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
      OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
      Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
        (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2))))
    (D : Finset (RPoint d × RPoint d))
    (hDisc : ∀ pq ∈ cert.chart.G \ D, cert.good pq → ∀ γ ∈ F.family i pq.1,
      γ.IsIrreducible → γ.dimension = 1 →
      (∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
        radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points) →
      outerGammaInEqs i₀ cert.Eqs (TrackD.toC pq.1) γ)
    {pq : RPoint d × RPoint d} (hpq : pq ∈ cert.chart.G \ D) (hgood : cert.good pq)
    {γ : ProjectiveVariety d} (hγF : γ ∈ F.family i pq.1)
    (hγ : γ.IsIrreducible) (hγdim : γ.dimension = 1)
    (hdir : ∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
      radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points) :
    Nonempty (OuterLiftData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)
      (cert.chart.W.owner i pq.1) (cert.chart.W.owner i pq.2) γ) := by
  have hG : pq ∈ cert.chart.G := (Finset.mem_sdiff.mp hpq).1
  obtain ⟨hXi, hXd, hYi, hYd, hpX, hqY, _, _⟩ := cert.chart.owner_facts hG
  obtain ⟨_, ⟨tdata⟩⟩ := hP1 pq hG hgood _ _ rfl rfl
  have hdir' : ∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
      radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points := hdir
  exact outer_lift_curve T M k i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) γ hγ hγdim hdir'
    _ _ hXi hYi hXd hYd hpX hqY cert.Eqs tdata (cert.hsmooth pq hG hgood)
    (cert.hvanish pq hG hgood) (hDisc pq hpq hgood γ hγF hγ hγdim hdir)
theorem outer_chart_terminal_false (hk1 : k = 1)
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (sys : @OuterTestSystem d)
    (hP1 : ∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d,
      cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
      OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
      Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
        (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2))))
    (D : Finset (RPoint d × RPoint d))
    (hDisc : ∀ pq ∈ cert.chart.G \ D, cert.good pq → ∀ γ ∈ F.family i pq.1,
      γ.IsIrreducible → γ.dimension = 1 →
      (∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
        radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points) →
      outerGammaInEqs i₀ cert.Eqs (TrackD.toC pq.1) γ)
    (hdirfam : ∀ p ∈ cert.chart.pool.S, TrackD.IsDirectionalFamily (F.family i p))
    {pq : RPoint d × RPoint d} (hpq : pq ∈ cert.chart.G \ D) (hgood : cert.good pq)
    {Y : AffineVariety d} (hterm : T.terminal i pq.2 = some Y) : False := by
  have hG : pq ∈ cert.chart.G := (Finset.mem_sdiff.mp hpq).1
  have hsel := cert.chart.selected hG
  obtain ⟨_, _, hYi, hYd, _, _, _, hq⟩ := cert.chart.owner_facts hG
  obtain ⟨_, hdirin, _, _⟩ := hsel
  obtain ⟨hne, hz⟩ := hdirin
  simp only [TrackD.familyPoints, Set.mem_iUnion] at hz
  obtain ⟨γ, hγF, hzγ⟩ := hz
  have hpS : pq.1 ∈ cert.chart.pool.S := (cert.chart.hGmem pq hG).1
  obtain ⟨hγi, hγd, _⟩ := hdirfam pq.1 hpS γ hγF
  obtain ⟨L⟩ := outer_chart_lift cert sys hP1 D hDisc hpq hgood hγF hγi hγd ⟨hne, hzγ⟩
  have hjd : j + 1 = d - 1 := by have := cert.chart.pool.hkj; omega
  have hqpool : pq.2 ∈ TrackD.poolPts (T.sources i ∪ T.targets i) := by
    obtain ⟨X, hX, hqX⟩ := cert.chart.W.exists_piece i hq
    exact Finset.mem_biUnion.mpr ⟨X, hX, hqX⟩
  have hownY : cert.chart.W.owner i pq.2 = Y :=
    cert.chart.W.terminal hjd i pq.2 hqpool Y hterm
  obtain ⟨hCi, hCd, _, hCY⟩ := L.hC
  have hYdim : (cert.chart.W.owner i pq.2).dimension = 1 := by rw [hYd, hk1]
  have hCeq : L.C = cert.chart.W.owner i pq.2 :=
    TrackD.irreducible_subvariety_eq_of_pos_dimension_eq _ _ hCi hYi hCY
      (by rw [hYdim]; norm_num) (by rw [hCd, hYdim])
  have hterm' : T.terminal i pq.2 = some (cert.chart.W.owner i pq.2) := by
    rw [hownY]; exact hterm
  have hγfam : γ.points ⊆ TrackD.familyPoints (F.family i pq.1) := by
    intro z hz
    simp only [TrackD.familyPoints, Set.mem_iUnion]
    exact ⟨γ, hγF, hz⟩
  exact outer_terminal_curve_resolution T k hk1 i₀ i pq.1 pq.2 γ _ _ L hCeq hterm'
    (regime.P i) (F.family i) _ (cert.chart.selected hG) hγfam
theorem outer_chart_row_bound (hk2 : 2 ≤ k)
    (cert : OuterRegularityCert T M k i j i₀ ρ ε ρ' Bdeg τ)
    (sys : @OuterTestSystem d)
    (hP1 : ∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d,
      cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
      OuterTestsNonvanishing sys (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
      Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
        (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2))))
    (hP2 : ∀ pq ∈ cert.chart.G, cert.good pq → ∀ X Y : AffineVariety d, ∀ q' : Point d,
      cert.chart.W.owner i pq.1 = X → cert.chart.W.owner i pq.2 = Y →
      q' ∈ Y.points →
      (q' - TrackD.toC pq.1) i₀ ≠ 0 →
      (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q'
        (finSumFinEquiv.symm kk)) ∈ (commonProductImage i₀ X Y).points →
      OuterTestsNonvanishing sys (TrackD.toC pq.1) q' →
      Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) q' X Y k
        (outerLabelTangent cert.Eqs i₀ (TrackD.toC pq.1) q')))
    (D : Finset (RPoint d × RPoint d))
    (hDisc : ∀ pq ∈ cert.chart.G \ D, cert.good pq → ∀ γ ∈ F.family i pq.1,
      γ.IsIrreducible → γ.dimension = 1 →
      (∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
        radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points) →
      outerGammaInEqs i₀ cert.Eqs (TrackD.toC pq.1) γ)
    (hdirfam : ∀ p ∈ cert.chart.pool.S, TrackD.IsDirectionalFamily (F.family i p))
    (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ p ∈ cert.chart.pool.S,
      ((ProjectiveFamily.degree (F.family i p) : ℚ) : ℝ) ≤ E)
    (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hcurve : ∀ Y : AffineVariety d, TrackD.IsCurve Y →
      (TrackD.massOn (regime.P i) Y.points : ℝ) ≤
        C0 * ((Y.degree : ℚ) : ℝ) * TrackD.cfgM (regime.P i))
    (hGP : ∀ pq ∈ cert.chart.G, pq.2 ∈ regime.P i)
    (p : RPoint d) :
    (((cert.chart.G \ D).filter (fun pq => cert.good pq ∧ pq.1 = p)).card : ℝ) ≤
      C0 * TrackD.cfgM (regime.P i) * (2 * E) := by
  set rows := (cert.chart.G \ D).filter (fun pq => cert.good pq ∧ pq.1 = p) with hrows
  have hM0 : 0 ≤ TrackD.cfgM (regime.P i) := by unfold TrackD.cfgM; positivity
  rcases rows.eq_empty_or_nonempty with hemp | ⟨pq0, hpq0⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hpS : p ∈ cert.chart.pool.S := by
    obtain ⟨hmem, _, h1⟩ := Finset.mem_filter.mp hpq0
    have := (cert.chart.hGmem pq0 (Finset.mem_sdiff.mp hmem).1).1
    rwa [h1] at this
  set X := cert.chart.W.owner i p with hXdef
  set Cf := F.family i p with hCfdef
  set Q := rows.image Prod.snd with hQdef
  have hQ : ∀ q ∈ Q, (p, q) ∈ rows := by
    intro q hq
    obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hq
    have h1 := (Finset.mem_filter.mp hpq).2.2
    have : pq = (p, pq.2) := Prod.ext h1 rfl
    rw [← this]; exact hpq
  have hrowsQ : rows.card = Q.card := by
    rw [hQdef, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have ha1 := (Finset.mem_filter.mp ha).2.2
    have hb1 := (Finset.mem_filter.mp hb).2.2
    exact Prod.ext (ha1.trans hb1.symm) hab
  have hQmem : ∀ q ∈ Q, (p, q) ∈ cert.chart.G \ D ∧ cert.good (p, q) := fun q hq =>
    ⟨(Finset.mem_filter.mp (hQ q hq)).1, (Finset.mem_filter.mp (hQ q hq)).2.1⟩
  have hQG : ∀ q ∈ Q, (p, q) ∈ cert.chart.G := fun q hq =>
    (Finset.mem_sdiff.mp (hQmem q hq).1).1
  have hpq0G : pq0 ∈ cert.chart.G := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpq0).1).1
  have hpq01 : pq0.1 = p := (Finset.mem_filter.mp hpq0).2.2
  obtain ⟨hXi, hXd, _, _, hpX, _, hpW, _⟩ := cert.chart.owner_facts hpq0G
  rw [hpq01] at hXi hXd hpX hpW
  let dirIn : RPoint d → ProjectiveVariety d → Prop := fun q γ =>
    ∃ h : TrackD.toC q ≠ TrackD.toC p, radialProjection (TrackD.toC p) (TrackD.toC q) h ∈ γ.points
  have hlift : ∀ (q : RPoint d) (γ : ProjectiveVariety d), ∃ (C : AffineVariety d) (r : ℕ),
      q ∈ Q → γ ∈ Cf → dirIn q γ →
        (C.IsIrreducible ∧ C.dimension = 1 ∧ TrackD.toC q ∈ C.points ∧
          C.Subvariety (cert.chart.W.owner i q)) ∧
        (radialImage (TrackD.toC p) C).points ⊆ γ.points ∧
        GenericallyFiniteRadialDegree (TrackD.toC p) C r := by
    intro q γ
    by_cases h : q ∈ Q ∧ γ ∈ Cf ∧ dirIn q γ
    · obtain ⟨hq, hγ, hdir⟩ := h
      obtain ⟨hγi, hγd, _⟩ := hdirfam p hpS γ hγ
      obtain ⟨L⟩ := outer_chart_lift cert sys hP1 D hDisc (hQmem q hq).1 (hQmem q hq).2
        hγ hγi hγd hdir
      exact ⟨L.C, L.r, fun _ _ _ => ⟨L.hC, L.hproj, L.hdeg⟩⟩
    · exact ⟨AffineVariety.whole, 0, fun hq hγ hd => absurd ⟨hq, hγ, hd⟩ h⟩
  choose LC Lr hL using hlift
  let Qγ : ProjectiveVariety d → Finset (RPoint d) := fun γ => Q.filter (fun q => dirIn q γ)
  let Csγ : ProjectiveVariety d → Finset (AffineVariety d) := fun γ =>
    (Qγ γ).image (fun q => LC q γ)
  let Cs : Finset (AffineVariety d) := Cf.biUnion Csγ
  have hCsγ : ∀ γ ∈ Cf, ∀ C ∈ Csγ γ, ∃ q ∈ Q, dirIn q γ ∧ LC q γ = C := by
    intro γ _ C hC
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, rfl⟩
  have hCs : ∀ C ∈ Cs, C.IsIrreducible ∧ C.dimension = 1 := by
    intro C hC
    obtain ⟨γ, hγ, hCγ⟩ := Finset.mem_biUnion.mp hC
    obtain ⟨q, hq, hdq, rfl⟩ := hCsγ γ hγ C hCγ
    exact ⟨(hL q γ hq hγ hdq).1.1, (hL q γ hq hγ hdq).1.2.1⟩
  have key : ∀ γ ∈ Cf, ∑ C ∈ Csγ γ, C.degree ≤ 2 * γ.degree := by
    intro γ hγ
    obtain ⟨hγi, hγd, _⟩ := hdirfam p hpS γ hγ
    let rep : AffineVariety d → RPoint d := fun C =>
      if h : ∃ q ∈ Qγ γ, LC q γ = C then Classical.choose h else p
    have hrep : ∀ C ∈ Csγ γ, rep C ∈ Qγ γ ∧ LC (rep C) γ = C := by
      intro C hC
      have h : ∃ q ∈ Qγ γ, LC q γ = C := Finset.mem_image.mp hC
      simp only [rep, dif_pos h]
      exact Classical.choose_spec h
    set R := (Csγ γ).image rep with hRdef
    have hRinj : Set.InjOn rep (Csγ γ) := fun C₁ h₁ C₂ h₂ he => by
      rw [← (hrep C₁ h₁).2, ← (hrep C₂ h₂).2]
      exact congrArg (fun q => LC q γ) he
    have hsumR : ∑ C ∈ Csγ γ, C.degree = ∑ q ∈ R, (LC q γ).degree := by
      rw [hRdef, Finset.sum_image hRinj]
      exact Finset.sum_congr rfl fun C hC => by rw [(hrep C hC).2]
    have hcond : ∀ q ∈ R, q ∈ Q ∧ γ ∈ Cf ∧ dirIn q γ := by
      intro q hq
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hq
      have h := (hrep C hC).1
      exact ⟨(Finset.mem_filter.mp h).1, hγ, (Finset.mem_filter.mp h).2⟩
    let mkB : {q // q ∈ R} → OuterLiftBundle i₀ (TrackD.toC p) X γ := fun q =>
      ⟨TrackD.toC q.1, cert.chart.W.owner i q.1,
        { C := LC q.1 γ, r := Lr q.1 γ,
          hC := (hL q.1 γ (hcond q.1 q.2).1 (hcond q.1 q.2).2.1 (hcond q.1 q.2).2.2).1
          hproj := (hL q.1 γ (hcond q.1 q.2).1 (hcond q.1 q.2).2.1 (hcond q.1 q.2).2.2).2.1
          hdeg := (hL q.1 γ (hcond q.1 q.2).1 (hcond q.1 q.2).2.1 (hcond q.1 q.2).2.2).2.2 }⟩
    have hmkB_inj : Function.Injective mkB := by
      intro a b h
      have : TrackD.toC a.1 = TrackD.toC b.1 := congrArg OuterLiftBundle.q h
      exact Subtype.ext (profile_toC_injective this)
    have hRrep : ∀ q ∈ R, rep (LC q γ) = q := by
      intro q hq
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hq
      rw [(hrep C hC).2]
    have h195 := outer_lift_map_degree T k hk2 i₀ (TrackD.toC p) γ hγi hγd X hpX cert.Eqs
      (R.attach.image mkB)
      (by
        intro l₁ hl₁ l₂ hl₂ hC
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl₁
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hl₂
        have hC' : LC a.1 γ = LC b.1 γ := hC
        have : a.1 = b.1 := by rw [← hRrep a.1 a.2, ← hRrep b.1 b.2, hC']
        rw [Subtype.ext this])
      (by
        intro l hl
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
        exact cert.chart.hchart (p, a.1) (hQG a.1 (hcond a.1 a.2).1))
      sys
      (by
        intro l hl
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
        exact (hP1 (p, a.1) (hQG a.1 (hcond a.1 a.2).1) (hQmem a.1 (hcond a.1 a.2).1).2
          _ _ rfl rfl).1)
      (by
        intro l hl q' hq' hch hlab hnz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hl
        exact hP2 (p, a.1) (hQG a.1 (hcond a.1 a.2).1) (hQmem a.1 (hcond a.1 a.2).1).2
          _ _ q' rfl rfl hq' hch hlab hnz)
    have hsum_r : ∑ l ∈ R.attach.image mkB, l.lift.r = ∑ q ∈ R, Lr q γ := by
      rw [Finset.sum_image (fun a _ b _ h => hmkB_inj h)]
      exact Finset.sum_attach R (fun q => Lr q γ)
    have hreg := fun q (hq : q ∈ R) =>
      outer_carrier_regular T M cert.chart.W k i p X hpW ⟨hXi, hXd⟩ hpX rfl
    have h196 : ∀ q ∈ R, (LC q γ).degree ≤ 2 * γ.degree * (Lr q γ : ℚ) := by
      intro q hq
      obtain ⟨hqQ, _, hdq⟩ := hcond q hq
      obtain ⟨⟨hCi, hCd, hqC, hCY⟩, hproj, hdeg⟩ := hL q γ hqQ hγ hdq
      obtain ⟨_, _, hYi, hYd, _, _, _, hqW⟩ := cert.chart.owner_facts (hQG q hqQ)
      obtain ⟨hsm, huniq⟩ := hreg q hq
      obtain ⟨_, ⟨tdata⟩⟩ := hP1 (p, q) (hQG q hqQ) (hQmem q hqQ).2 _ _ rfl rfl
      have htan : TrackD.toC q - TrackD.toC p ∉ X.tangentSpace (TrackD.toC p) := by
        rw [← tdata.hTX]; exact tdata.hsrc
      obtain ⟨himg, himgdeg⟩ := outer_projection_image_bounds (TrackD.toC p) (LC q γ) γ
        ⟨hCi, hCd⟩ ⟨hγi, hγd⟩ hproj (Lr q γ) hdeg
      exact outer_lift_degree_bound (LC q γ) X (cert.chart.W.owner i q) (TrackD.toC p)
        (TrackD.toC q) γ hCi hCd hqC hCY
        (fun hpC => huniq _ (cert.chart.W.owner_poolCarrier i hqW).1 hYi hYd
          (outer_subvariety_points hCY hpC))
        hsm htan (Lr q γ) hdeg himg himgdeg
    have hγ0 : 0 ≤ γ.degree := projective_degree_nonneg γ
    have hr1 : ((∑ q ∈ R, Lr q γ : ℕ) : ℚ) ≤ 1 := by
      rw [← hsum_r]; exact_mod_cast h195
    calc ∑ C ∈ Csγ γ, C.degree = ∑ q ∈ R, (LC q γ).degree := hsumR
      _ ≤ ∑ q ∈ R, 2 * γ.degree * (Lr q γ : ℚ) := Finset.sum_le_sum h196
      _ = 2 * γ.degree * ((∑ q ∈ R, Lr q γ : ℕ) : ℚ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ 2 * γ.degree * 1 := by gcongr
      _ = 2 * γ.degree := mul_one _
  have hDtotQ : ∑ C ∈ Cs, C.degree ≤ 2 * ProjectiveFamily.degree Cf := by
    calc ∑ C ∈ Cs, C.degree ≤ ∑ γ ∈ Cf, ∑ C ∈ Csγ γ, C.degree := by
          apply outer_sum_biUnion_le_of_nonneg
          intro γ hγ C hC
          obtain ⟨q, hq, hdq, rfl⟩ := hCsγ γ hγ C hC
          exact outer_affine_degree_nonneg (hL q γ hq hγ hdq).1.1
      _ ≤ ∑ γ ∈ Cf, 2 * γ.degree := Finset.sum_le_sum key
      _ = 2 * ProjectiveFamily.degree Cf := by
          rw [ProjectiveFamily.degree, Finset.mul_sum]
  have hDtot : ∑ C ∈ Cs, ((C.degree : ℚ) : ℝ) ≤ 2 * E := by
    have h := hE p hpS
    have h' : ((∑ C ∈ Cs, C.degree : ℚ) : ℝ) ≤ ((2 * ProjectiveFamily.degree Cf : ℚ) : ℝ) :=
      by exact_mod_cast hDtotQ
    push_cast at h'
    linarith
  have hcover : ∀ q ∈ Q, ∃ C ∈ Cs, TrackD.toC q ∈ C.points := by
    intro q hq
    have hsel := cert.chart.selected (hQG q hq)
    obtain ⟨_, ⟨hne, hz⟩, _, _⟩ := hsel
    simp only [TrackD.familyPoints, Set.mem_iUnion] at hz
    obtain ⟨γ, hγ, hzγ⟩ := hz
    have hdq : dirIn q γ := ⟨hne, hzγ⟩
    refine ⟨LC q γ, Finset.mem_biUnion.mpr ⟨γ, hγ, ?_⟩, (hL q γ hq hγ hdq).1.2.2.1⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hdq⟩)
  have hsample : ∀ C ∈ Cs, ((Q.filter (fun q => TrackD.toC q ∈ C.points)).card : ℝ) ≤
      C0 * ((C.degree : ℚ) : ℝ) * TrackD.cfgM (regime.P i) := by
    intro C hC
    refine le_trans ?_ (hcurve C (hCs C hC))
    unfold TrackD.massOn
    exact_mod_cast Finset.card_le_card (fun q hq => by
      obtain ⟨hqQ, hqC⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hGP (p, q) (hQG q hqQ), hqC⟩)
  have h197 := outer_row_sparse Q Cs hcover hCs (2 * E) hDtot C0 (TrackD.cfgM (regime.P i))
    hC0 hM0 hsample
  rw [hrowsQ]
  exact h197
end
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterRowsSupport
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem outer_poolPts_subset_P {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (i : ℕ) :
    TrackD.poolPts (T.sources i) ⊆ regime.P i ∧
      TrackD.poolPts (T.targets i) ⊆ regime.P i := by
  have hgood := (T.certificate i).good
  constructor
  · intro q hq
    obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hq
    exact (hgood.pieces_good X ((T.certificate i).sources_subset hX)).1.subset hqX
  · intro q hq
    obtain ⟨X, hX, hqX⟩ := Finset.mem_biUnion.mp hq
    exact (hgood.pieces_good X ((T.certificate i).targets_subset hX)).1.subset hqX
theorem outer_unassigned_targets_card {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (i : ℕ) :
    (((TrackD.poolPts (T.targets i)).filter (fun q => T.terminal i q = none)).card : ℝ) ≤
      selectionTolerance (T.precision i) * (TrackD.poolPts (T.targets i)).card := by
  have hcert := T.certificate i
  have hdisj : ((T.targets i : Set (TrackD.Piece d))).PairwiseDisjoint TrackD.Piece.pts :=
    hcert.good.pieces_disjoint.subset (Finset.coe_subset.mpr hcert.targets_subset)
  have hcard : ((TrackD.poolPts (T.targets i)).card : ℝ) =
      ∑ X ∈ T.targets i, (X.pts.card : ℝ) := by
    unfold TrackD.poolPts
    rw [Finset.card_biUnion hdisj]
    push_cast
    rfl
  have hfil : (TrackD.poolPts (T.targets i)).filter (fun q => T.terminal i q = none) =
      (T.targets i).biUnion (fun X => X.pts.filter (fun q => T.terminal i q = none)) := by
    unfold TrackD.poolPts
    rw [Finset.filter_biUnion]
  rw [hfil, hcard, Finset.mul_sum]
  calc (((T.targets i).biUnion
        (fun X => X.pts.filter (fun q => T.terminal i q = none))).card : ℝ)
      ≤ ∑ X ∈ T.targets i, ((X.pts.filter (fun q => T.terminal i q = none)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ X ∈ T.targets i, selectionTolerance (T.precision i) * (X.pts.card : ℝ) :=
        Finset.sum_le_sum fun X hX =>
          hcert.terminal.unassigned X (hcert.targets_subset hX)
theorem outer_exists_chart {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {i : ℕ} {pq : RPoint d × RPoint d}
    (h : pq ∈ outerSelectedGraph T i) :
    ∃ i₀ : Fin d, (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0 := by
  have hsel := (Finset.mem_filter.mp h).2
  have hne : pq.1 ≠ pq.2 := hsel.1
  by_contra hcon
  push_neg at hcon
  apply hne
  apply profile_toC_injective
  funext a
  have h' := hcon a
  rw [Pi.sub_apply, sub_eq_zero] at h'
  exact h'.symm
theorem outer_discard_numeric {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (c ρ' : ℝ) (hc : 0 < c) (hρ' : 0 < ρ') :
    ∀ᶠ i in atTop, regime.B i ^ (2 - c) * regime.B i ^ selectionTolerance (T.precision i) ≤
      ρ' * regime.A i := by
  have htol := (selection_tolerance_tendsto_zero T.precision T.precision_grows).eventually
    (Iic_mem_nhds (half_pos hc))
  have hB1 := regime.B_tendsto.eventually (eventually_ge_atTop (1 : ℝ))
  have hsmall : Tendsto (fun i => regime.B i ^ (-(c / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hc)).comp regime.B_tendsto
  have hs2 := hsmall.eventually (Iic_mem_nhds hρ')
  filter_upwards [htol, hB1, hs2] with i hti hBi hsi
  have hBpos : 0 < regime.B i := by linarith
  rw [← Real.rpow_add hBpos, regime.A_eq_B_sq]
  calc regime.B i ^ (2 - c + selectionTolerance (T.precision i))
      ≤ regime.B i ^ ((2 : ℝ) + -(c / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hBi (by linarith)
    _ = regime.B i ^ (2 : ℕ) * regime.B i ^ (-(c / 2)) := by
        rw [Real.rpow_add hBpos]
        norm_cast
    _ ≤ regime.B i ^ 2 * ρ' := mul_le_mul_of_nonneg_left hsi (by positivity)
    _ = ρ' * regime.B i ^ 2 := mul_comm _ _
theorem outer_discard_arith (δ N A n S X ρ' : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : 0 < A) (hN : 0 < N) (hn : N * Real.sqrt δ ≤ n) (hS : (1 - 1 / 2) * n ≤ S)
    (hX : X ≤ ρ' / 2 * A) (hρ' : 0 < ρ') :
    δ * N / A * X ≤ ρ' * S := by
  have hsq := Real.sq_sqrt hδ0.le
  have hs1 : Real.sqrt δ ≤ 1 := by
    have := Real.sqrt_le_sqrt hδ1
    rwa [Real.sqrt_one] at this
  have hs0 := Real.sqrt_nonneg δ
  have hδs : δ ≤ Real.sqrt δ := by nlinarith
  have hE0 : 0 ≤ δ * N / A := by positivity
  have h1 : δ * N / A * X ≤ δ * N / A * (ρ' / 2 * A) := mul_le_mul_of_nonneg_left hX hE0
  have h2 : δ * N / A * (ρ' / 2 * A) = δ * N * ρ' / 2 := by
    field_simp
  have h3 : δ * N * ρ' / 2 ≤ Real.sqrt δ * N * ρ' / 2 := by
    have := mul_le_mul_of_nonneg_right hδs (le_of_lt (mul_pos hN hρ'))
    nlinarith
  nlinarith
theorem outer_row_numeric {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (houter : ∀ i, T.IsOuter i)
    (C0 ρ : ℝ) (hC0 : 0 ≤ C0) (hρ : 0 < ρ) :
    ∀ᶠ i in atTop, (d : ℝ) * (C0 * regime.M i * (2 * (F.delta i * regime.N i / regime.A i))) ≤
      ρ * (TrackD.poolPts (T.sources i)).card := by
  set K : ℝ := 2 * d * C0 + 1 with hK
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hKpos : 0 < K := by positivity
  have hMA := regime.M_div_A_tendsto.eventually (Iic_mem_nhds (div_pos hρ hKpos))
  have hδ1 := F.delta_tendsto.eventually (Iic_mem_nhds (zero_lt_one' ℝ))
  filter_upwards [hMA, hδ1] with i hMAi hδi
  have hA := regime.A_pos i
  have hN := regime.N_pos i
  have hM : 0 ≤ regime.M i := le_trans (by norm_num) (regime.M_ge_two i)
  have hδ0 := F.delta_pos i
  have hn := (houter i).2.2
  have hsq := Real.sq_sqrt hδ0.le
  have hs1 : Real.sqrt (F.delta i) ≤ 1 := by
    have := Real.sqrt_le_sqrt hδi
    rwa [Real.sqrt_one] at this
  have hs0 := Real.sqrt_nonneg (F.delta i)
  have hδs : F.delta i ≤ Real.sqrt (F.delta i) := by nlinarith
  set x : ℝ := regime.M i / regime.A i with hx
  have hx0 : 0 ≤ x := by positivity
  have hLHS : (d : ℝ) * (C0 * regime.M i * (2 * (F.delta i * regime.N i / regime.A i))) =
      (2 * d * C0) * x * (F.delta i * regime.N i) := by
    rw [hx, div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [hLHS]
  have hKx : (2 * d * C0) * x ≤ ρ := by
    have h1 : K * x ≤ ρ := by
      have := mul_le_mul_of_nonneg_left hMAi hKpos.le
      rwa [mul_div_cancel₀ _ hKpos.ne'] at this
    have h2 : (2 * d * C0) * x ≤ K * x := mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  have hδN : F.delta i * regime.N i ≤ (TrackD.poolPts (T.sources i)).card := by
    have := mul_le_mul_of_nonneg_right hδs hN.le
    linarith
  have h2dC : 0 ≤ (2 * d * C0) * x := by positivity
  calc (2 * d * C0) * x * (F.delta i * regime.N i)
      ≤ (2 * d * C0) * x * (TrackD.poolPts (T.sources i)).card :=
        mul_le_mul_of_nonneg_left hδN h2dC
    _ ≤ ρ * (TrackD.poolPts (T.sources i)).card :=
        mul_le_mul_of_nonneg_right hKx (Nat.cast_nonneg _)
theorem outer_rows_at_index {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (k i j : ℕ) (hk : 1 ≤ k) {ρp ε ρ' τ : ℝ} (hρ' : 0 ≤ ρ')
    (houter : T.IsOuter i)
    (Bdeg : Fin d → ℝ)
    (cert : ∀ i₀ : Fin d, OuterRegularityCert T M k i j i₀ ρp ε ρ' (Bdeg i₀) τ)
    (sys : Fin d → @OuterTestSystem d)
    (hP1 : ∀ i₀ : Fin d, ∀ pq ∈ (cert i₀).chart.G, (cert i₀).good pq →
      ∀ X Y : AffineVariety d,
      (cert i₀).chart.W.owner i pq.1 = X → (cert i₀).chart.W.owner i pq.2 = Y →
      OuterTestsNonvanishing (sys i₀) (TrackD.toC pq.1) (TrackD.toC pq.2) ∧
      Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) (TrackD.toC pq.2) X Y k
        (outerLabelTangent (cert i₀).Eqs i₀ (TrackD.toC pq.1) (TrackD.toC pq.2))))
    (hP2 : ∀ i₀ : Fin d, ∀ pq ∈ (cert i₀).chart.G, (cert i₀).good pq →
      ∀ X Y : AffineVariety d, ∀ q' : Point d,
      (cert i₀).chart.W.owner i pq.1 = X → (cert i₀).chart.W.owner i pq.2 = Y →
      q' ∈ Y.points →
      (q' - TrackD.toC pq.1) i₀ ≠ 0 →
      (fun kk => TrackD.labelPt i₀ (TrackD.toC pq.1) q'
        (finSumFinEquiv.symm kk)) ∈ (commonProductImage i₀ X Y).points →
      OuterTestsNonvanishing (sys i₀) (TrackD.toC pq.1) q' →
      Nonempty (OuterTangentData i₀ (TrackD.toC pq.1) q' X Y k
        (outerLabelTangent (cert i₀).Eqs i₀ (TrackD.toC pq.1) q')))
    (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ p ∈ TrackD.poolPts (T.sources i),
      ((ProjectiveFamily.degree (F.family i p) : ℚ) : ℝ) ≤ E)
    (hsmall : ∀ i₀ : Fin d,
      E * Bdeg i₀ * outerLineCap T i ≤ ρ' * ((cert i₀).chart.pool.S.card : ℝ))
    (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hcurve : ∀ Y : AffineVariety d, TrackD.IsCurve Y →
      (TrackD.massOn (regime.P i) Y.points : ℝ) ≤
        C0 * ((Y.degree : ℚ) : ℝ) * TrackD.cfgM (regime.P i)) :
    ∃ Γ : Finset (RPoint d × RPoint d), Γ ⊆ outerSelectedGraph T i ∧
      ((outerSelectedGraph T i \ Γ).card : ℝ) ≤
        (d : ℝ) * (3 * ρ' * ((TrackD.poolPts (T.sources i)).card : ℝ) ^ 2) +
        ((TrackD.poolPts (T.sources i)).card : ℝ) *
          (selectionTolerance (T.precision i) * (TrackD.poolPts (T.sources i)).card) ∧
      ∀ p : RPoint d, ((Γ.filter (fun pq => pq.1 = p)).card : ℝ) ≤
        (d : ℝ) * (C0 * TrackD.cfgM (regime.P i) * (2 * E)) := by
  set n : ℝ := ((TrackD.poolPts (T.sources i)).card : ℝ) with hn
  have hPsub := outer_poolPts_subset_P T i
  have htgt : T.targets i = T.sources i := houter.1.symm
  have h192 : ∀ i₀ : Fin d, ∃ D : Finset (RPoint d × RPoint d), D ⊆ (cert i₀).chart.G ∧
      ((D.card : ℝ)) ≤ ρ' * ((cert i₀).chart.pool.S.card : ℝ) ^ 2 ∧
      ∀ pq ∈ (cert i₀).chart.G \ D, (cert i₀).good pq → ∀ γ ∈ F.family i pq.1,
        γ.IsIrreducible → γ.dimension = 1 →
        (∃ h : TrackD.toC pq.2 ≠ TrackD.toC pq.1,
          radialProjection (TrackD.toC pq.1) (TrackD.toC pq.2) h ∈ γ.points) →
        outerGammaInEqs i₀ (cert i₀).Eqs (TrackD.toC pq.1) γ := by
    intro i₀
    exact outer_discard_uncontained T M k i j i₀ ρp ε ρ' (Bdeg i₀) (cert i₀) (F.family i)
      (fun pq hpq _ => ((cert i₀).chart.selected hpq).2.1) E
      (fun p hp => hE p ((cert i₀).chart.pool.hSsub hp)) (hsmall i₀)
  choose D hDsub hDcard hDisc using h192
  let Γc : Fin d → Finset (RPoint d × RPoint d) := fun i₀ =>
    ((cert i₀).chart.G \ D i₀).filter (fun pq => (cert i₀).good pq ∧ T.terminal i pq.2 ≠ none)
  refine ⟨Finset.univ.biUnion Γc, ?_, ?_, ?_⟩
  · intro pq hpq
    obtain ⟨i₀, _, h⟩ := Finset.mem_biUnion.mp hpq
    exact (cert i₀).chart.hGsub (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  ·
    let Del : Fin d → Finset (RPoint d × RPoint d) := fun i₀ =>
      (((outerSelectedGraph T i).filter (fun pq =>
        (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)) \ (cert i₀).chart.G) ∪
      ((cert i₀).chart.G.filter (fun pq => ¬ (cert i₀).good pq)) ∪ D i₀
    let Un := (outerSelectedGraph T i).filter (fun pq => T.terminal i pq.2 = none)
    have hsub : outerSelectedGraph T i \ Finset.univ.biUnion Γc ⊆
        Finset.univ.biUnion Del ∪ Un := by
      intro pq hpq
      obtain ⟨hG, hnot⟩ := Finset.mem_sdiff.mp hpq
      obtain ⟨i₀, hi₀⟩ := outer_exists_chart hG
      by_cases hterm : T.terminal i pq.2 = none
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hG, hterm⟩)
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨i₀, Finset.mem_univ _, ?_⟩
      by_cases hGc : pq ∈ (cert i₀).chart.G
      · by_cases hgood : (cert i₀).good pq
        · by_cases hD : pq ∈ D i₀
          · exact Finset.mem_union_right _ hD
          · exfalso
            apply hnot
            exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hGc, hD⟩, hgood, hterm⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hGc, hgood⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hG, hi₀⟩, hGc⟩))
    have hScard : ∀ i₀ : Fin d, ((cert i₀).chart.pool.S.card : ℝ) ≤ n := fun i₀ => by
      rw [hn]
      exact_mod_cast Finset.card_le_card (cert i₀).chart.pool.hSsub
    have hSsq : ∀ i₀ : Fin d,
        ρ' * ((cert i₀).chart.pool.S.card : ℝ) ^ 2 ≤ ρ' * n ^ 2 := fun i₀ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (hScard i₀) 2) hρ'
    have hDelcard : ∀ i₀ : Fin d, ((Del i₀).card : ℝ) ≤ 3 * ρ' * n ^ 2 := by
      intro i₀
      have h1 := (cert i₀).chart.hGdel
      have h2 := (cert i₀).hbad
      have h3 := hDcard i₀
      have hc : ((Del i₀).card : ℝ) ≤
          ((((outerSelectedGraph T i).filter (fun pq =>
            (TrackD.toC pq.2 - TrackD.toC pq.1) i₀ ≠ 0)) \ (cert i₀).chart.G).card : ℝ) +
          (((cert i₀).chart.G.filter (fun pq => ¬ (cert i₀).good pq)).card : ℝ) +
          ((D i₀).card : ℝ) := by
        exact_mod_cast (Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      linarith [hSsq i₀]
    have hUncard : (Un.card : ℝ) ≤ n * (selectionTolerance (T.precision i) * n) := by
      have hsub' : Un ⊆ TrackD.poolPts (T.sources i) ×ˢ
          (TrackD.poolPts (T.sources i)).filter (fun q => T.terminal i q = none) := by
        intro pq hpq
        obtain ⟨hG, hnone⟩ := Finset.mem_filter.mp hpq
        have hG' := (Finset.mem_filter.mp hG).1
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hG'
        rw [htgt] at h2
        exact Finset.mem_product.mpr ⟨h1, Finset.mem_filter.mpr ⟨h2, hnone⟩⟩
      have hc := Finset.card_le_card hsub'
      rw [Finset.card_product] at hc
      have hu := outer_unassigned_targets_card T i
      rw [htgt] at hu
      have hc' : (Un.card : ℝ) ≤ n * (((TrackD.poolPts (T.sources i)).filter
          (fun q => T.terminal i q = none)).card : ℝ) := by
        rw [hn]
        exact_mod_cast hc
      exact hc'.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    calc ((outerSelectedGraph T i \ Finset.univ.biUnion Γc).card : ℝ)
        ≤ ((Finset.univ.biUnion Del ∪ Un).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Finset.univ.biUnion Del).card : ℝ) + Un.card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ ∑ i₀ : Fin d, ((Del i₀).card : ℝ) + Un.card := by
          gcongr
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i₀ : Fin d, 3 * ρ' * n ^ 2 + n * (selectionTolerance (T.precision i) * n) := by
          gcongr with i₀ _
          exact hDelcard i₀
      _ = (d : ℝ) * (3 * ρ' * n ^ 2) + n * (selectionTolerance (T.precision i) * n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ·
    intro p
    have hdirfam : ∀ i₀ : Fin d, ∀ p ∈ (cert i₀).chart.pool.S,
        TrackD.IsDirectionalFamily (F.family i p) :=
      fun i₀ p hp => F.directional i p (hPsub.1 ((cert i₀).chart.pool.hSsub hp))
    have hGP : ∀ i₀ : Fin d, ∀ pq ∈ (cert i₀).chart.G, pq.2 ∈ regime.P i := by
      intro i₀ pq hpq
      have h := (cert i₀).chart.hGsub hpq
      exact hPsub.2 (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
    have hM0 : 0 ≤ TrackD.cfgM (regime.P i) := by unfold TrackD.cfgM; positivity
    have hrow : ∀ i₀ : Fin d, (((Γc i₀).filter (fun pq => pq.1 = p)).card : ℝ) ≤
        C0 * TrackD.cfgM (regime.P i) * (2 * E) := by
      intro i₀
      rcases Nat.lt_or_ge k 2 with hk1 | hk2
      · have hk0 : k = 1 := by omega
        have hemp : (Γc i₀).filter (fun pq => pq.1 = p) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro pq hpq _
          obtain ⟨hGD, hgood, hterm⟩ := Finset.mem_filter.mp hpq
          obtain ⟨Y, hY⟩ := Option.ne_none_iff_exists'.mp hterm
          exact outer_chart_terminal_false hk0 (cert i₀) (sys i₀) (hP1 i₀) (D i₀) (hDisc i₀)
            (hdirfam i₀) hGD hgood hY
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · have hsub : (Γc i₀).filter (fun pq => pq.1 = p) ⊆
            ((cert i₀).chart.G \ D i₀).filter (fun pq => (cert i₀).good pq ∧ pq.1 = p) := by
          intro pq hpq
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hpq
          obtain ⟨h3, h4, _⟩ := Finset.mem_filter.mp h1
          exact Finset.mem_filter.mpr ⟨h3, h4, h2⟩
        have hc : (((Γc i₀).filter (fun pq => pq.1 = p)).card : ℝ) ≤
            ((((cert i₀).chart.G \ D i₀).filter
              (fun pq => (cert i₀).good pq ∧ pq.1 = p)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        refine hc.trans ?_
        exact outer_chart_row_bound hk2 (cert i₀) (sys i₀) (hP1 i₀) (hP2 i₀) (D i₀) (hDisc i₀)
          (hdirfam i₀) E hE0 (fun p hp => hE p ((cert i₀).chart.pool.hSsub hp)) C0 hC0 hcurve
          (hGP i₀) p
    have hfil : (Finset.univ.biUnion Γc).filter (fun pq => pq.1 = p) =
        Finset.univ.biUnion (fun i₀ => (Γc i₀).filter (fun pq => pq.1 = p)) :=
      Finset.filter_biUnion _ _ _
    rw [hfil]
    calc (((Finset.univ.biUnion (fun i₀ => (Γc i₀).filter (fun pq => pq.1 = p))).card : ℝ))
        ≤ ∑ i₀ : Fin d, (((Γc i₀).filter (fun pq => pq.1 = p)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i₀ : Fin d, C0 * TrackD.cfgM (regime.P i) * (2 * E) :=
          Finset.sum_le_sum fun i₀ _ => hrow i₀
      _ = (d : ℝ) * (C0 * TrackD.cfgM (regime.P i) * (2 * E)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterRows
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem outer_rows_sparse {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (houter : ∀ i, T.IsOuter i) (hs : ∀ i, M.s i = Real.log (regime.B i)) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∃ Γ : Finset (RPoint d × RPoint d), Γ ⊆ outerSelectedGraph T i ∧
        ((outerSelectedGraph T i \ Γ).card : ℝ) ≤
          ρ * ((TrackD.poolPts (T.sources i)).card : ℝ) ^ 2 ∧
        ∀ p : RPoint d, ((Γ.filter (fun pq => pq.1 = p)).card : ℝ) ≤
          ρ * (TrackD.poolPts (T.sources i)).card := by
  intro ρ hρ
  have hd := regime.dimension_ge_three
  obtain ⟨k, j, hj, hkj, hk1, hkd, hβ, htop⟩ := outer_final_plateau_exists M
  have hk : 1 ≤ k ∧ k + 1 < d := ⟨hk1, hkd⟩
  have hβlow : -1 ≤ M.b ⟨j, hj⟩ := common_profile_time_lower M _
  have hj1 : j + 1 < d := by omega
  have hplat : TrackD.OnPlateau M.b (j + 1) ((1 - M.b ⟨j, hj⟩) / 4)
      ((M.b ⟨j, hj⟩ + 1) / 2) := by
    intro a
    constructor
    · intro ha
      have hle : M.b a ≤ M.b ⟨j, hj⟩ := M.sorted (show a.val ≤ j by omega)
      linarith
    · intro ha
      rw [htop a (by omega)]
      linarith
  obtain ⟨W⟩ := selected_common_physical_retention T M (j + 1) hj1 _ _ (by linarith)
    (by linarith) hplat
  obtain ⟨cb, hcb, _, _, hb01⟩ := M.balance
  set m : ℝ := max (M.b ⟨j, hj⟩) (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩) with hm
  have hmβ : M.b ⟨j, hj⟩ ≤ m := le_max_left _ _
  have hmb : 1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩ ≤ m := le_max_right _ _
  have hm1 : m < 1 := max_lt hβ (by linarith)
  set t₀ : ℝ := (m + 1) / 2 with ht₀
  set ε : ℝ := (1 - m) / 16 with hεdef
  have hε : 0 < ε := by linarith
  have ht₀1 : t₀ < 1 := by linarith
  have ht₀β : M.b ⟨j, hj⟩ < t₀ := by linarith
  have ht₀b : 1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩ < t₀ := by linarith
  have hεβ : 4 * ε < t₀ - M.b ⟨j, hj⟩ := by linarith
  have hεb : 4 * ε < t₀ - (1 + M.b ⟨0, by omega⟩ + M.b ⟨1, by omega⟩) := by linarith
  have hεt : 4 * ε < 1 - t₀ := by linarith
  have h190 : ∀ i₀ : Fin d, ∃ c : ℝ, 0 < c ∧ ∀ ρ' : ℝ, 0 < ρ' → ∀ᶠ i in atTop,
      ∃ cert : OuterRegularityCert T M k i j i₀ (1 / 2) ε ρ'
        ((regime.B i) ^ (2 - c)) ((M.b ⟨j, hj⟩ + 1) / 2),
        cert.chart.W = W := fun i₀ =>
    outer_smooth_subfamily T M hs k j hj hkj hk houter htop i₀ (1 / 2) ε (by norm_num) (by norm_num) hε
      _ t₀ ht₀1 ht₀β hεt W (fun ρ'' hρ'' =>
        outer_envelope_larger_components_sparse T M houter hs k j hj hkj hk htop i₀
          (1 / 2) ε ρ'' (by norm_num) (by norm_num) hε hρ'' _ t₀ ht₀1 ht₀β ht₀b hεβ hεb W
          (outer_chart_restriction T M houter hs W k hk hkj htop (1 / 2) ε (by norm_num)
            (by norm_num) hε i₀ ρ'' hρ''))
  choose c hc h190' using h190
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set ρ' : ℝ := ρ / (6 * d) with hρ'def
  have hρ' : 0 < ρ' := by positivity
  have hall := Filter.eventually_all.mpr (fun i₀ : Fin d =>
    outer_tangent_tests T M k j hkj hk i₀ (1 / 2) ε (fun i => regime.B i ^ (2 - c i₀)) _
      (by norm_num) _ (by linarith) hplat W (h190' i₀) ρ' hρ')
  have hnum : ∀ᶠ i in atTop, ∀ i₀ : Fin d, regime.B i ^ (2 - c i₀) *
      regime.B i ^ selectionTolerance (T.precision i) ≤ ρ' / 2 * regime.A i :=
    Filter.eventually_all.mpr (fun i₀ =>
      outer_discard_numeric T (c i₀) (ρ' / 2) (hc i₀) (by positivity))
  have htolρ := (selection_tolerance_tendsto_zero T.precision T.precision_grows).eventually
    (Iic_mem_nhds (half_pos hρ))
  have hδ1 := F.delta_tendsto.eventually (Iic_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨C0, hC0, hcurve⟩ := Bridges.curve_sample_bound d
  have hrownum := outer_row_numeric T houter C0 ρ hC0.le hρ
  filter_upwards [hall, hnum, htolρ, hδ1, hrownum] with i hi hnumi htoli hδi hrowi
  choose cert hWpin sys hP using hi
  have hPsub := outer_poolPts_subset_P T i
  set n : ℝ := ((TrackD.poolPts (T.sources i)).card : ℝ) with hn
  have hE : ∀ p ∈ TrackD.poolPts (T.sources i),
      ((ProjectiveFamily.degree (F.family i p) : ℚ) : ℝ) ≤
        F.delta i * regime.N i / regime.A i :=
    fun p hp => F.degree i p (hPsub.1 hp)
  have hsmall : ∀ i₀ : Fin d, F.delta i * regime.N i / regime.A i *
      regime.B i ^ (2 - c i₀) * outerLineCap T i ≤
        ρ' * ((cert i₀).chart.pool.S.card : ℝ) := by
    intro i₀
    have hcap : outerLineCap T i = regime.B i ^ selectionTolerance (T.precision i) := rfl
    rw [hcap, mul_assoc]
    exact outer_discard_arith (F.delta i) (regime.N i) (regime.A i) n _ _ ρ'
      (F.delta_pos i) hδi (regime.A_pos i) (regime.N_pos i) (houter i).2.2
      (cert i₀).chart.pool.hScard (hnumi i₀) hρ'
  have hE0 : 0 ≤ F.delta i * regime.N i / regime.A i := by
    have := F.delta_pos i
    have := regime.N_pos i
    have := regime.A_pos i
    positivity
  obtain ⟨Γ, hΓ, hdel, hrow⟩ := outer_rows_at_index T M k i j hk1 hρ'.le (houter i)
    (fun i₀ => regime.B i ^ (2 - c i₀)) cert sys (fun i₀ => (hP i₀).1) (fun i₀ => (hP i₀).2)
    (F.delta i * regime.N i / regime.A i) hE0 hE hsmall C0 hC0.le
    (fun Y hY => hcurve (regime.P i) Y hY)
  refine ⟨Γ, hΓ, ?_, ?_⟩
  · refine hdel.trans ?_
    have h1 : (d : ℝ) * (3 * ρ' * n ^ 2) = ρ / 2 * n ^ 2 := by
      rw [hρ'def]
      field_simp
      ring
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have h2 : n * (selectionTolerance (T.precision i) * n) ≤ n * (ρ / 2 * n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htoli hn0) hn0
    nlinarith
  · intro p
    have hMeq : TrackD.cfgM (regime.P i) = regime.M i := by
      simp only [TrackD.cfgM, Regime.M]
      ring
    refine (hrow p).trans ?_
    rw [hMeq]
    exact hrowi
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.OuterEndpoint
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem outer_profile_contradiction {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (M : CommonPoolProfile T)
    (houter : ∀ i, T.IsOuter i) (hs : ∀ i, M.s i = Real.log (regime.B i)) :
    False := by
  have hsparse := outer_rows_sparse T M houter hs (1 / 16) (by norm_num)
  have htol : ∀ᶠ i in atTop, selectionTolerance (T.precision i) ≤ 1 / 8 :=
    (selection_tolerance_tendsto_zero T.precision T.precision_grows).eventually
      (Iic_mem_nhds (by norm_num))
  obtain ⟨i, ⟨Γ, hΓ, hdel, hrow⟩, hti⟩ := (hsparse.and htol).exists
  set S := TrackD.poolPts (T.sources i) with hSdef
  have htargets : T.targets i = T.sources i := (houter i).1.symm
  have hsel := (T.certificate i).selected
  rw [htargets] at hsel
  have hG : (outerSelectedGraph T i).card =
      ((S ×ˢ S).filter (fun pq => TrackD.SelectedIncidence (regime.P i) (F.family i)
        (T.terminal i) (selectionTolerance (T.precision i)) pq.1 pq.2)).card := by
    simp only [outerSelectedGraph, htargets, hSdef]
  have hnpos : (0 : ℝ) < S.card := by
    have hmass := (houter i).2.2
    have hN := regime.N_pos i
    have hδ := Real.sqrt_pos.mpr (F.delta_pos i)
    exact lt_of_lt_of_le (mul_pos hN hδ) hmass
  have hΓS : ∀ pq ∈ Γ, pq.1 ∈ S := by
    intro pq hpq
    have h := hΓ hpq
    simp only [outerSelectedGraph, Finset.mem_filter, Finset.mem_product] at h
    exact h.1.1
  have hΓcard : (Γ.card : ℝ) ≤ S.card * ((1 / 16) * S.card) := by
    rw [Finset.card_eq_sum_card_fiberwise hΓS]
    push_cast
    calc (∑ p ∈ S, ((Γ.filter (fun pq => pq.1 = p)).card : ℝ))
        ≤ ∑ _p ∈ S, (1 / 16) * (S.card : ℝ) := Finset.sum_le_sum (fun p _ => hrow p)
      _ = S.card * ((1 / 16) * S.card) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ((outerSelectedGraph T i).card : ℝ) ≤
      ((outerSelectedGraph T i \ Γ).card : ℝ) + Γ.card := by
    have h := Finset.card_le_card_sdiff_add_card (s := outerSelectedGraph T i) (t := Γ)
    exact_mod_cast h
  rw [hG] at hsplit
  nlinarith
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.SparseCones
noncomputable section
namespace DistinctDistances
open Filter
open scoped BigOperators
noncomputable section
namespace SparseCones
variable {d : ℕ}
theorem selected_profile_contradiction {regime : Regime d}
    {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F) : False := by
  obtain ⟨φ, hφ, hbranch⟩ := selected_window_branch T
  rcases hbranch with hcom | hsep | hout
  · obtain ⟨ψ, hψ, M, hcom'⟩ :=
      selected_common_profile (T.comp φ hφ) (Frequently.of_forall hcom)
    exact common_profile_contradiction _ M hcom'
  · obtain ⟨ψ, hψ, S, hS⟩ :=
      selected_separated_sequence (T.comp φ hφ) (Frequently.of_forall hsep)
    obtain ⟨χ, hχ, L, hL⟩ := separated_profile_limits S
    letI : Fintype (ProfilePlateau L) := by
      unfold ProfilePlateau
      infer_instance
    refine separated_profile_contradiction (((T.comp φ hφ).comp ψ hψ).comp χ hχ) L
      (fun i => ?_) (fun i => ?_)
    · rw [hL]
      exact (hS (χ i)).1
    · rw [hL]
      exact (hS (χ i)).2
  · obtain ⟨ψ, hψ, M, hout', hs⟩ :=
      selected_outer_profile (T.comp φ hφ) (Frequently.of_forall hout)
    exact outer_profile_contradiction _ M hout' hs
theorem sparse_cones (hd : 3 ≤ d) (hIH : IH d) :
    ∃ η δ₀ ε₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ 0 < ε₀ ∧ ∃ N₀ : ℕ,
      ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
      ∀ C : RPoint d → ProjectiveFamily.Family d,
        (∀ p ∈ P, IsDirectionalFamily (C p)) →
        (∀ p ∈ P, (ProjectiveFamily.degree (C p) : ℝ) ≤ δ₀ * P.card / Ascale d P.card) →
        η * (P.card : ℝ) ^ 2 ≤ (uncoveredPairs P C).card := by
  by_contra hfail
  obtain ⟨regime, ⟨F⟩⟩ := cone_sequence_of_failure hd hIH hfail
  obtain ⟨φ, hφ, ⟨T⟩⟩ := select_profile_sequence F
  exact selected_profile_contradiction T
end SparseCones
end
end DistinctDistances
end

-- DistinctDistances.TrackE.Directions
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Reduction
variable {d : ℕ}
open Classical in
def occ (P : Finset (RPoint d)) (F : AffineSubspace ℝ (RPoint d)) : ℕ :=
  (P.filter (· ∈ F)).card
open Classical in
theorem card_pairs_on_rich_lines :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (RPoint d)) (H Lmax : ℝ), 2 ≤ H → 0 ≤ Lmax →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → (occ P (affineSpan ℝ {p, q}) : ℝ) ≤ Lmax) →
      ((P.offDiag.filter fun e => H < (occ P (affineSpan ℝ {e.1, e.2}) : ℝ)).card : ℝ) ≤
        C * ((P.card : ℝ) ^ 2 / H + P.card * Lmax) := by
  classical
  obtain ⟨C₀, hC₀, hcount⟩ := TrackD.pair_selection_lightlines d (TrackD.ci_st_rich d)
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro P H Lmax hH hLmax hpair
  let R := P.offDiag.filter fun e => H < (occ P (affineSpan ℝ {e.1, e.2}) : ℝ)
  by_cases hRzero : R.card = 0
  · have hRcast : (R.card : ℝ) = 0 := by simp [hRzero]
    rw [hRcast]
    positivity
  · have hRpos : 0 < R.card := Nat.pos_of_ne_zero hRzero
    obtain ⟨e, he⟩ := Finset.card_pos.mp hRpos
    rcases Finset.mem_filter.mp he with ⟨heOff, heRich⟩
    rcases Finset.mem_offDiag.mp heOff with ⟨heP, heQ, heNe⟩
    have hLmaxLarge : H < Lmax := lt_of_lt_of_le heRich (hpair e.1 heP e.2 heQ heNe)
    have hLmaxOne : 1 ≤ Lmax := by linarith [hH]
    have hlineOcc : ∀ ℓ : AffineSubspace ℝ (RPoint d), TrackD.IsRealLine ℓ →
        (TrackD.occ P ℓ : ℝ) ≤ Lmax + 1 := by
      intro ℓ hℓ
      let X := P.filter (· ∈ ℓ)
      change (X.card : ℝ) ≤ Lmax + 1
      by_cases hsmall : X.card ≤ 1
      · have hsmallReal : (X.card : ℝ) ≤ 1 := by exact_mod_cast hsmall
        linarith
      · have hgt : 1 < X.card := by omega
        rcases Finset.one_lt_card_iff.mp hgt with ⟨p, q, hpX, hqX, hpq⟩
        have hpmem := (Finset.mem_filter.mp hpX).2
        have hqmem := (Finset.mem_filter.mp hqX).2
        have hpP := (Finset.mem_filter.mp hpX).1
        have hqP := (Finset.mem_filter.mp hqX).1
        let Lpq : AffineSubspace ℝ (RPoint d) := affineSpan ℝ ({p, q} : Set (RPoint d))
        have hle : Lpq ≤ ℓ := by
          exact affineSpan_pair_le_of_mem_of_mem hpmem hqmem
        have hdirle : Lpq.direction ≤ ℓ.direction := AffineSubspace.direction_le hle
        have hdirrank : Module.finrank ℝ Lpq.direction = 1 := by
          dsimp [Lpq]
          rw [direction_affineSpan, vectorSpan_pair]
          have hv : p -ᵥ q ≠ (0 : RPoint d) := by
            intro hv
            exact hpq (vsub_eq_zero_iff_eq.mp hv)
          exact finrank_span_singleton hv
        have hℓrank : Module.finrank ℝ ℓ.direction = 1 := hℓ
        have hdireq : Lpq.direction = ℓ.direction :=
          Submodule.eq_of_le_of_finrank_eq hdirle (by rw [hdirrank, hℓrank])
        have hEq : Lpq = ℓ :=
          AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdireq
            ⟨p, by exact left_mem_affineSpan_pair ℝ p q⟩ hle
        have hpairBound := hpair p hpP q hqP hpq
        have hlineBound : (TrackD.occ P ℓ : ℝ) ≤ Lmax := by
          simpa [TrackD.occ, occ, Lpq, hEq] using hpairBound
        change (X.card : ℝ) ≤ Lmax at hlineBound
        linarith
    have hcount' := hcount P H (Lmax + 1) hH (by linarith) hlineOcc
    have hR_eq : R = (P ×ˢ P).filter (fun pq =>
        pq.1 ≠ pq.2 ∧ H < (TrackD.occ P (affineSpan ℝ {pq.1, pq.2}) : ℝ)) := by
      ext e
      simp only [R, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
      simp [occ, TrackD.occ]
      simp only [and_assoc]
    have hcountR : (R.card : ℝ) ≤ C₀ *
        ((P.card : ℝ) ^ 2 / H + P.card * (Lmax + 1)) := by
      simpa [hR_eq] using hcount'
    have hN : 0 ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have hdiv : 0 ≤ (P.card : ℝ) ^ 2 / H := div_nonneg (sq_nonneg _) (by linarith)
    have hterm : (P.card : ℝ) ^ 2 / H + P.card * (Lmax + 1) ≤
        2 * ((P.card : ℝ) ^ 2 / H + P.card * Lmax) := by
      have hmul := mul_le_mul_of_nonneg_left (by linarith : Lmax + 1 ≤ 2 * Lmax) hN
      nlinarith
    calc
      (R.card : ℝ) ≤ C₀ * ((P.card : ℝ) ^ 2 / H + P.card * (Lmax + 1)) := hcountR
      _ ≤ C₀ * (2 * ((P.card : ℝ) ^ 2 / H + P.card * Lmax)) :=
        mul_le_mul_of_nonneg_left hterm (le_of_lt hC₀)
      _ = 2 * C₀ * ((P.card : ℝ) ^ 2 / H + P.card * Lmax) := by ring
open Classical in
theorem exists_greedy_family (p : RPoint d) (X : Finset (RPoint d)) (hp : p ∉ X) (t : ℝ)
    (ht : 0 < t) :
    ∃ Γ : ProjectiveFamily.Family d, IsDirectionalFamily Γ ∧
      t * (ProjectiveFamily.degree Γ : ℝ) ≤ X.card ∧
      ∀ γ : ProjectiveVariety d, γ.IsIrreducible → γ.dimension = 1 → SpansAtMostPlane γ →
        ((X.filter fun q => DirMem γ p q ∧ ¬ ∃ γ' ∈ Γ, DirMem γ' p q).card : ℝ) ≤
          t * (γ.degree : ℝ) := by
  classical
  have hdeg1 : ∀ γ : ProjectiveVariety d, γ.IsIrreducible → (1 : ℝ) ≤ (γ.degree : ℝ) := by
    intro γ hirr
    have hne : γ.affineCone.ideal ≠ ⊤ := hirr.ne_top
    have h1 : (1 : ℚ) ≤ γ.affineCone.degree := AffineVariety.one_le_degree _ hne
    rw [ProjectiveVariety.degree_cone] at h1
    exact_mod_cast h1
  have key : ∀ k : ℕ, ∀ Γ₀ : Finset (ProjectiveVariety d), IsDirectionalFamily Γ₀ →
      t * (ProjectiveFamily.degree Γ₀ : ℝ) ≤
        ((X.filter fun q => ∃ γ ∈ Γ₀, DirMem γ p q).card : ℝ) →
      ((X.filter fun q => ¬∃ γ ∈ Γ₀, DirMem γ p q).card) ≤ k →
      ∃ Γ : Finset (ProjectiveVariety d), Γ₀ ⊆ Γ ∧ IsDirectionalFamily Γ ∧
        t * (ProjectiveFamily.degree Γ : ℝ) ≤
          ((X.filter fun q => ∃ γ ∈ Γ, DirMem γ p q).card : ℝ) ∧
        ∀ γ : ProjectiveVariety d, γ.IsIrreducible → γ.dimension = 1 → SpansAtMostPlane γ →
          ((X.filter fun q => DirMem γ p q ∧ ¬∃ γ' ∈ Γ, DirMem γ' p q).card : ℝ) ≤
            t * (γ.degree : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro Γ₀ hdir₀ hdeg₀ hsmall
      by_cases hviol : ∃ γ : ProjectiveVariety d, γ.IsIrreducible ∧ γ.dimension = 1 ∧
          SpansAtMostPlane γ ∧ t * (γ.degree : ℝ) <
            ((X.filter fun q => DirMem γ p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q).card : ℝ)
      · obtain ⟨γs, hirr_s, -, -, hlt_s⟩ := hviol
        exfalso
        have hpos : (0 : ℝ) < t * (γs.degree : ℝ) := by
          have h1 := hdeg1 γs hirr_s
          have hle : t * 1 ≤ t * (γs.degree : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
          linarith
        have hsub : (X.filter fun q => DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q) ⊆
            (X.filter fun q => ¬∃ γ ∈ Γ₀, DirMem γ p q) := by
          intro q hq
          obtain ⟨hqX, -, hn⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hqX, hn⟩
        have h0 : (X.filter fun q => DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q).card = 0 :=
          Nat.le_zero.mp (le_trans (Finset.card_le_card hsub) hsmall)
        rw [h0, Nat.cast_zero] at hlt_s
        linarith
      · refine ⟨Γ₀, Finset.Subset.refl _, hdir₀, hdeg₀, fun γ hirr hdim hspan => ?_⟩
        exact le_of_not_gt (fun hlt => hviol ⟨γ, hirr, hdim, hspan, hlt⟩)
    | succ k ih =>
      intro Γ₀ hdir₀ hdeg₀ hsmall
      by_cases hviol : ∃ γ : ProjectiveVariety d, γ.IsIrreducible ∧ γ.dimension = 1 ∧
          SpansAtMostPlane γ ∧ t * (γ.degree : ℝ) <
            ((X.filter fun q => DirMem γ p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q).card : ℝ)
      · obtain ⟨γs, hirr_s, hdim_s, hspan_s, hlt_s⟩ := hviol
        have hpos : (0 : ℝ) < t * (γs.degree : ℝ) := by
          have h1 := hdeg1 γs hirr_s
          have hle : t * 1 ≤ t * (γs.degree : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt ht)
          linarith
        have hnotmem : γs ∉ Γ₀ := by
          intro hmem
          have hempty : (X.filter fun q =>
              DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro q hq h
            exact h.2 ⟨γs, hmem, h.1⟩
          rw [hempty, Finset.card_empty, Nat.cast_zero] at hlt_s
          linarith
        have hC₁ : (X.filter fun q => ∃ γ ∈ insert γs Γ₀, DirMem γ p q) =
            (X.filter fun q => ∃ γ ∈ Γ₀, DirMem γ p q) ∪
              (X.filter fun q => DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hqX, γ, hγmem, hγq⟩
            rcases Finset.mem_insert.mp hγmem with rfl | hmem
            · by_cases hcov : ∃ γ' ∈ Γ₀, DirMem γ' p q
              · exact Or.inl ⟨hqX, hcov⟩
              · exact Or.inr ⟨hqX, hγq, hcov⟩
            · exact Or.inl ⟨hqX, γ, hmem, hγq⟩
          · rintro (⟨hqX, hcov⟩ | ⟨hqX, hmem, -⟩)
            · obtain ⟨γ, hγmem, hγq⟩ := hcov
              exact ⟨hqX, γ, Finset.mem_insert_of_mem hγmem, hγq⟩
            · exact ⟨hqX, γs, Finset.mem_insert_self _ _, hmem⟩
        have hdisj : Disjoint (X.filter fun q => ∃ γ ∈ Γ₀, DirMem γ p q)
            (X.filter fun q => DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q) := by
          apply Finset.disjoint_left.mpr
          intro q hqC hqR
          exact ((Finset.mem_filter.mp hqR).2.2) ((Finset.mem_filter.mp hqC).2)
        have hsum : ProjectiveFamily.degree (insert γs Γ₀) =
            γs.degree + ProjectiveFamily.degree Γ₀ :=
          Finset.sum_insert hnotmem
        have hdeg₁ : t * (ProjectiveFamily.degree (insert γs Γ₀) : ℝ) ≤
            ((X.filter fun q => ∃ γ ∈ insert γs Γ₀, DirMem γ p q).card : ℝ) := by
          have e1 : t * (ProjectiveFamily.degree (insert γs Γ₀) : ℝ)
              = t * (ProjectiveFamily.degree Γ₀ : ℝ) + t * (γs.degree : ℝ) := by
            rw [hsum]
            push_cast
            ring
          have e2 : ((X.filter fun q => ∃ γ ∈ insert γs Γ₀, DirMem γ p q).card : ℝ)
              = ((X.filter fun q => ∃ γ ∈ Γ₀, DirMem γ p q).card : ℝ) +
                ((X.filter fun q => DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q).card : ℝ) := by
            rw [hC₁, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
          rw [e1, e2]
          exact add_le_add hdeg₀ (le_of_lt hlt_s)
        have hdir₁ : IsDirectionalFamily (insert γs Γ₀) := by
          intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hmem
          · exact ⟨hirr_s, hdim_s, hspan_s⟩
          · exact hdir₀ γ hmem
        have hRpos : 0 < (X.filter fun q =>
            DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q).card := by
          have hlt : (0 : ℝ) <
              ((X.filter fun q => DirMem γs p q ∧ ¬∃ γ' ∈ Γ₀, DirMem γ' p q).card : ℝ) :=
            lt_trans hpos hlt_s
          exact_mod_cast hlt
        obtain ⟨q₀, hq₀mem⟩ := Finset.card_pos.mp hRpos
        obtain ⟨hq₀X, hq₀dir, hq₀nmem⟩ := Finset.mem_filter.mp hq₀mem
        have hq₀RHS : q₀ ∈ X.filter fun q => ¬∃ γ ∈ Γ₀, DirMem γ p q :=
          Finset.mem_filter.mpr ⟨hq₀X, hq₀nmem⟩
        have hq₀nLHS : q₀ ∉ X.filter fun q => ¬∃ γ ∈ insert γs Γ₀, DirMem γ p q := by
          intro hcon
          obtain ⟨-, hn⟩ := Finset.mem_filter.mp hcon
          exact hn ⟨γs, Finset.mem_insert_self _ _, hq₀dir⟩
        have hstrict : (X.filter fun q => ¬∃ γ ∈ insert γs Γ₀, DirMem γ p q) ⊂
            (X.filter fun q => ¬∃ γ ∈ Γ₀, DirMem γ p q) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, ?_⟩
          · intro q hq
            obtain ⟨hqX, hn⟩ := Finset.mem_filter.mp hq
            apply Finset.mem_filter.mpr
            refine ⟨hqX, ?_⟩
            rintro ⟨γ, hγmem, hγq⟩
            exact hn ⟨γ, Finset.mem_insert_of_mem hγmem, hγq⟩
          · intro heq
            exact hq₀nLHS (heq.symm ▸ hq₀RHS)
        have hle : ((X.filter fun q => ¬∃ γ ∈ insert γs Γ₀, DirMem γ p q).card) ≤ k :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hstrict) hsmall)
        obtain ⟨Γ, hsub, hdir, hdegC, hres⟩ := ih _ hdir₁ hdeg₁ hle
        exact ⟨Γ, (Finset.subset_insert _ _).trans hsub, hdir, hdegC, hres⟩
      · refine ⟨Γ₀, Finset.Subset.refl _, hdir₀, hdeg₀, fun γ hirr hdim hspan => ?_⟩
        exact le_of_not_gt (fun hlt => hviol ⟨γ, hirr, hdim, hspan, hlt⟩)
  have hdeg_empty : t * (ProjectiveFamily.degree (∅ : ProjectiveFamily.Family d) : ℝ) ≤
      ((X.filter fun q => ∃ γ ∈ (∅ : ProjectiveFamily.Family d), DirMem γ p q).card : ℝ) := by
    simp [ProjectiveFamily.degree]
  have hunc_empty : ((X.filter fun q =>
      ¬∃ γ ∈ (∅ : ProjectiveFamily.Family d), DirMem γ p q).card) ≤ X.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨Γ, -, hdir, hdegC, hres⟩ := key X.card (∅ : ProjectiveFamily.Family d)
    (fun γ h => absurd h (Finset.notMem_empty γ)) hdeg_empty hunc_empty
  refine ⟨Γ, hdir, ?_, hres⟩
  calc t * (ProjectiveFamily.degree Γ : ℝ) ≤
        ((X.filter fun q => ∃ γ ∈ Γ, DirMem γ p q).card : ℝ) := hdegC
    _ ≤ (X.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
open Classical in
theorem exists_light_greedy_selection (hd : 3 ≤ d) (hIH : IH d) :
    ∃ H K c : ℝ, 2 ≤ H ∧ 0 < K ∧ 0 < c ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ,
      ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
        ∃ G : Finset (RPoint d × RPoint d), IsSymmSelection P G ∧
          c * (P.card : ℝ) ^ 2 ≤ G.card ∧
          (∀ e ∈ G, (occ P (affineSpan ℝ {e.1, e.2}) : ℝ) ≤ H) ∧
          ∀ p : RPoint d, ∀ γ : ProjectiveVariety d, γ.IsIrreducible → γ.dimension = 1 →
            SpansAtMostPlane γ →
            (((star G p).filter fun q => DirMem γ p q).card : ℝ) ≤
              K * Ascale d P.card * (γ.degree : ℝ) := by
  classical
  obtain ⟨η, δ₀, εsc, hη, hδ₀, hεsc, Nsc, hsc⟩ := SparseCones.sparse_cones hd hIH
  obtain ⟨Cr, hCr, hrich⟩ := card_pairs_on_rich_lines
  have hCrne : Cr ≠ 0 := ne_of_gt hCr
  have hηne : η ≠ 0 := ne_of_gt hη
  have hδ₀ne : δ₀ ≠ 0 := ne_of_gt hδ₀
  have hH2 : (2 : ℝ) ≤ 2 + 4 * Cr / η :=
    le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by norm_num) (le_of_lt hCr)) (le_of_lt hη))
  have hKpos : (0 : ℝ) < δ₀⁻¹ := inv_pos.mpr hδ₀
  have hcpos : (0 : ℝ) < η / 2 := by linarith
  have hεpos : (0 : ℝ) < min εsc (η / (8 * Cr)) :=
    lt_min hεsc (div_pos hη (mul_pos (by norm_num) hCr))
  have hCH : Cr / (2 + 4 * Cr / η) ≤ η / 4 := by
    have hHpos : (0 : ℝ) < 2 + 4 * Cr / η := by linarith [hH2]
    rw [div_le_iff₀ hHpos]
    have e : η / 4 * (4 * Cr / η) = Cr := by field_simp
    have hge : 4 * Cr / η ≤ 2 + 4 * Cr / η := le_add_of_nonneg_left (by norm_num)
    calc Cr = η / 4 * (4 * Cr / η) := e.symm
      _ ≤ η / 4 * (2 + 4 * Cr / η) :=
          mul_le_mul_of_nonneg_left hge (div_nonneg (le_of_lt hη) (by norm_num))
  have h2C : 2 * Cr * (min εsc (η / (8 * Cr))) ≤ η / 4 := by
    have h1 : 2 * Cr * (min εsc (η / (8 * Cr))) ≤ 2 * Cr * (η / (8 * Cr)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _)
        (mul_nonneg (by norm_num) (le_of_lt hCr))
    have e : 2 * Cr * (η / (8 * Cr)) = η / 4 := by field_simp; ring
    calc 2 * Cr * (min εsc (η / (8 * Cr))) ≤ 2 * Cr * (η / (8 * Cr)) := h1
      _ = η / 4 := e
  have hmain : ∀ P : Finset (RPoint d), max Nsc 2 ≤ P.card →
      Mcount P ≤ min εsc (η / (8 * Cr)) * Ascale d P.card →
      ∃ G : Finset (RPoint d × RPoint d), IsSymmSelection P G ∧
        η / 2 * (P.card : ℝ) ^ 2 ≤ G.card ∧
        (∀ e ∈ G, (occ P (affineSpan ℝ {e.1, e.2}) : ℝ) ≤ 2 + 4 * Cr / η) ∧
        ∀ p : RPoint d, ∀ γ : ProjectiveVariety d, γ.IsIrreducible → γ.dimension = 1 →
          SpansAtMostPlane γ →
          (((star G p).filter fun q => DirMem γ p q).card : ℝ) ≤
            δ₀⁻¹ * Ascale d P.card * (γ.degree : ℝ) := by
    intro P hN hM
    have hNsc : Nsc ≤ P.card := le_trans (Nat.le_max_left _ _) hN
    have hN2 : 2 ≤ P.card := le_trans (Nat.le_max_right _ _) hN
    have hcard1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ P.card)
    have hcardpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast (by omega : 0 < P.card)
    have hN0 : (0 : ℝ) ≤ (P.card : ℝ) := le_of_lt hcardpos
    have hApos : (0 : ℝ) < Ascale d P.card := by
      dsimp [Ascale]
      exact Real.rpow_pos_of_pos hcardpos _
    have hA0 : (0 : ℝ) ≤ Ascale d P.card := le_of_lt hApos
    have hAN : Ascale d P.card ≤ (P.card : ℝ) := by
      dsimp [Ascale]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hexp : (2 : ℝ) / (d : ℝ) ≤ 1 := by
        rw [div_le_one hdpos]
        exact_mod_cast (by omega : 2 ≤ d)
      calc ((P.card : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ≤ (P.card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hcard1 hexp
        _ = (P.card : ℝ) := Real.rpow_one _
    have hMsc : Mcount P ≤ εsc * Ascale d P.card :=
      hM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hA0)
    have hM0 : (0 : ℝ) ≤ Mcount P := by dsimp [Mcount]; positivity
    have hlinecap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        (occ P (affineSpan ℝ ({p, q} : Set (RPoint d))) : ℝ) ≤ 2 * Mcount P := by
      intro p hp q hq hpq
      have hfr : Module.finrank ℝ (affineSpan ℝ ({p, q} : Set (RPoint d))).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair]
        have hv : p -ᵥ q ≠ (0 : RPoint d) := by
          intro hv
          exact hpq (vsub_eq_zero_iff_eq.mp hv)
        exact finrank_span_singleton hv
      have hcap := card_inter_line_le P _ (le_of_eq hfr)
      simp only [occ]
      exact le_trans hcap (by linarith)
    have hRbound : ((P.offDiag.filter fun e => (2 + 4 * Cr / η) <
        (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ)).card : ℝ) ≤
        Cr * ((P.card : ℝ) ^ 2 / (2 + 4 * Cr / η) + (P.card : ℝ) * (2 * Mcount P)) :=
      hrich P _ _ hH2 (mul_nonneg (by norm_num) hM0) hlinecap
    have hall : ∀ p : RPoint d, ∃ Γp : ProjectiveFamily.Family d,
        IsDirectionalFamily Γp ∧
          δ₀⁻¹ * Ascale d P.card * (ProjectiveFamily.degree Γp : ℝ) ≤
            ((P.filter fun q => q ≠ p ∧
              (occ P (affineSpan ℝ ({p, q} : Set (RPoint d))) : ℝ) ≤
                2 + 4 * Cr / η).card : ℝ) ∧
          ∀ γ : ProjectiveVariety d, γ.IsIrreducible → γ.dimension = 1 → SpansAtMostPlane γ →
            ((((P.filter fun q => q ≠ p ∧
              (occ P (affineSpan ℝ ({p, q} : Set (RPoint d))) : ℝ) ≤
                2 + 4 * Cr / η).filter
              fun q => DirMem γ p q ∧ ¬∃ γ' ∈ Γp, DirMem γ' p q).card : ℝ)) ≤
              δ₀⁻¹ * Ascale d P.card * (γ.degree : ℝ) := by
      intro p
      have hpnX : p ∉ P.filter fun q => q ≠ p ∧
          (occ P (affineSpan ℝ ({p, q} : Set (RPoint d))) : ℝ) ≤ 2 + 4 * Cr / η := by
        intro hcon
        obtain ⟨-, hne, -⟩ := Finset.mem_filter.mp hcon
        exact hne rfl
      have htpos : (0 : ℝ) < δ₀⁻¹ * Ascale d P.card := mul_pos hKpos hApos
      exact exists_greedy_family p _ hpnX _ htpos
    choose Γ hΓ using hall
    set C : RPoint d → ProjectiveFamily.Family d :=
      fun p => if p ∈ P then Γ p else ∅ with hCdef
    set G : Finset (RPoint d × RPoint d) := P.offDiag.filter fun e =>
      (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ) ≤ 2 + 4 * Cr / η ∧
      (¬∃ γ' ∈ Γ e.1, DirMem γ' e.1 e.2) ∧
      (¬∃ γ' ∈ Γ e.2, DirMem γ' e.2 e.1) with hGdef
    have hCeq : ∀ p ∈ P, C p = Γ p := fun p hp => if_pos hp
    have hGmem : ∀ e : RPoint d × RPoint d, e ∈ G ↔ e ∈ P.offDiag ∧
        (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ) ≤ 2 + 4 * Cr / η ∧
        (¬∃ γ' ∈ Γ e.1, DirMem γ' e.1 e.2) ∧
        (¬∃ γ' ∈ Γ e.2, DirMem γ' e.2 e.1) := by
      intro e
      simp only [hGdef, Finset.mem_filter]
    have hsel : IsSymmSelection P G := by
      refine ⟨by rw [hGdef]; exact Finset.filter_subset _ _, ?_⟩
      intro e he
      obtain ⟨heOff, hlight, hS1, hS2⟩ := (hGmem e).mp he
      refine (hGmem e.swap).mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [Finset.mem_offDiag] at heOff ⊢
        obtain ⟨h1, h2, hne⟩ := heOff
        simp only [Prod.fst_swap, Prod.snd_swap]
        exact ⟨h2, h1, Ne.symm hne⟩
      · simp only [Prod.fst_swap, Prod.snd_swap]
        have hpc : ({e.2, e.1} : Set (RPoint d)) = {e.1, e.2} := Set.pair_comm _ _
        rw [hpc]
        exact hlight
      · simp only [Prod.fst_swap, Prod.snd_swap]
        exact hS2
      · simp only [Prod.fst_swap, Prod.snd_swap]
        exact hS1
    have hGlight : ∀ e ∈ G, (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ) ≤
        2 + 4 * Cr / η := by
      intro e he
      exact ((hGmem e).mp he).2.1
    have hGcurve : ∀ (p : RPoint d) (γ : ProjectiveVariety d), γ.IsIrreducible →
        γ.dimension = 1 → SpansAtMostPlane γ →
        (((star G p).filter fun q => DirMem γ p q).card : ℝ) ≤
          δ₀⁻¹ * Ascale d P.card * (γ.degree : ℝ) := by
      intro p γ hirr hdim hspan
      obtain ⟨-, -, hpres⟩ := hΓ p
      apply le_trans _ (hpres γ hirr hdim hspan)
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqstar, hqdir⟩ := Finset.mem_filter.mp hq
      have hmem : (p, q) ∈ G := mem_pair_of_mem_star hqstar
      obtain ⟨hoff, hlight, hncov1, -⟩ := (hGmem (p, q)).mp hmem
      obtain ⟨-, hqP, hqne⟩ := Finset.mem_offDiag.mp hoff
      apply Finset.mem_filter.mpr
      refine ⟨?_, hqdir, hncov1⟩
      apply Finset.mem_filter.mpr
      exact ⟨hqP, Ne.symm hqne, hlight⟩
    have hCdir : ∀ p ∈ P, IsDirectionalFamily (C p) := by
      intro p hp
      rw [hCeq p hp]
      exact ((hΓ p).1)
    have hCdeg : ∀ p ∈ P, (ProjectiveFamily.degree (C p) : ℝ) ≤
        δ₀ * (P.card : ℝ) / Ascale d P.card := by
      intro p hp
      rw [hCeq p hp]
      obtain ⟨-, hpdeg, -⟩ := hΓ p
      have hXpN : ((P.filter fun q => q ≠ p ∧
          (occ P (affineSpan ℝ ({p, q} : Set (RPoint d))) : ℝ) ≤
            2 + 4 * Cr / η).card : ℝ) ≤ (P.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h1 : δ₀⁻¹ * Ascale d P.card * (ProjectiveFamily.degree (Γ p) : ℝ) ≤
          (P.card : ℝ) := le_trans hpdeg hXpN
      rw [le_div_iff₀ hApos]
      have hKδ : δ₀ * δ₀⁻¹ = 1 := mul_inv_cancel₀ hδ₀ne
      have e : (ProjectiveFamily.degree (Γ p) : ℝ) * Ascale d P.card =
          δ₀ * (δ₀⁻¹ * Ascale d P.card * (ProjectiveFamily.degree (Γ p) : ℝ)) := by
        calc (ProjectiveFamily.degree (Γ p) : ℝ) * Ascale d P.card
              = (δ₀ * δ₀⁻¹) * ((ProjectiveFamily.degree (Γ p) : ℝ) * Ascale d P.card) := by
                rw [hKδ, one_mul]
          _ = δ₀ * (δ₀⁻¹ * Ascale d P.card * (ProjectiveFamily.degree (Γ p) : ℝ)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (le_of_lt hδ₀)
    have hU : η * (P.card : ℝ) ^ 2 ≤ ((uncoveredPairs P C).card : ℝ) :=
      hsc P hNsc hMsc C hCdir hCdeg
    have hunion : uncoveredPairs P C ⊆ G ∪ P.offDiag.filter fun e => (2 + 4 * Cr / η) <
        (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ) := by
      intro e he
      obtain ⟨heOff, hn1, hn2⟩ := Finset.mem_filter.mp (show e ∈ P.offDiag.filter _ from he)
      have hn1' : ¬∃ γ' ∈ C e.1, DirMem γ' e.1 e.2 := hn1
      have hn2' : ¬∃ γ' ∈ C e.2, DirMem γ' e.2 e.1 := hn2
      have he1P : e.1 ∈ P := (Finset.mem_offDiag.mp heOff).1
      have he2P : e.2 ∈ P := (Finset.mem_offDiag.mp heOff).2.1
      by_cases hlight : (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ) ≤
          2 + 4 * Cr / η
      · apply Finset.mem_union.mpr
        apply Or.inl
        refine (hGmem e).mpr ⟨heOff, hlight, ?_, ?_⟩
        · intro hcon
          obtain ⟨γ', hmem, hq⟩ := hcon
          exact hn1' ⟨γ', (hCeq e.1 he1P).symm ▸ hmem, hq⟩
        · intro hcon
          obtain ⟨γ', hmem, hq⟩ := hcon
          exact hn2' ⟨γ', (hCeq e.2 he2P).symm ▸ hmem, hq⟩
      · apply Finset.mem_union.mpr
        apply Or.inr
        apply Finset.mem_filter.mpr
        exact ⟨heOff, lt_of_not_ge hlight⟩
    have hGU : ((uncoveredPairs P C).card : ℝ) ≤ (G.card : ℝ) +
        ((P.offDiag.filter fun e => (2 + 4 * Cr / η) <
          (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ)).card : ℝ) := by
      calc ((uncoveredPairs P C).card : ℝ)
            ≤ ((((G ∪ P.offDiag.filter fun e => (2 + 4 * Cr / η) <
                (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ)).card : ℕ)) : ℝ) :=
              by exact_mod_cast Finset.card_le_card hunion
        _ ≤ (G.card : ℝ) +
              ((P.offDiag.filter fun e => (2 + 4 * Cr / η) <
                (occ P (affineSpan ℝ ({e.1, e.2} : Set (RPoint d))) : ℝ)).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
    have hM2 : (P.card : ℝ) * (2 * Mcount P) ≤
        2 * (min εsc (η / (8 * Cr))) * (P.card : ℝ) ^ 2 := by
      have h1 : (P.card : ℝ) * (2 * Mcount P) ≤
          (P.card : ℝ) * (2 * (min εsc (η / (8 * Cr)) * Ascale d P.card)) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        have hM' := hM
        linarith
      have hNA : (P.card : ℝ) * Ascale d P.card ≤ (P.card : ℝ) ^ 2 := by
        calc (P.card : ℝ) * Ascale d P.card ≤ (P.card : ℝ) * (P.card : ℝ) :=
              mul_le_mul_of_nonneg_left hAN hN0
          _ = (P.card : ℝ) ^ 2 := by ring
      have h2 : (P.card : ℝ) * (2 * (min εsc (η / (8 * Cr)) * Ascale d P.card)) ≤
          2 * (min εsc (η / (8 * Cr))) * (P.card : ℝ) ^ 2 := by
        have e : (P.card : ℝ) * (2 * (min εsc (η / (8 * Cr)) * Ascale d P.card)) =
            2 * (min εsc (η / (8 * Cr))) * ((P.card : ℝ) * Ascale d P.card) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hNA
          (mul_nonneg (by norm_num) (le_of_lt hεpos))
      exact le_trans h1 h2
    have hCrH : Cr * ((P.card : ℝ) ^ 2 / (2 + 4 * Cr / η)) ≤
        (η / 4) * (P.card : ℝ) ^ 2 := by
      have e : Cr * ((P.card : ℝ) ^ 2 / (2 + 4 * Cr / η)) =
          (Cr / (2 + 4 * Cr / η)) * (P.card : ℝ) ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hCH (pow_nonneg hN0 2)
    have hCre2 : Cr * ((P.card : ℝ) * (2 * Mcount P)) ≤ (η / 4) * (P.card : ℝ) ^ 2 := by
      have h1 : Cr * ((P.card : ℝ) * (2 * Mcount P)) ≤
          Cr * (2 * (min εsc (η / (8 * Cr))) * (P.card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hM2 (le_of_lt hCr)
      have h2 : Cr * (2 * (min εsc (η / (8 * Cr))) * (P.card : ℝ) ^ 2) ≤
          (η / 4) * (P.card : ℝ) ^ 2 := by
        have e : Cr * (2 * (min εsc (η / (8 * Cr))) * (P.card : ℝ) ^ 2) =
            (2 * Cr * (min εsc (η / (8 * Cr)))) * (P.card : ℝ) ^ 2 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right h2C (pow_nonneg hN0 2)
      exact le_trans h1 h2
    have hcard_le : (η / 2) * (P.card : ℝ) ^ 2 ≤ (G.card : ℝ) := by
      linarith [hU, hGU, hRbound, hM2, hCrH, hCre2]
    exact ⟨G, hsel, hcard_le, hGlight, hGcurve⟩
  exact ⟨2 + 4 * Cr / η, δ₀⁻¹, η / 2, hH2, hKpos, hcpos,
    min εsc (η / (8 * Cr)), hεpos, max Nsc 2, hmain⟩
open Classical in
theorem directionCaps_of_light_greedy (hd : 3 ≤ d) (hIH : IH d) (H K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ,
      ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
      ∀ G : Finset (RPoint d × RPoint d), IsSymmSelection P G →
        (∀ e ∈ G, (occ P (affineSpan ℝ {e.1, e.2}) : ℝ) ≤ H) →
        (∀ p : RPoint d, ∀ γ : ProjectiveVariety d, γ.IsIrreducible → γ.dimension = 1 →
          SpansAtMostPlane γ →
          (((star G p).filter fun q => DirMem γ p q).card : ℝ) ≤
            K * Ascale d P.card * (γ.degree : ℝ)) →
        ∀ p : RPoint d, ∀ Y : ProjectiveVariety d, Y.IsIrreducible →
          (((star G p).filter fun q => DirMem Y p q).card : ℝ) ≤
            C * (Y.degree : ℝ) * Ascale d P.card ^ Y.dimension := by
  obtain ⟨C, hC, ε, hε, hcore⟩ := direction_caps_core hd hIH
    (Request.directionVarietyBasics d) (Request.zeroDimDirectionLocus d)
    (Request.directionHyperplaneSections d) (Request.curveLinearSections d) H K
  refine ⟨C, hC, ε, hε, 1, ?_⟩
  intro P hP hMP G hG hlight hgreedy p Y hY
  exact hcore P hP hMP G hG (by simpa only [occ] using hlight) hgreedy p Y hY
open Classical in
theorem exists_selection_directionCaps (hd : 3 ≤ d) (hIH : IH d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ N₀ : ℕ,
      ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
        ∃ G : Finset (RPoint d × RPoint d), IsSymmSelection P G ∧
          c * (P.card : ℝ) ^ 2 ≤ G.card ∧
          ∀ p : RPoint d, ∀ Y : ProjectiveVariety d, Y.IsIrreducible →
            (((star G p).filter fun q => DirMem Y p q).card : ℝ) ≤
              C * (Y.degree : ℝ) * Ascale d P.card ^ Y.dimension := by
  classical
  obtain ⟨H, K, c, hH, hK, hc, ε₁, hε₁, N₁, hG⟩ :=
    exists_light_greedy_selection hd hIH
  obtain ⟨C, hC, ε₂, hε₂, N₂, hCap⟩ := directionCaps_of_light_greedy hd hIH H K
  refine ⟨c, C, hc, hC, min ε₁ ε₂, lt_min hε₁ hε₂, max N₁ N₂, ?_⟩
  intro P hN hM
  have hN₁ : N₁ ≤ P.card := le_trans (Nat.le_max_left _ _) hN
  have hN₂ : N₂ ≤ P.card := le_trans (Nat.le_max_right _ _) hN
  have hA_nonneg : 0 ≤ Ascale d P.card := by
    dsimp [Ascale]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hM₁ : Mcount P ≤ ε₁ * Ascale d P.card :=
    hM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hA_nonneg)
  have hM₂ : Mcount P ≤ ε₂ * Ascale d P.card :=
    hM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hA_nonneg)
  obtain ⟨G, hGs, hGc, hGl, hGg⟩ := hG P hN₁ hM₁
  exact ⟨G, hGs, hGc, fun p Y hY => hCap P hN₂ hM₂ G hGs hGl hGg p Y hY⟩
end Reduction
end
end DistinctDistances
end

-- DistinctDistances.TrackE.StarRankInputs
noncomputable section
namespace DistinctDistances.Reduction
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
def starDirections (p : RPoint d) (T : Finset (RPoint d)) : Set (ProjectivePoint d) :=
  {z | ∃ q ∈ T, ∃ h : cplx q ≠ cplx p,
    radialProjection (cplx p) (cplx q) h = z}
theorem star_envelope_physical_kernel (p : RPoint d) (T : Finset (RPoint d)) (hp : p ∉ T)
    (D : ℕ) (V : ProjectiveVariety d)
    (hkernel : ∀ f : Poly d, f.IsHomogeneous D →
      (f ∈ V.ideal ↔ ∀ v ∈ ProjectiveVariety.nonzeroRepresentatives (starDirections p T),
        MvPolynomial.eval v f = 0)) :
    ∀ f : Poly d, f.IsHomogeneous D →
      (f ∈ V.ideal ↔ ∀ q ∈ T, MvPolynomial.eval (cplx (q - p)) f = 0) := by
  intro f hf
  have hdisp (q : RPoint d) : cplx (q - p) = cplx q - cplx p := by
    ext i
    simp [cplx, PiLp.sub_apply]
  have hneq (q : RPoint d) (hq : q ∈ T) : cplx q ≠ cplx p := by
    intro h
    have hqp : q = p := Bridges.cplx_injective h
    exact hp (hqp ▸ hq)
  constructor
  · intro hfV q hq
    have hqc := hneq q hq
    have hdispNe : cplx (q - p) ≠ 0 := by
      rw [hdisp]
      exact sub_ne_zero.mpr hqc
    have hz : radialProjection (cplx p) (cplx q) hqc ∈ starDirections p T :=
      ⟨q, hq, hqc, rfl⟩
    have hproj : Projectivization.mk ℂ (cplx (q - p)) hdispNe =
        radialProjection (cplx p) (cplx q) hqc := by
      unfold radialProjection
      apply (Projectivization.mk_eq_mk_iff' ℂ (cplx (q - p))
        (cplx q - cplx p) hdispNe (sub_ne_zero.mpr hqc)).2
      exact ⟨1, by simpa [hdisp]⟩
    have hrep : cplx (q - p) ∈
        ProjectiveVariety.nonzeroRepresentatives (starDirections p T) := by
      refine ⟨hdispNe, ?_⟩
      rw [hproj]
      exact hz
    exact (hkernel f hf).mp hfV (cplx (q - p)) hrep
  · intro hphysical
    apply (hkernel f hf).mpr
    intro v hv
    obtain ⟨hv0, hz⟩ := hv
    change Projectivization.mk ℂ v hv0 ∈ starDirections p T at hz
    obtain ⟨q, hq, hqc, hdir⟩ := hz
    have hdispNe : cplx (q - p) ≠ 0 := by
      rw [hdisp]
      exact sub_ne_zero.mpr hqc
    have hproj : Projectivization.mk ℂ v hv0 =
        Projectivization.mk ℂ (cplx (q - p)) hdispNe := by
      calc
        Projectivization.mk ℂ v hv0 = radialProjection (cplx p) (cplx q) hqc := hdir.symm
        _ = Projectivization.mk ℂ (cplx (q - p)) hdispNe := by
          unfold radialProjection
          apply (Projectivization.mk_eq_mk_iff' ℂ (cplx q - cplx p)
            (cplx (q - p)) (sub_ne_zero.mpr hqc) hdispNe).2
          exact ⟨1, by simpa [hdisp]⟩
    obtain ⟨a, ha⟩ :=
      (Projectivization.mk_eq_mk_iff' ℂ v (cplx (q - p)) hv0 hdispNe).mp hproj
    rw [← ha, Bridges.homogeneous_eval_smul f hf a (cplx (q - p)),
      hphysical q hq, mul_zero]
theorem star_family_covers_partners (p : RPoint d) (T : Finset (RPoint d)) (hp : p ∉ T)
    (V : ProjectiveVariety d) (F : ProjectiveFamily.Family d)
    (hpoints : starDirections p T ⊆ V.points) (hlocus : ProjectiveFamily.locus F = V) :
    ∀ q ∈ T, ∃ Y ∈ F, DirMem Y p q := by
  intro q hq
  have hqc : cplx q ≠ cplx p := by
    intro h
    have hqp : q = p := Bridges.cplx_injective h
    exact hp (hqp ▸ hq)
  have hz : radialProjection (cplx p) (cplx q) hqc ∈ starDirections p T :=
    ⟨q, hq, hqc, rfl⟩
  have hzV := hpoints hz
  rw [← hlocus, ProjectiveFamily.points_locus] at hzV
  obtain ⟨Y, hY⟩ := Set.mem_iUnion.mp hzV
  obtain ⟨hYF, hzY⟩ := Set.mem_iUnion.mp hY
  exact ⟨Y, hYF, hqc, hzY⟩
theorem star_rank_weighted_count (p : RPoint d) (T : Finset (RPoint d))
    (F : ProjectiveFamily.Family d) (C A : ℝ) (hC : 0 < C) (hA : 1 ≤ A)
    (hcover : ∀ q ∈ T, ∃ Y ∈ F, DirMem Y p q)
    (hcount : ∀ Y ∈ F,
      ((T.filter fun q => DirMem Y p q).card : ℝ) ≤ C * (Y.degree : ℝ) * A ^ Y.dimension) :
    (T.card : ℝ) ≤ C * ∑ Y ∈ F, (Y.degree : ℝ) * A ^ Y.dimension := by
  classical
  have hcover' : T ⊆ F.biUnion fun Y => T.filter fun q => DirMem Y p q := by
    intro q hq
    obtain ⟨Y, hY, hdir⟩ := hcover q hq
    exact Finset.mem_biUnion.mpr
      ⟨Y, hY, Finset.mem_filter.mpr ⟨hq, hdir⟩⟩
  have hcard : (T.card : ℝ) ≤
      ∑ Y ∈ F, ((T.filter fun q => DirMem Y p q).card : ℝ) := by
    have hnat : T.card ≤ (F.biUnion fun Y => T.filter fun q => DirMem Y p q).card :=
      Finset.card_le_card hcover'
    have hsumNat : (F.biUnion fun Y => T.filter fun q => DirMem Y p q).card ≤
        ∑ Y ∈ F, (T.filter fun q => DirMem Y p q).card := Finset.card_biUnion_le
    exact_mod_cast hnat.trans hsumNat
  calc
    (T.card : ℝ) ≤ ∑ Y ∈ F, ((T.filter fun q => DirMem Y p q).card : ℝ) := hcard
    _ ≤ ∑ Y ∈ F, C * (Y.degree : ℝ) * A ^ Y.dimension :=
      Finset.sum_le_sum fun Y hY => hcount Y hY
    _ = C * ∑ Y ∈ F, (Y.degree : ℝ) * A ^ Y.dimension := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Y hY
      ring
theorem star_rank_weighted_compare (F : ProjectiveFamily.Family d) (A : ℝ) (hA : 1 ≤ A)
    (D : ℕ) (hD : 1 ≤ D) (hAD : A ≤ 2 * (D : ℝ))
    (hF : ∀ Y ∈ F, Y.IsIrreducible ∧ Y.dimension ≤ d) :
    (∑ Y ∈ F, (Y.degree : ℝ) * A ^ Y.dimension) ≤
      (2 : ℝ) ^ d * (TrackA.projectiveWeightedDegree F D : ℝ) := by
  have hterm (Y : ProjectiveVariety d) (hY : Y ∈ F) :
      (Y.degree : ℝ) * A ^ Y.dimension ≤
        (2 : ℝ) ^ d * ((Y.degree : ℝ) * (D : ℝ) ^ Y.dimension) := by
    obtain ⟨hYi, hdim⟩ := hF Y hY
    have hdegreeCone : 1 ≤ Y.affineCone.degree :=
      AffineVariety.one_le_degree _ hYi.ne_top
    have hdegreeQ : 1 ≤ Y.degree := by
      rw [← ProjectiveVariety.degree_cone Y]
      exact hdegreeCone
    have hdegree : 0 ≤ (Y.degree : ℝ) := by
      have hdegreeQ0 : (0 : ℚ) ≤ Y.degree := le_trans (by norm_num) hdegreeQ
      exact_mod_cast hdegreeQ0
    have hpow : A ^ Y.dimension ≤ (2 : ℝ) ^ d * (D : ℝ) ^ Y.dimension := by
      calc
        A ^ Y.dimension ≤ (2 * (D : ℝ)) ^ Y.dimension :=
          pow_le_pow_left₀ (by linarith [hA]) hAD _
        _ = (2 : ℝ) ^ Y.dimension * (D : ℝ) ^ Y.dimension := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ d * (D : ℝ) ^ Y.dimension := by
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hdim)
            (by positivity)
    calc
      (Y.degree : ℝ) * A ^ Y.dimension ≤
          (Y.degree : ℝ) * ((2 : ℝ) ^ d * (D : ℝ) ^ Y.dimension) :=
        mul_le_mul_of_nonneg_left hpow hdegree
      _ = (2 : ℝ) ^ d * ((Y.degree : ℝ) * (D : ℝ) ^ Y.dimension) := by ring
  have hsum :
      (∑ Y ∈ F, (Y.degree : ℝ) * A ^ Y.dimension) ≤
        (2 : ℝ) ^ d * ∑ Y ∈ F, (Y.degree : ℝ) * (D : ℝ) ^ Y.dimension := by
    calc
      (∑ Y ∈ F, (Y.degree : ℝ) * A ^ Y.dimension) ≤
          ∑ Y ∈ F, (2 : ℝ) ^ d * ((Y.degree : ℝ) * (D : ℝ) ^ Y.dimension) := by
        apply Finset.sum_le_sum
        intro Y hY
        exact hterm Y hY
      _ = (2 : ℝ) ^ d * ∑ Y ∈ F, (Y.degree : ℝ) * (D : ℝ) ^ Y.dimension := by
        rw [Finset.mul_sum]
  have hcast :
      (TrackA.projectiveWeightedDegree F D : ℝ) =
        ∑ Y ∈ F, (Y.degree : ℝ) * (D : ℝ) ^ Y.dimension := by
    simp [TrackA.projectiveWeightedDegree]
  simpa only [hcast] using hsum
end
end DistinctDistances.Reduction
end

-- DistinctDistances.TrackE.Requests
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace Request
open Classical in
open Classical in
open Classical in
def RichMotions : Prop :=
  ∃ Crich Krich : ℝ, 0 < Crich ∧ 0 < Krich ∧
    ∀ (P : Finset (RPoint 3)) (R : RPoint 3 ≃ₗᵢ[ℝ] RPoint 3), 2 ≤ P.card →
      Mcount P ≤ Ascale 3 P.card →
      ∃ G : Finset (RPoint 3 ≃ᵃⁱ[ℝ] RPoint 3),
        (∀ g : RPoint 3 ≃ᵃⁱ[ℝ] RPoint 3,
          Crich * Ascale 3 P.card ≤ ((P.filter fun p => g p ∈ P.image R).card : ℝ) → g ∈ G) ∧
        ∑ g ∈ G, (((P.filter fun p => g p ∈ P.image R).card : ℝ)) ^ 2 ≤
          Krich * (P.card : ℝ) ^ 4 / Ascale 3 P.card
open Classical in
def UniformConcentration (e : ℕ) : Prop :=
  ∀ C₀ : ℝ, 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧ ∀ (A : ℝ), 1 ≤ A →
  ∀ Λ : Finset ((Fin e → ℂ) × (Fin e → ℂ)),
    (∀ l ∈ Λ, l.1 ≠ 0 ∧ ∑ i, l.2 i * l.1 i = 0) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, ∀ c : ℂ, l' = c • l → l' = l) →
    (∀ l ∈ Λ, ∃ (k : ℕ) (f : MvPolynomial (Fin e ⊕ Fin e) ℂ), 1 ≤ k ∧ (k : ℝ) ≤ C₀ * A ∧
      f.IsHomogeneous k ∧ MvPolynomial.eval (Sum.elim l.1 l.2) f ≠ 0 ∧
      ∀ l' ∈ Λ, l' ≠ l → MvPolynomial.eval (Sum.elim l'.1 l'.2) f = 0) →
    (∀ L : Submodule ℂ ((Fin e → ℂ) × (Fin e → ℂ)), Module.finrank ℂ L = e →
      (∀ x ∈ L, ∀ x' ∈ L, ∑ i, (x.2 i * x'.1 i + x'.2 i * x.1 i) = 0) →
      ((Λ.filter (· ∈ L)).card : ℝ) ≤ C₀ * A ^ (e - 2)) →
    ∀ V : AffineVariety (Fintype.card (SkewIdx e)), V.IsIrreducible →
    ∀ h : ℕ, 1 ≤ h → h < e - 1 → V.dimension = Nat.choose (e - 1) 2 + h →
      ((Λ.card : ℝ) ≤ C₀ * A ^ (e - 1) ∨
        ∃ g : Poly (Fintype.card (SkewIdx e)), g ≠ 0 ∧ (g.totalDegree : ℝ) ≤ C₀ * A ∧
          ∀ x ∈ V.points, MvPolynomial.eval x g = 0) →
      ((Λ.filter fun l => skewToPoint '' evalFlat l.1 l.2 ⊆ V.points).card : ℝ) ≤
        C * (V.degree : ℝ) * A ^ h
def HypersurfaceComponents (n : ℕ) : Prop :=
  ∀ g : Poly n, g ≠ 0 → ∃ F : Finset (AffineVariety n),
    (∀ V ∈ F, V.IsIrreducible ∧ V.dimension + 1 = n ∧
      ∀ x ∈ V.points, MvPolynomial.eval x g = 0) ∧
    (∑ V ∈ F, (V.degree : ℝ)) ≤ g.totalDegree ∧
    ∀ L : AffineSubspace ℂ (Point n), (L : Set (Point n)).Nonempty →
      (∀ x ∈ L, MvPolynomial.eval x g = 0) → ∃ V ∈ F, (L : Set (Point n)) ⊆ V.points
theorem hypersurfaceComponents (n : ℕ) : HypersurfaceComponents n :=
  Bridges.hypersurface_components n
theorem richMotions : RichMotions := by
  exact Bridges.rich_motions_rotated
theorem uniformConcentration (e : ℕ) (he : 3 ≤ e) : UniformConcentration e := by
  exact Bridges.uniform_concentration_bridge he
end Request
end
end DistinctDistances
end

-- DistinctDistances.TrackE.LocalAux
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
variable {d : ℕ}
theorem cplx_injective : Function.Injective (cplx (d := d)) := by
  intro a b h
  ext i
  have := congrFun h i
  simpa [cplx] using this
theorem cplx_eq_zero_iff (a : RPoint d) : cplx a = 0 ↔ a = 0 := by
  constructor
  · intro h; apply cplx_injective; rw [h]; ext i; simp [cplx]
  · rintro rfl; ext i; simp [cplx]
theorem sum_cplx_mul (a b : RPoint d) :
    ∑ i, cplx a i * cplx b i = ((inner ℝ a b : ℝ) : ℂ) := by
  simp only [cplx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem IndependentStar.exists_separator {D : ℕ} {p : RPoint d} {T : Finset (RPoint d)}
    (hT : IndependentStar D p T) {q : RPoint d} (hq : q ∈ T) :
    ∃ s : MvPolynomial (Fin d) ℂ, s.IsHomogeneous D ∧ MvPolynomial.aeval (cplx (q - p)) s = 1 ∧
      ∀ q' ∈ T, q' ≠ q → MvPolynomial.aeval (cplx (q' - p)) s = 0 := by
  classical
  let H := MvPolynomial.homogeneousSubmodule (Fin d) ℂ D
  let Φ : H →ₗ[ℂ] (T → ℂ) := LinearMap.pi fun q' : T => homEval d D (cplx ((q' : RPoint d) - p))
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hfmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    apply hf0
    have hker : ∀ s : H, f (Φ s) = 0 := by
      intro s
      have : f (Φ s) ∈ (LinearMap.range Φ).map f :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self Φ s)
      rw [hfmap] at this
      simpa using this
    have hexp : ∀ x : T → ℂ, f x = ∑ i : T, x i * f (Pi.single i 1) := by
      intro x
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show (Pi.single i (x i) : T → ℂ) = x i • Pi.single i 1 by
        rw [← Pi.single_smul]; simp]
      rw [map_smul, smul_eq_mul]
    have hc : ∀ i : T, f (Pi.single i 1) = 0 := by
      refine Fintype.linearIndependent_iff.mp hT (fun i => f (Pi.single i 1)) ?_
      apply LinearMap.ext
      intro s
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have := hker s
      rw [hexp] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro i _
      simp only [LinearMap.smul_apply, smul_eq_mul, Φ, LinearMap.pi_apply]
      ring
    apply LinearMap.pi_ext
    intro i x
    rw [show (Pi.single i x : T → ℂ) = x • Pi.single i 1 by rw [← Pi.single_smul]; simp,
      map_smul, hc i]
    simp
  obtain ⟨s, hs⟩ := hsurj (Pi.single ⟨q, hq⟩ 1)
  refine ⟨s.1, s.2, ?_, ?_⟩
  · have := congrFun hs ⟨q, hq⟩
    simpa [Φ, homEval] using this
  · intro q' hq' hne
    have := congrFun hs ⟨q', hq'⟩
    have hne' : (⟨q', hq'⟩ : T) ≠ ⟨q, hq⟩ := fun h => hne (congrArg Subtype.val h)
    simpa [Φ, homEval, Pi.single_apply, hne'] using this
theorem evalFlat_nonempty (u w : RPoint d) (hnorm : ‖u‖ = ‖w‖) (hv : u + w ≠ 0) :
    (evalFlat (cplx (u + w)) (cplx (u - w))).Nonempty := by
  set v := cplx (u + w)
  set y := cplx (u - w)
  set s : ℂ := ∑ j, v j * v j
  have hs : s ≠ 0 := by
    have h1 : s = ((inner ℝ (u + w) (u + w) : ℝ) : ℂ) := sum_cplx_mul _ _
    rw [h1, real_inner_self_eq_norm_sq]
    have : ‖u + w‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    exact_mod_cast pow_ne_zero 2 this
  have hyv : ∑ j, y j * v j = 0 := by
    have h1 : ∑ j, y j * v j = ((inner ℝ (u - w) (u + w) : ℝ) : ℂ) := sum_cplx_mul _ _
    rw [h1]
    have : inner ℝ (u - w) (u + w) = ‖u‖ ^ 2 - ‖w‖ ^ 2 := by
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm u w]
      ring
    rw [this, hnorm]
    simp
  refine ⟨fun ij => (y ij.1.1 * v ij.1.2 - v ij.1.1 * y ij.1.2) / s, ?_⟩
  have hM : skewMatrix (fun ij : SkewIdx d => (y ij.1.1 * v ij.1.2 - v ij.1.1 * y ij.1.2) / s) =
      fun i j => (y i * v j - v i * y j) / s := by
    ext i j
    simp only [skewMatrix]
    split_ifs with h1 h2
    · rfl
    · ring
    · have : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst this
      ring
  show (skewMatrix _).mulVec v = y
  rw [hM]
  ext i
  simp only [Matrix.mulVec, dotProduct]
  have : ∑ j, (y i * v j - v i * y j) / s * v j =
      (y i * s - v i * (∑ j, y j * v j)) / s := by
    simp only [s, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [this, hyv, mul_zero, sub_zero, mul_div_assoc, div_self hs, mul_one]
theorem isotropy_sum_eq (u w u' w' : RPoint d) :
    ∑ i, (cplx (u - w) i * cplx (u' + w') i + cplx (u' - w') i * cplx (u + w) i) =
      ((2 * (inner ℝ u u' - inner ℝ w w') : ℝ) : ℂ) := by
  rw [Finset.sum_add_distrib, sum_cplx_mul, sum_cplx_mul]
  push_cast
  have h1 : inner ℝ (u - w) (u' + w') = inner ℝ u u' + inner ℝ u w' - inner ℝ w u' -
      inner ℝ w w' := by
    rw [inner_sub_left, inner_add_right, inner_add_right]; ring
  have h2 : inner ℝ (u' - w') (u + w) = inner ℝ u' u + inner ℝ u' w - inner ℝ w' u -
      inner ℝ w' w := by
    rw [inner_sub_left, inner_add_right, inner_add_right]; ring
  rw [h1, h2, real_inner_comm u' u, real_inner_comm u' w, real_inner_comm w' u,
    real_inner_comm w' w]
  push_cast
  ring
theorem skewMatrix_add {e : ℕ} (z z' : SkewIdx e → ℂ) :
    skewMatrix (z + z') = skewMatrix z + skewMatrix z' := by
  ext i j; simp only [skewMatrix, Pi.add_apply, Matrix.add_apply]; split_ifs <;> ring
theorem skewMatrix_smul {e : ℕ} (c : ℂ) (z : SkewIdx e → ℂ) :
    skewMatrix (c • z) = c • skewMatrix z := by
  ext i j; simp only [skewMatrix, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring
theorem skewMatrix_sub {e : ℕ} (z z' : SkewIdx e → ℂ) :
    skewMatrix (z - z') = skewMatrix z - skewMatrix z' := by
  ext i j; simp only [skewMatrix, Pi.sub_apply, Matrix.sub_apply]; split_ifs <;> ring
def skewAffine {e : ℕ} (v y : Fin e → ℂ) : AffineSubspace ℂ (Point (Fintype.card (SkewIdx e))) where
  carrier := {x | (skewMatrix (fun ij => x (Fintype.equivFin (SkewIdx e) ij))).mulVec v = y}
  smul_vsub_vadd_mem' := by
    intro c p1 p2 p3 h1 h2 h3
    simp only [Set.mem_setOf_eq] at h1 h2 h3 ⊢
    have : (fun ij => (c • (p1 -ᵥ p2) +ᵥ p3) (Fintype.equivFin (SkewIdx e) ij)) =
        c • ((fun ij => p1 (Fintype.equivFin (SkewIdx e) ij)) -
          (fun ij => p2 (Fintype.equivFin (SkewIdx e) ij))) +
          (fun ij => p3 (Fintype.equivFin (SkewIdx e) ij)) := by
      ext ij; simp [vsub_eq_sub, vadd_eq_add]
    rw [this, skewMatrix_add, skewMatrix_smul, skewMatrix_sub, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.sub_mulVec, h1, h2, h3]
    simp
theorem coe_skewAffine {e : ℕ} (v y : Fin e → ℂ) :
    (skewAffine v y : Set (Point (Fintype.card (SkewIdx e)))) = skewToPoint '' evalFlat v y := by
  ext x
  constructor
  · intro hx
    refine ⟨fun ij => x (Fintype.equivFin (SkewIdx e) ij), hx, ?_⟩
    ext i; simp [skewToPoint]
  · rintro ⟨z, hz, rfl⟩
    show (skewMatrix _).mulVec v = y
    have hz' : (fun ij => skewToPoint z (Fintype.equivFin (SkewIdx e) ij)) = z := by
      funext ij; simp [skewToPoint]
    rw [hz']
    exact hz
theorem eval_rename_skewToPoint {e : ℕ} (g : MvPolynomial (SkewIdx e) ℂ) (z : SkewIdx e → ℂ) :
    MvPolynomial.eval (skewToPoint z) (MvPolynomial.rename (Fintype.equivFin (SkewIdx e)) g) =
      MvPolynomial.eval z g := by
  have hz : skewToPoint z ∘ (Fintype.equivFin (SkewIdx e)) = z := by
    funext ij; simp [skewToPoint]
  rw [MvPolynomial.eval_rename, hz]
theorem card_skewIdx (e : ℕ) : Fintype.card (SkewIdx e) = e.choose 2 := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : Fin e, (∑ a : Fin e, if a < b then 1 else 0) = (b : ℕ) := by
    intro b
    rw [← Finset.card_filter]
    rw [show (Finset.univ.filter fun a : Fin e => a < b) = Finset.Iio b by ext; simp]
    simp
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) e, Finset.sum_range_id, Nat.choose_two_right]
end
end DistinctDistances
end
