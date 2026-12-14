import Mathlib
import Conjectures.Erdos.P1083.Part081
import Conjectures.Erdos.P1083.Part099

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.SelectionSequence
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def SparseConeConclusion (d : ℕ) : Prop :=
  ∃ η δ₀ ε₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ 0 < ε₀ ∧ ∃ N₀ : ℕ,
    ∀ P : Finset (RPoint d), N₀ ≤ P.card → Mcount P ≤ ε₀ * Ascale d P.card →
    ∀ C : RPoint d → ProjectiveFamily.Family d,
      (∀ p ∈ P, IsDirectionalFamily (C p)) →
      (∀ p ∈ P, (ProjectiveFamily.degree (C p) : ℝ) ≤ δ₀ * P.card / Ascale d P.card) →
      η * (P.card : ℝ) ^ 2 ≤ (uncoveredPairs P C).card
structure ConeCoverageSequence (regime : Regime d) where
  family : ℕ → RPoint d → ProjectiveFamily.Family d
  delta : ℕ → ℝ
  delta_pos : ∀ i, 0 < delta i
  delta_tendsto : Tendsto delta atTop (𝓝 0)
  directional : ∀ i p, p ∈ regime.P i → TrackD.IsDirectionalFamily (family i p)
  degree : ∀ i p, p ∈ regime.P i →
    (ProjectiveFamily.degree (family i p) : ℝ) ≤ delta i * regime.N i / regime.A i
  coverage : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    (1 - ε) * regime.N i * (regime.N i - 1) ≤
      ((TrackD.coveredPairs (regime.P i) (family i)).card : ℝ)
namespace ConeCoverageSequence
def comp (F : ConeCoverageSequence regime) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ConeCoverageSequence (regime.comp φ hφ) := {
  family := fun i => F.family (φ i)
  delta := fun i => F.delta (φ i)
  delta_pos := fun i => F.delta_pos (φ i)
  delta_tendsto := F.delta_tendsto.comp hφ.tendsto_atTop
  directional := fun i => F.directional (φ i)
  degree := fun i => F.degree (φ i)
  coverage := fun ε hε => hφ.tendsto_atTop.eventually (F.coverage ε hε) }
end ConeCoverageSequence
theorem covered_uncovered_card (P : Finset (RPoint d))
    (C : RPoint d → ProjectiveFamily.Family d) :
    (TrackD.coveredPairs P C).card + (uncoveredPairs P C).card = P.card * (P.card - 1) := by
  classical
  have htoC (x : RPoint d) : TrackD.toC x = cplx x := rfl
  have hdir (p q : RPoint d) : TrackD.DirIn (C p) p q ↔ DirCovered C p q := by
    simp only [TrackD.DirIn, TrackD.familyPoints, DirCovered, DirMem, htoC,
      Set.mem_iUnion]
    constructor
    · rintro ⟨h, γ, hγ, hproj⟩
      exact ⟨γ, hγ, h, hproj⟩
    · rintro ⟨γ, hγ, h, hproj⟩
      exact ⟨h, γ, hγ, hproj⟩
  have hcovered : TrackD.coveredPairs P C = P.offDiag.filter (fun e =>
      DirCovered C e.1 e.2 ∨ DirCovered C e.2 e.1) := by
    ext e
    simp [TrackD.coveredPairs, Finset.mem_offDiag, hdir, and_assoc]
  have huncovered : uncoveredPairs P C = P.offDiag.filter (fun e =>
      ¬ (DirCovered C e.1 e.2 ∨ DirCovered C e.2 e.1)) := by
    ext e
    simp [uncoveredPairs, not_or]
  rw [hcovered, huncovered, Finset.card_filter_add_card_filter_not]
  rw [Finset.offDiag_card, Nat.mul_sub_left_distrib]
  simp
theorem cone_sequence_of_failure (hd : 3 ≤ d) (hIH : IH d)
    (hfail : ¬ SparseConeConclusion d) :
    ∃ (regime : Regime d), Nonempty (ConeCoverageSequence regime) := by
  classical
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hδpos (n : ℕ) : 0 < δ n := by
    dsimp [δ]
    positivity
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using hden.const_div_atTop (1 : ℝ)
  have hbad (n : ℕ) :
      ∃ P : Finset (RPoint d), n + 2 ≤ P.card ∧
        Mcount P ≤ δ n * Ascale d P.card ∧
        ∃ C : RPoint d → ProjectiveFamily.Family d,
          (∀ p ∈ P, IsDirectionalFamily (C p)) ∧
          (∀ p ∈ P, (ProjectiveFamily.degree (C p) : ℝ) ≤ δ n * P.card / Ascale d P.card) ∧
          ¬ δ n * (P.card : ℝ) ^ 2 ≤ ((uncoveredPairs P C).card : ℝ) := by
    have hnot : ¬ ∀ P : Finset (RPoint d), n + 2 ≤ P.card →
        Mcount P ≤ δ n * Ascale d P.card →
        ∀ C : RPoint d → ProjectiveFamily.Family d,
          (∀ p ∈ P, IsDirectionalFamily (C p)) →
          (∀ p ∈ P, (ProjectiveFamily.degree (C p) : ℝ) ≤ δ n * P.card / Ascale d P.card) →
          δ n * (P.card : ℝ) ^ 2 ≤ ((uncoveredPairs P C).card : ℝ) := by
      intro hgood
      exact hfail ⟨δ n, δ n, δ n, hδpos n, hδpos n, hδpos n, n + 2, hgood⟩
    by_contra hnone
    apply hnot
    intro P hcard hmass C hdir hdegree
    by_contra hcoverage
    exact hnone ⟨P, hcard, hmass, C, hdir, hdegree, hcoverage⟩
  choose P hP using hbad
  have hCexists (i : ℕ) : ∃ C : RPoint d → ProjectiveFamily.Family d,
      (∀ p ∈ P i, IsDirectionalFamily (C p)) ∧
      (∀ p ∈ P i, (ProjectiveFamily.degree (C p) : ℝ) ≤
        δ i * (P i).card / Ascale d (P i).card) ∧
      ¬ δ i * ((P i).card : ℝ) ^ 2 ≤ ((uncoveredPairs (P i) C).card : ℝ) := by
    rcases hP i with ⟨_, _, hC⟩
    exact hC
  choose C hC using hCexists
  have hcardTwo (i : ℕ) : 2 ≤ (P i).card := by
    have := (hP i).1
    omega
  have hApos (i : ℕ) : 0 < Ascale d (P i).card := by
    unfold Ascale
    have hpos : 0 < (P i).card := by have hi := hcardTwo i; omega
    exact Real.rpow_pos_of_pos (by exact_mod_cast hpos) _
  have hratioBound (i : ℕ) :
      (1 + (distinctDistances (P i) : ℝ)) /
        ((P i).card : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ δ i := by
    apply (div_le_iff₀ (hApos i)).2
    have hmass := (hP i).2.1
    simpa [Mcount, Ascale, add_comm] using hmass
  have hratioNonneg (i : ℕ) :
      0 ≤ (1 + (distinctDistances (P i) : ℝ)) /
        ((P i).card : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    apply div_nonneg
    · positivity
    · exact (hApos i).le
  have hratio : Tendsto (fun i =>
      (1 + (distinctDistances (P i) : ℝ)) /
        ((P i).card : ℝ) ^ ((2 : ℝ) / (d : ℝ))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδlim
    · filter_upwards with i
      exact hratioNonneg i
    · filter_upwards with i
      exact hratioBound i
  have hcoverage (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop,
      (1 - ε) * (P i).card * ((P i).card - 1 : ℝ) ≤
        ((TrackD.coveredPairs (P i) (C i)).card : ℝ) := by
    have hδsmall : ∀ᶠ i in atTop, δ i < ε / 2 :=
      hδlim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hδsmall] with i hδi
    let N : ℝ := (P i).card
    let T : ℝ := N * (N - 1)
    have hcardOne : 1 ≤ (P i).card := by have hi := hcardTwo i; omega
    have hN : 2 ≤ N := by
      dsimp [N]
      exact_mod_cast hcardTwo i
    have hTnonneg : 0 ≤ T := mul_nonneg (by linarith) (by linarith)
    have hNfactor : N ≤ 2 * (N - 1) := by nlinarith
    have hNsquare : N ^ 2 ≤ 2 * T := by
      dsimp [T]
      nlinarith
    have hUstrict : ((uncoveredPairs (P i) (C i)).card : ℝ) < δ i * N ^ 2 := by
      have hnot := hC i |>.2.2
      exact lt_of_not_ge (by simpa [N] using hnot)
    have hδT : δ i * N ^ 2 ≤ ε * T := by
      calc
        δ i * N ^ 2 ≤ (ε / 2) * N ^ 2 :=
          mul_le_mul_of_nonneg_right hδi.le (sq_nonneg N)
        _ ≤ (ε / 2) * (2 * T) := mul_le_mul_of_nonneg_left hNsquare (by positivity)
        _ = ε * T := by ring
    have hpartition :
        ((TrackD.coveredPairs (P i) (C i)).card : ℝ) +
          ((uncoveredPairs (P i) (C i)).card : ℝ) = T := by
      have hnat := covered_uncovered_card (P i) (C i)
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
      simpa [N, T, Nat.cast_mul, Nat.cast_sub hcardOne] using hcast
    have hcoveredLower :
        (1 - ε) * T ≤ ((TrackD.coveredPairs (P i) (C i)).card : ℝ) := by
      nlinarith [hpartition, hUstrict.le.trans hδT]
    simpa [N, T, mul_assoc] using hcoveredLower
  let regime : Regime d := {
    dimension_ge_three := hd
    P := P
    card_ge_two := hcardTwo
    ratio_tendsto := by simpa [Ascale] using hratio
    inductionHypothesis := hIH }
  let F : ConeCoverageSequence regime := {
    family := C
    delta := δ
    delta_pos := hδpos
    delta_tendsto := hδlim
    directional := by
      intro i p hp
      simpa [TrackD.IsDirectionalFamily, TrackD.SpansAtMostPlane,
        IsDirectionalFamily, SpansAtMostPlane] using (hC i).1 p hp
    degree := by
      intro i p hp
      simpa [regime, Regime.N, Regime.A, Ascale] using (hC i).2.1 p hp
    coverage := by
      intro ε hε
      filter_upwards [hcoverage ε hε] with i hi
      simpa [regime, Regime.N] using hi }
  exact ⟨regime, ⟨F⟩⟩
def selectionTolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
def selectionScale (n : ℕ) : ℝ := (n : ℝ) + 2
structure ProfileSelectionCertificate (F : ConeCoverageSequence regime)
    (n i : ℕ) (Q : TrackD.Partition d)
    (τ : RPoint d → Option (AffineVariety d))
    (plx ply : Finset (TrackD.Piece d)) (t : Fin d → ℝ) : Prop where
  good : Q.Good (regime.P i) (F.delta i) (selectionTolerance n)
    (selectionTolerance n) (selectionScale n) (selectionScale n)
  terminal : TrackD.TerminalAssignment Q (selectionTolerance n) τ
  sources_subset : plx ⊆ Q.pieces
  targets_subset : ply ⊆ Q.pieces
  sources_nonempty : plx.Nonempty
  targets_nonempty : ply.Nonempty
  close : ∀ X ∈ plx ∪ ply, ∀ a, |X.path.time a - t a| ≤ selectionTolerance n
  window : TrackD.WindowVariant (regime.P i) (F.delta i) (selectionTolerance n) plx ply
  selected : (1 / 2 - selectionTolerance n) * (TrackD.poolPts plx).card *
    (TrackD.poolPts ply).card ≤
      (((TrackD.poolPts plx ×ˢ TrackD.poolPts ply).filter (fun pq =>
        TrackD.SelectedIncidence (regime.P i) (F.family i) τ
          (selectionTolerance n) pq.1 pq.2)).card : ℝ)
namespace ProfileSelectionCertificate
def comp {F : ConeCoverageSequence regime} {n : ℕ} (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (i : ℕ) {Q : TrackD.Partition d}
    {τ : RPoint d → Option (AffineVariety d)} {plx ply : Finset (TrackD.Piece d)}
    {t : Fin d → ℝ} (C : ProfileSelectionCertificate F n (φ i) Q τ plx ply t) :
    ProfileSelectionCertificate (F.comp φ hφ) n i Q τ plx ply t := {
  good := C.good
  terminal := C.terminal
  sources_subset := C.sources_subset
  targets_subset := C.targets_subset
  sources_nonempty := C.sources_nonempty
  targets_nonempty := C.targets_nonempty
  close := C.close
  window := C.window
  selected := C.selected }
end ProfileSelectionCertificate
theorem profile_selection_fixed (F : ConeCoverageSequence regime) (n : ℕ) :
    ∀ᶠ i in atTop, ∃ (Q : TrackD.Partition d)
      (τ : RPoint d → Option (AffineVariety d)) (plx ply : Finset (TrackD.Piece d))
      (t : Fin d → ℝ), ProfileSelectionCertificate F n i Q τ plx ply t := by
  have hρ : 0 < selectionTolerance n := by
    unfold selectionTolerance
    positivity
  have hK : 1 ≤ selectionScale n := by
    unfold selectionScale
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  obtain ⟨η, hη, N₀, hselect⟩ := TrackD.prof_pair_selection d
    (by exact regime.dimension_ge_three) (1 / 3 : ℝ) (by norm_num)
    (selectionTolerance n) hρ (selectionTolerance n) hρ (selectionTolerance n) hρ
    (selectionScale n) hK (selectionScale n)
  have hcard : ∀ᶠ i in atTop, N₀ ≤ (regime.P i).card :=
    regime.card_tendsto.eventually (eventually_ge_atTop N₀)
  have hmass : ∀ᶠ i in atTop,
      TrackD.cfgM (regime.P i) ≤ η * TrackD.cfgA (regime.P i) := by
    have hsmall := regime.M_div_A_tendsto.eventually (Iio_mem_nhds hη)
    filter_upwards [hsmall] with i hi
    have hmul := (div_lt_iff₀ (regime.A_pos i)).mp hi
    have hMeq : Mcount (regime.P i) = regime.M i := by
      simp [Mcount, Regime.M, add_comm]
    have hAeq : Ascale d (regime.P i).card = regime.A i := rfl
    have hM := hmul
    rw [← hMeq, ← hAeq] at hM
    simpa [TrackD.cfgM, TrackD.cfgA, Mcount, Ascale] using hM.le
  have hflat : ∀ᶠ i in atTop,
      TrackD.RealFlatCap (regime.P i) (1 / 3 : ℝ) := wide_regime_flat_cap regime
  have hδ : ∀ᶠ i in atTop, F.delta i ≤ η :=
    F.delta_tendsto.eventually (Iio_mem_nhds hη) |>.mono fun _ hi => hi.le
  have hcoverage : ∀ᶠ i in atTop,
      (1 - η) * TrackD.cfgN (regime.P i) * (TrackD.cfgN (regime.P i) - 1) ≤
        ((TrackD.coveredPairs (regime.P i) (F.family i)).card : ℝ) := by
    filter_upwards [F.coverage η hη] with i hi
    simpa [TrackD.cfgN, Regime.N] using hi
  filter_upwards [hcard, hmass, hflat, hδ, hcoverage]
    with i hcardi hmass_i hflati hδi hcoverage_i
  have hfamily : ∀ p ∈ regime.P i,
      TrackD.IsDirectionalFamily (F.family i p) ∧
        (ProjectiveFamily.degree (F.family i p) : ℝ) ≤
          F.delta i * TrackD.cfgN (regime.P i) / TrackD.cfgA (regime.P i) := by
    intro p hp
    refine ⟨F.directional i p hp, ?_⟩
    simpa [Regime.N, Regime.A, TrackD.cfgN, TrackD.cfgA] using F.degree i p hp
  obtain ⟨Q, τ, plx, ply, t, hgood, hterminal, hsrcsub, htgtSub, hsrcne, htgtne,
      hclose, hwindow, hselected⟩ :=
    hselect (regime.P i) hcardi hmass_i hflati (F.delta i) (F.delta_pos i) hδi
      (F.family i) hfamily hcoverage_i
  exact ⟨Q, τ, plx, ply, t,
    ⟨hgood, hterminal, hsrcsub, htgtSub, hsrcne, htgtne, hclose, hwindow, hselected⟩⟩
structure SelectedProfileSequence (F : ConeCoverageSequence regime) where
  precision : ℕ → ℕ
  precision_grows : Tendsto precision atTop atTop
  partition : ℕ → TrackD.Partition d
  terminal : ℕ → RPoint d → Option (AffineVariety d)
  sources : ℕ → Finset (TrackD.Piece d)
  targets : ℕ → Finset (TrackD.Piece d)
  reference : ℕ → Fin d → ℝ
  certificate : ∀ i, ProfileSelectionCertificate F (precision i) i
    (partition i) (terminal i) (sources i) (targets i) (reference i)
namespace SelectedProfileSequence
def comp {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) : SelectedProfileSequence (F.comp φ hφ) := {
  precision := fun i => T.precision (φ i)
  precision_grows := T.precision_grows.comp hφ.tendsto_atTop
  partition := fun i => T.partition (φ i)
  terminal := fun i => T.terminal (φ i)
  sources := fun i => T.sources (φ i)
  targets := fun i => T.targets (φ i)
  reference := fun i => T.reference (φ i)
  certificate := fun i => ProfileSelectionCertificate.comp φ hφ i (T.certificate (φ i)) }
def IsSeparated {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (i : ℕ) : Prop :=
  ∃ X Y : TrackD.Piece d, T.sources i = {X} ∧ T.targets i = {Y} ∧
    (X.width ≤ selectionTolerance (T.precision i) * Y.width ∨
      Y.width ≤ selectionTolerance (T.precision i) * X.width) ∧
    X.width ≤ selectionTolerance (T.precision i) * Real.log (regime.B i) ∧
    Y.width ≤ selectionTolerance (T.precision i) * Real.log (regime.B i)
end SelectedProfileSequence
theorem select_profile_sequence (F : ConeCoverageSequence regime) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (SelectedProfileSequence (F.comp φ hφ)) := by
  let R : ℕ → ℕ → Prop := fun n i =>
    ∃ (Q : TrackD.Partition d) (τ : RPoint d → Option (AffineVariety d))
      (plx ply : Finset (TrackD.Piece d)) (t : Fin d → ℝ),
      ProfileSelectionCertificate F n i Q τ plx ply t
  have hR (n : ℕ) : ∀ᶠ i in atTop, R n i := profile_selection_fixed F n
  obtain ⟨a, _, hagrows, hdiag⟩ := Framework.exists_slow_diagonal R hR
  obtain ⟨φ, hφ, hgood⟩ := Filter.extraction_of_eventually_atTop hdiag
  choose Q τ plx ply t hcertificate using fun i => hgood i (a (φ i)) le_rfl
  refine ⟨φ, hφ, ⟨{
    precision := fun i => a (φ i)
    precision_grows := hagrows.comp hφ.tendsto_atTop
    partition := Q
    terminal := τ
    sources := plx
    targets := ply
    reference := t
    certificate := fun i => ProfileSelectionCertificate.comp φ hφ i (hcertificate i) }⟩⟩
theorem selection_piece_good_weaken (P : Finset (RPoint d)) (X : TrackD.Piece d)
    {θ₀ θ ξ₀ ξ K₀ K : ℝ} (hwidth : 0 ≤ X.width)
    (hθ : θ₀ ≤ θ) (hξ : ξ₀ ≤ ξ) (hK : K ≤ K₀)
    (hX : TrackD.PieceGood P θ₀ ξ₀ K₀ X) : TrackD.PieceGood P θ ξ K X := by
  have hXθ : TrackD.PieceGood P θ ξ₀ K₀ X :=
    TrackD.dprofiles2_pieceGood_mono P X hθ hwidth hX
  refine ⟨hXθ.subset, hXθ.width_dyadic, hXθ.size, hXθ.mono, hXθ.time_range,
    hXθ.imbalance, hXθ.vanish, hXθ.proper, hXθ.degree, ?_⟩
  intro j hj b hb htest g hg
  have hb₀ : TrackD.OnPlateau X.path.time j ξ₀ b := by
    intro i
    constructor
    · intro hi
      have h := (hb i).1 hi
      linarith
    · intro hi
      have h := (hb i).2 hi
      linarith
  have hdeg : (g.totalDegree : ℝ) ≤ K₀ * TrackD.testDeg (TrackD.cfgB P) X.width b :=
    hg.trans (mul_le_mul_of_nonneg_right hK (by linarith))
  exact hXθ.noCapture j hj b hb₀ htest g hdeg
theorem selected_piece_good_eventually {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) :
    ∀ θ : ℝ, 0 < θ → ∀ ξ : ℝ, 0 < ξ → ∀ K : ℝ, 1 ≤ K →
    ∀ᶠ i in atTop, ∀ X ∈ T.sources i ∪ T.targets i,
      TrackD.PieceGood (regime.P i) θ ξ K X := by
  intro θ hθ ξ hξ K hK
  have hcast : Tendsto (fun i => (T.precision i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp T.precision_grows
  have hden : Tendsto (fun i => (T.precision i : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hcast
  have htol : Tendsto (fun i => selectionTolerance (T.precision i)) atTop (𝓝 0) := by
    simpa [selectionTolerance] using hden.const_div_atTop (1 : ℝ)
  have htolθ : ∀ᶠ i in atTop, selectionTolerance (T.precision i) ≤ θ :=
    (htol.eventually (Iio_mem_nhds hθ)).mono fun _ hi => hi.le
  have htolξ : ∀ᶠ i in atTop, selectionTolerance (T.precision i) ≤ ξ :=
    (htol.eventually (Iio_mem_nhds hξ)).mono fun _ hi => hi.le
  have hscale : Tendsto (fun i => selectionScale (T.precision i)) atTop atTop := by
    simpa [selectionScale] using tendsto_atTop_add_const_right atTop 2 hcast
  have hscaleK : ∀ᶠ i in atTop, K ≤ selectionScale (T.precision i) :=
    hscale.eventually (eventually_ge_atTop K)
  filter_upwards [htolθ, htolξ, hscaleK] with i hθi hξi hKi
  intro X hX
  have hmem : X ∈ (T.partition i).pieces := by
    rcases Finset.mem_union.mp hX with hsrc | htgt
    · exact (T.certificate i).sources_subset hsrc
    · exact (T.certificate i).targets_subset htgt
  have hgood := (T.certificate i).good.pieces_good X hmem
  have hwidth : 0 ≤ X.width := by
    have hscale_nonneg : 0 ≤ selectionScale (T.precision i) := by
      unfold selectionScale
      positivity
    exact le_trans hscale_nonneg hgood.2
  exact selection_piece_good_weaken (regime.P i) X hwidth hθi hξi hKi hgood.1
theorem selection_tolerance_tendsto_zero (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => selectionTolerance (n i)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hden : Tendsto (fun i => (n i : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 hcast
  simpa [selectionTolerance] using hden.const_div_atTop (1 : ℝ)
theorem selection_widths_littleO (u v w ρ : ℕ → ℝ)
    (huv : ∀ i, 0 < u i ∧ 0 < v i) (hw : ∀ᶠ i in atTop, 0 ≤ w i)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hbound : ∀ i, u i ≤ ρ i * w i ∧ v i ≤ ρ i * w i) :
    Framework.LittleO u w ∧ Framework.LittleO v w := by
  have hρ_nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := by
    filter_upwards [hw] with i hwi
    by_contra hρi
    have hρi' : ρ i ≤ 0 := (lt_of_not_ge hρi).le
    have hprod : ρ i * w i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρi' hwi
    linarith [(hbound i).1, (huv i).1]
  have hρε (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, ρ i < ε :=
    hρ.eventually (Iio_mem_nhds hε)
  constructor
  · refine Asymptotics.IsLittleO.of_bound ?_
    intro ε hε
    filter_upwards [hw, hρ_nonneg, hρε ε hε] with i hwi hρi hρiε
    have hmul : ρ i * w i ≤ ε * w i :=
      mul_le_mul_of_nonneg_right hρiε.le hwi
    simpa [Real.norm_eq_abs, abs_of_pos (huv i).1, abs_of_nonneg hwi] using
      (hbound i).1.trans hmul
  · refine Asymptotics.IsLittleO.of_bound ?_
    intro ε hε
    filter_upwards [hw, hρ_nonneg, hρε ε hε] with i hwi hρi hρiε
    have hmul : ρ i * w i ≤ ε * w i :=
      mul_le_mul_of_nonneg_right hρiε.le hwi
    simpa [Real.norm_eq_abs, abs_of_pos (huv i).2, abs_of_nonneg hwi] using
      (hbound i).2.trans hmul
theorem selection_ratio_tendsto_zero (u v ρ : ℕ → ℝ)
    (huv : ∀ i, 0 < u i ∧ 0 < v i) (hρ : Tendsto ρ atTop (𝓝 0))
    (hbound : ∀ i, u i ≤ ρ i * v i) :
    Tendsto (fun i => u i / v i) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hρ
  · filter_upwards with i
    exact le_of_lt (div_pos (huv i).1 (huv i).2)
  · filter_upwards with i
    exact (div_le_iff₀ (huv i).2).2 (hbound i)
theorem selection_times_close (x y t : ℕ → Fin d → ℝ) (ρ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝 0))
    (hclose : ∀ i a, |x i a - t i a| ≤ ρ i ∧ |y i a - t i a| ≤ ρ i) :
    ∀ a, Tendsto (fun i => x i a - y i a) atTop (𝓝 0) := by
  intro a
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h2ρ : Tendsto (fun i => 2 * ρ i) atTop (𝓝 0) := by
    simpa using hρ.const_mul (2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h2ρ
  · filter_upwards with i
    exact abs_nonneg _
  · filter_upwards with i
    calc
      |x i a - y i a| ≤ |x i a - t i a| + |t i a - y i a| := abs_sub_le _ _ _
      _ ≤ ρ i + ρ i := add_le_add (hclose i a).1 (by simpa [abs_sub_comm] using (hclose i a).2)
      _ = 2 * ρ i := by ring
theorem selected_separated_sequence {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (hsep : ∃ᶠ i in atTop, T.IsSeparated i) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (S : SeparatedProfileSequence (regime.comp φ hφ)),
      ∀ i, T.sources (φ i) = {S.source i} ∧ T.targets (φ i) = {S.target i} := by
  obtain ⟨φ₀, hφ₀, hseparated⟩ := Filter.extraction_of_frequently_atTop hsep
  unfold SelectedProfileSequence.IsSeparated at hseparated
  choose X Y hXY using hseparated
  have horientation : ∃ᶠ i in atTop,
      (X i).width ≤ selectionTolerance (T.precision (φ₀ i)) * (Y i).width ∨
      (Y i).width ≤ selectionTolerance (T.precision (φ₀ i)) * (X i).width :=
    Filter.Frequently.of_forall fun i => (hXY i).2.2.1
  have hchoose : ∃ (φ₁ : ℕ → ℕ) (hφ₁ : StrictMono φ₁),
      (∀ i, (X (φ₁ i)).width ≤ selectionTolerance (T.precision (φ₀ (φ₁ i))) *
        (Y (φ₁ i)).width) ∨
      (∀ i, (Y (φ₁ i)).width ≤ selectionTolerance (T.precision (φ₀ (φ₁ i))) *
        (X (φ₁ i)).width) := by
    rcases Filter.frequently_or_distrib.mp horientation with hf | hb
    · obtain ⟨φ₁, hφ₁, hforall⟩ := Filter.extraction_of_frequently_atTop hf
      exact ⟨φ₁, hφ₁, Or.inl hforall⟩
    · obtain ⟨φ₁, hφ₁, hforall⟩ := Filter.extraction_of_frequently_atTop hb
      exact ⟨φ₁, hφ₁, Or.inr hforall⟩
  obtain ⟨φ₁, hφ₁, hside⟩ := hchoose
  let φ : ℕ → ℕ := φ₀ ∘ φ₁
  have hφ : StrictMono φ := hφ₀.comp hφ₁
  let source : ℕ → TrackD.Piece d := fun i => X (φ₁ i)
  let target : ℕ → TrackD.Piece d := fun i => Y (φ₁ i)
  have hxmem (i : ℕ) : source i ∈ T.sources (φ i) := by
    change X (φ₁ i) ∈ T.sources (φ₀ (φ₁ i))
    rw [(hXY (φ₁ i)).1]
    exact Finset.mem_singleton_self _
  have hymem (i : ℕ) : target i ∈ T.targets (φ i) := by
    change Y (φ₁ i) ∈ T.targets (φ₀ (φ₁ i))
    rw [(hXY (φ₁ i)).2.1]
    exact Finset.mem_singleton_self _
  have hxdata (i : ℕ) :
      TrackD.PieceGood (regime.P (φ i)) (selectionTolerance (T.precision (φ i)))
        (selectionTolerance (T.precision (φ i))) (selectionScale (T.precision (φ i)))
        (source i) ∧ selectionScale (T.precision (φ i)) ≤ (source i).width :=
    (T.certificate (φ i)).good.pieces_good (source i)
      ((T.certificate (φ i)).sources_subset (hxmem i))
  have hydata (i : ℕ) :
      TrackD.PieceGood (regime.P (φ i)) (selectionTolerance (T.precision (φ i)))
        (selectionTolerance (T.precision (φ i))) (selectionScale (T.precision (φ i)))
        (target i) ∧ selectionScale (T.precision (φ i)) ≤ (target i).width :=
    (T.certificate (φ i)).good.pieces_good (target i)
      ((T.certificate (φ i)).targets_subset (hymem i))
  have hpos (i : ℕ) : 0 < (source i).width ∧ 0 < (target i).width := by
    have hscale : 0 < selectionScale (T.precision (φ i)) := by
      dsimp [selectionScale]
      positivity
    exact ⟨hscale.trans_le (hxdata i).2, hscale.trans_le (hydata i).2⟩
  have hparameters (n : ℕ) : selectionTolerance n ≤ 1 ∧ 1 ≤ selectionScale n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    constructor
    · dsimp [selectionTolerance]
      apply (div_le_one₀ (by positivity)).mpr
      linarith
    · dsimp [selectionScale]
      linarith
  have hbase (i : ℕ) : TrackD.PieceGood (regime.P (φ i)) 1 1 1 (source i) ∧
      TrackD.PieceGood (regime.P (φ i)) 1 1 1 (target i) := by
    have hpar := hparameters (T.precision (φ i))
    exact ⟨selection_piece_good_weaken _ _ (hpos i).1.le hpar.1 hpar.1 hpar.2 (hxdata i).1,
      selection_piece_good_weaken _ _ (hpos i).2.le hpar.1 hpar.1 hpar.2 (hydata i).1⟩
  have hngrows : Tendsto (fun i => T.precision (φ i)) atTop atTop :=
    T.precision_grows.comp hφ.tendsto_atTop
  have hncast : Tendsto (fun i => (T.precision (φ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hngrows
  have hxgrows : Tendsto (fun i => (source i).width) atTop atTop := by
    apply Filter.tendsto_atTop_mono _ hncast
    intro i
    have h := (hxdata i).2
    dsimp [selectionScale] at h
    linarith
  have hygrows : Tendsto (fun i => (target i).width) atTop atTop := by
    apply Filter.tendsto_atTop_mono _ hncast
    intro i
    have h := (hydata i).2
    dsimp [selectionScale] at h
    linarith
  let ρ : ℕ → ℝ := fun i => selectionTolerance (T.precision (φ i))
  have hρ : Tendsto ρ atTop (𝓝 0) := selection_tolerance_tendsto_zero _ hngrows
  have hlog : ∀ᶠ i in atTop, 0 ≤ Real.log (regime.B (φ i)) := by
    filter_upwards [hφ.tendsto_atTop.eventually
      (regime.B_tendsto.eventually_ge_atTop 1)] with i hi
    exact Real.log_nonneg hi
  have hbounds (i : ℕ) : (source i).width ≤ ρ i * Real.log (regime.B (φ i)) ∧
      (target i).width ≤ ρ i * Real.log (regime.B (φ i)) :=
    ⟨(hXY (φ₁ i)).2.2.2.1, (hXY (φ₁ i)).2.2.2.2⟩
  obtain ⟨hxsmall, hysmall⟩ := selection_widths_littleO
    (fun i => (source i).width) (fun i => (target i).width)
    (fun i => Real.log (regime.B (φ i))) ρ hpos hlog hρ hbounds
  have hratio : Tendsto (fun i => (source i).width / (target i).width) atTop (𝓝 0) ∨
      Tendsto (fun i => (target i).width / (source i).width) atTop (𝓝 0) := by
    rcases hside with hf | hb
    · exact Or.inl (selection_ratio_tendsto_zero _ _ ρ hpos hρ hf)
    · exact Or.inr (selection_ratio_tendsto_zero _ _ ρ (fun i => (hpos i).symm) hρ hb)
  have hclose (i : ℕ) (a : Fin d) :
      |(source i).path.time a - T.reference (φ i) a| ≤ ρ i ∧
      |(target i).path.time a - T.reference (φ i) a| ≤ ρ i :=
    ⟨(T.certificate (φ i)).close _ (Finset.mem_union_left _ (hxmem i)) a,
      (T.certificate (φ i)).close _ (Finset.mem_union_right _ (hymem i)) a⟩
  have htimes := selection_times_close (fun i => (source i).path.time)
    (fun i => (target i).path.time) (fun i => T.reference (φ i)) ρ hρ hclose
  let S : SeparatedProfileSequence (regime.comp φ hφ) := {
    source := source
    target := target
    base_good := hbase
    good := by
      intro θ hθ ξ hξ K hK
      filter_upwards [hφ.tendsto_atTop.eventually
        (selected_piece_good_eventually T θ hθ ξ hξ K hK)] with i hi
      exact ⟨hi _ (Finset.mem_union_left _ (hxmem i)),
        hi _ (Finset.mem_union_right _ (hymem i))⟩
    width_pos := hpos
    source_grows := hxgrows
    target_grows := hygrows
    source_small := hxsmall
    target_small := hysmall
    separated := hratio
    times_close := htimes }
  exact ⟨φ, hφ, S, fun i => ⟨(hXY (φ₁ i)).1, (hXY (φ₁ i)).2.1⟩⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonProfileInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem pool_good_of_partition (P : Finset (RPoint d)) (Q : TrackD.Partition d)
    (δ θ ξ K s₀ ρ s : ℝ) (t : Fin d → ℝ)
    (hN : 0 < TrackD.cfgN P) (hQ : Q.Good P δ θ ξ K s₀)
    (pl : Finset (TrackD.Piece d)) (hsub : pl ⊆ Q.pieces)
    (hwidth : ∀ X ∈ pl, X.width = s)
    (hclose : ∀ X ∈ pl, ∀ a, |X.path.time a - t a| ≤ ρ) :
    TrackD.PoolGood P θ ξ K ρ pl s t := by
  refine ⟨?_, hwidth, hclose, ?_, ?_⟩
  · intro X hX
    exact (hQ.pieces_good X (hsub hX)).1
  · have hdisjoint : (pl : Set (TrackD.Piece d)).PairwiseDisjoint TrackD.Piece.pts :=
      hQ.pieces_disjoint.subset (Finset.coe_subset.mpr hsub)
    have hbiUnion : (pl.biUnion TrackD.Piece.pts).card = ∑ X ∈ pl, X.pts.card :=
      Finset.card_biUnion (fun X hX Y hY hne => hdisjoint (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) hne)
    have hsubP : pl.biUnion TrackD.Piece.pts ⊆ P := by
      intro x hx
      obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hx
      exact (hQ.pieces_good X (hsub hX)).1.subset hxX
    have hcardLe : ((pl.biUnion TrackD.Piece.pts).card : ℝ) ≤ TrackD.cfgN P := by
      have := Finset.card_le_card hsubP
      dsimp [TrackD.cfgN]
      exact_mod_cast this
    have hsumLe : (pl.card : ℝ) * (TrackD.cfgN P * Real.exp (-θ * s)) ≤ ∑ X ∈ pl, (X.pts.card : ℝ) := by
      calc
        (pl.card : ℝ) * (TrackD.cfgN P * Real.exp (-θ * s)) = ∑ X ∈ pl, (TrackD.cfgN P * Real.exp (-θ * s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ X ∈ pl, (X.pts.card : ℝ) := by
          apply Finset.sum_le_sum
          intro X hX
          have hpg := (hQ.pieces_good X (hsub hX)).1
          have hw := hwidth X hX
          have hsize := hpg.size
          rw [hw] at hsize
          exact hsize
    rw [← Nat.cast_sum, ← hbiUnion] at hsumLe
    have hcomb : (pl.card : ℝ) * Real.exp (-θ * s) * TrackD.cfgN P ≤ 1 * TrackD.cfgN P := by
      calc
        (pl.card : ℝ) * Real.exp (-θ * s) * TrackD.cfgN P = (pl.card : ℝ) * (TrackD.cfgN P * Real.exp (-θ * s)) := by ring
        _ ≤ ((pl.biUnion TrackD.Piece.pts).card : ℝ) := hsumLe
        _ ≤ TrackD.cfgN P := hcardLe
        _ = 1 * TrackD.cfgN P := by ring
    have hle1 : (pl.card : ℝ) * Real.exp (-θ * s) ≤ 1 := by
      nlinarith [hcomb, hN]
    have hexppos : 0 < Real.exp (θ * s) := Real.exp_pos _
    calc
      (pl.card : ℝ) = (pl.card : ℝ) * (Real.exp (-θ * s) * Real.exp (θ * s)) := by
        rw [← Real.exp_add]
        have : -θ * s + θ * s = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      _ = ((pl.card : ℝ) * Real.exp (-θ * s)) * Real.exp (θ * s) := by ring
      _ ≤ 1 * Real.exp (θ * s) := mul_le_mul_of_nonneg_right hle1 hexppos.le
      _ = Real.exp (θ * s) := one_mul _
  · exact hQ.pieces_disjoint.subset (Finset.coe_subset.mpr hsub)
theorem selected_piece_budget_limits {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (X : ℕ → TrackD.Piece d)
    (hX : ∀ i, X i ∈ T.sources i ∪ T.targets i) (b : Fin d → ℝ)
    (hlim : Framework.ProfileConverges (fun i => (X i).path.time) b) :
    Monotone b ∧ (∑ a, b a) = 0 ∧
      ∃ c : ℝ, 0 < c ∧
        b ⟨0, by have := regime.dimension_ge_three; omega⟩ ≤ -c ∧
        c ≤ b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩ ∧
        b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
          b ⟨1, by have := regime.dimension_ge_three; omega⟩ ≤ -c := by
  have hd := regime.dimension_ge_three
  have hmono : Monotone b := by
    intro t u htu
    apply le_of_tendsto_of_tendsto (hlim t) (hlim u)
    filter_upwards [selected_piece_good_eventually T 1 zero_lt_one 1 zero_lt_one 1 le_rfl] with i hi
    exact (hi (X i) (hX i)).mono htu
  have hsum : Tendsto (fun i => ∑ t, (X i).path.time t) atTop (𝓝 (∑ t, b t)) :=
    tendsto_finsetSum Finset.univ (fun t _ => hlim t)
  have hsumBound : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, |∑ t, (X i).path.time t| ≤ ε := by
    intro ε hε
    obtain ⟨θ, hθ, ξ₀, hξ₀, s₀, hbudget⟩ := TrackD.prof_budget_sum d hd ε hε
    have hξ : 0 < ξ₀ / 2 := by positivity
    have hwidth_ge : ∀ᶠ i in atTop, s₀ ≤ (X i).width := by
      have hcast : Tendsto (fun i => (T.precision i : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp T.precision_grows
      have hscale : Tendsto (fun i => selectionScale (T.precision i)) atTop atTop := by
        simpa [selectionScale] using tendsto_atTop_add_const_right atTop 2 hcast
      filter_upwards [hscale.eventually (eventually_ge_atTop s₀)] with i hi
      have hq := (T.certificate i).good
      have hpiece_good : (X i) ∈ (T.partition i).pieces := by
        have hcases := Finset.mem_union.mp (hX i)
        rcases hcases with hx | hx
        · exact (T.certificate i).sources_subset hx
        · exact (T.certificate i).targets_subset hx
      exact hi.trans (hq.pieces_good (X i) hpiece_good).2
    filter_upwards [selected_piece_good_eventually T θ hθ (ξ₀ / 2) hξ 1 le_rfl, hwidth_ge] with i hi hwidth
    exact hbudget (regime.P i) (X i) (ξ₀ / 2) 1 hξ (by linarith) le_rfl (hi (X i) (hX i)) hwidth
  have hsumZero : ∑ t, b t = 0 := by
    by_contra hne
    have hpos : 0 < |∑ t, b t| := abs_pos.mpr hne
    have h := le_of_tendsto hsum.abs (hsumBound (|∑ t, b t| / 2) (by positivity))
    linarith
  obtain ⟨c, Cd, hc, hCd, hbudgets⟩ := TrackD.prof_budget d hd
  obtain ⟨θ, hθ, ξ₀, hξ₀, s₀, hbudget⟩ := hbudgets 1 (by norm_num) 1 (by norm_num)
  have hξ : 0 < ξ₀ / 2 := by positivity
  let t₀ : Fin d := ⟨0, by omega⟩
  let t₁ : Fin d := ⟨1, by omega⟩
  let tlast : Fin d := ⟨d - 1, by omega⟩
  have hwidth_ge : ∀ᶠ i in atTop, s₀ ≤ (X i).width := by
    have hcast : Tendsto (fun i => (T.precision i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp T.precision_grows
    have hscale : Tendsto (fun i => selectionScale (T.precision i)) atTop atTop := by
      simpa [selectionScale] using tendsto_atTop_add_const_right atTop 2 hcast
    filter_upwards [hscale.eventually (eventually_ge_atTop s₀)] with i hi
    have hq := (T.certificate i).good
    have hpiece_good : (X i) ∈ (T.partition i).pieces := by
      have hcases := Finset.mem_union.mp (hX i)
      rcases hcases with hx | hx
      · exact (T.certificate i).sources_subset hx
      · exact (T.certificate i).targets_subset hx
    exact hi.trans (hq.pieces_good (X i) hpiece_good).2
  have hmargins : ∀ᶠ i in atTop,
      (X i).path.time t₀ ≤ -c ∧ c ≤ (X i).path.time tlast ∧
        (X i).path.time t₀ + (X i).path.time t₁ ≤ -c := by
    filter_upwards [selected_piece_good_eventually T θ hθ (ξ₀ / 2) hξ 1 le_rfl, hwidth_ge] with i hi hwidth
    have h := hbudget (regime.P i) (X i) (ξ₀ / 2) 1 hξ (by linarith) le_rfl (hi (X i) (hX i)) hwidth
    exact ⟨h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩
  have hfirst : b t₀ ≤ -c :=
    le_of_tendsto (hlim t₀) (hmargins.mono fun i hi => hi.1)
  have hlast : c ≤ b tlast :=
    ge_of_tendsto (hlim tlast) (hmargins.mono fun i hi => hi.2.1)
  have hpair : b t₀ + b t₁ ≤ -c :=
    le_of_tendsto ((hlim t₀).add (hlim t₁)) (hmargins.mono fun i hi => hi.2.2)
  exact ⟨hmono, hsumZero, c, hc, hfirst, hlast, hpair⟩
theorem selected_uniform_profile_limit {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (X : ℕ → TrackD.Piece d)
    (hX : ∀ i, X i ∈ T.sources i ∪ T.targets i) (b : Fin d → ℝ)
    (hlim : Framework.ProfileConverges (fun i => (X i).path.time) b) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ Y ∈ T.sources i ∪ T.targets i, ∀ a, |Y.path.time a - b a| ≤ ρ := by
  intro ρ hρ
  have htol := selection_tolerance_tendsto_zero T.precision T.precision_grows
  have htol_small : ∀ᶠ i in atTop, 2 * selectionTolerance (T.precision i) ≤ ρ / 2 := by
    have hlim2 : Tendsto (fun i => 2 * selectionTolerance (T.precision i)) atTop (𝓝 (2 * 0)) :=
      htol.const_mul 2
    rw [mul_zero] at hlim2
    have hpos : 0 < ρ / 2 := by linarith
    exact (hlim2.eventually (Iio_mem_nhds hpos)).mono fun i hi => hi.le
  have hcoord : ∀ a : Fin d, ∀ᶠ i in atTop, |(X i).path.time a - b a| ≤ ρ / 2 := by
    intro a
    have ha := hlim a
    have hpos : 0 < ρ / 2 := by linarith
    exact (Metric.tendsto_nhds.mp ha (ρ / 2) hpos).mono fun i hi => by
      rw [Real.dist_eq] at hi
      exact hi.le
  have hcoords : ∀ᶠ i in atTop, ∀ a : Fin d, |(X i).path.time a - b a| ≤ ρ / 2 := by
    have hfin := (eventually_all_finset Finset.univ).mpr (fun a _ => hcoord a)
    exact hfin.mono fun i hi a => hi a (Finset.mem_univ a)
  filter_upwards [htol_small, hcoords] with i htol_i hcoords_i Y hY a
  have hYclose : |Y.path.time a - (T.reference i) a| ≤ selectionTolerance (T.precision i) :=
    (T.certificate i).close Y hY a
  have hXclose : |(X i).path.time a - (T.reference i) a| ≤ selectionTolerance (T.precision i) :=
    (T.certificate i).close (X i) (hX i) a
  have hYX : |Y.path.time a - (X i).path.time a| ≤ 2 * selectionTolerance (T.precision i) := by
    have htri : |Y.path.time a - (X i).path.time a| ≤
        |Y.path.time a - (T.reference i) a| + |(T.reference i) a - (X i).path.time a| :=
      abs_sub_le (Y.path.time a) (T.reference i a) ((X i).path.time a)
    have hrev : |(T.reference i) a - (X i).path.time a| = |(X i).path.time a - (T.reference i) a| :=
      abs_sub_comm _ _
    rw [hrev] at htri
    linarith [htri, hYclose, hXclose]
  have heq2 : Y.path.time a - b a = (Y.path.time a - (X i).path.time a) + ((X i).path.time a - b a) := by ring
  rw [heq2]
  have htri : |(Y.path.time a - (X i).path.time a) + ((X i).path.time a - b a)| ≤
      |Y.path.time a - (X i).path.time a| + |(X i).path.time a - b a| :=
    abs_add_le _ _
  linarith [hYX, hcoords_i a, htol_i]
theorem selected_pool_mass_equivalent {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (hwidth : ∀ i, ∀ X ∈ T.sources i ∪ T.targets i, X.width = s i) :
    Framework.ExpEquivalent (fun _ => Unit)
      (fun i _ => ((TrackD.poolPts (T.sources i)).card : ℝ))
      (fun i _ => regime.N i) s ∧
    Framework.ExpEquivalent (fun _ => Unit)
      (fun i _ => ((TrackD.poolPts (T.targets i)).card : ℝ))
      (fun i _ => regime.N i) s := by
  have hpool : ∀ (pools : ℕ → Finset (TrackD.Piece d))
      (hsub : ∀ i, pools i ⊆ (T.partition i).pieces)
      (hne : ∀ i, (pools i).Nonempty)
      (hunion : ∀ i, ∀ X ∈ pools i, X ∈ T.sources i ∪ T.targets i),
      Framework.ExpEquivalent (fun _ => Unit)
        (fun i _ => ((TrackD.poolPts (pools i)).card : ℝ))
        (fun i _ => regime.N i) s := by
    intro pools hsub hne hunion
    constructor
    ·
      intro ε hε
      filter_upwards [selected_piece_good_eventually T ε hε 1 zero_lt_one 1 le_rfl] with i hi _
      obtain ⟨X, hX⟩ := hne i
      have hXpts : X.pts ⊆ TrackD.poolPts (pools i) := Finset.subset_biUnion_of_mem _ hX
      have hXcard : (X.pts.card : ℝ) ≤ ((TrackD.poolPts (pools i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hXpts
      have hXgood := hi X (hunion i X hX)
      have hXsize := hXgood.size
      have hXw := hwidth i X (hunion i X hX)
      rw [hXw] at hXsize
      change regime.N i * Real.exp (-ε * s i) ≤ (X.pts.card : ℝ) at hXsize
      exact hXsize.trans hXcard
    ·
      intro ε hε
      filter_upwards [] with i _
      have hsubP : TrackD.poolPts (pools i) ⊆ regime.P i := by
        intro x hx
        obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hx
        have hXgood := (T.certificate i).good.pieces_good X (hsub i hX)
        exact hXgood.1.subset hxX
      have hcard : ((TrackD.poolPts (pools i)).card : ℝ) ≤ regime.N i := by
        have := Finset.card_le_card hsubP
        dsimp [Regime.N]
        exact_mod_cast this
      have h1le : 1 ≤ Real.exp (ε * s i) := by
        have : 0 ≤ ε * s i := mul_nonneg hε.le (hs i).le
        simpa using Real.exp_le_exp.mpr this
      have hNnonneg : 0 ≤ regime.N i := by
        change 0 ≤ ((regime.P i).card : ℝ)
        exact Nat.cast_nonneg _
      calc
        ((TrackD.poolPts (pools i)).card : ℝ) ≤ regime.N i := hcard
        _ = regime.N i * 1 := by ring
        _ ≤ regime.N i * Real.exp (ε * s i) := mul_le_mul_of_nonneg_left h1le hNnonneg
  refine ⟨hpool T.sources (fun i => (T.certificate i).sources_subset)
    (fun i => (T.certificate i).sources_nonempty) (fun i X hX => Finset.mem_union_left _ hX),
    hpool T.targets (fun i => (T.certificate i).targets_subset)
    (fun i => (T.certificate i).targets_nonempty) (fun i X hX => Finset.mem_union_right _ hX)⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.TerminalInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def terminalOwner (τ : RPoint d → Option (AffineVariety d))
    (fallback : RPoint d → AffineVariety d) (q : RPoint d) : AffineVariety d :=
  (τ q).getD (fallback q)
def terminalSelectedGraph {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (i : ℕ) : Finset (RPoint d × RPoint d) :=
  (TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i)).filter (fun pq =>
    TrackD.SelectedIncidence (regime.P i) (F.family i) (T.terminal i)
      (selectionTolerance (T.precision i)) pq.1 pq.2 ∧ T.terminal i pq.2 ≠ none)
theorem terminal_owner_assignment {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (fallback : ℕ → RPoint d → AffineVariety d)
    (hfb : ∀ i, TrackD.CarrierAssignment (T.targets i) (d - 1) (fallback i)) :
    ∀ i, TrackD.CarrierAssignment (T.targets i) (d - 1)
      (terminalOwner (T.terminal i) (fallback i)) := by
  intro i X hX q hq
  unfold terminalOwner
  rcases hτ : T.terminal i q with _ | Y
  · simp only [Option.getD_none]
    exact hfb i X hX q hq
  · simp only [Option.getD_some]
    have hpiece : X ∈ (T.partition i).pieces := (T.certificate i).targets_subset hX
    exact (T.certificate i).terminal.carrier X hpiece q hq Y hτ
theorem terminal_unassigned_pool_bound (Q : TrackD.Partition d) (θ : ℝ)
    (τ : RPoint d → Option (AffineVariety d))
    (hτ : TrackD.TerminalAssignment Q θ τ) (pl : Finset (TrackD.Piece d))
    (hsub : pl ⊆ Q.pieces) (hdisjoint : (pl : Set (TrackD.Piece d)).PairwiseDisjoint TrackD.Piece.pts) :
    (((TrackD.poolPts pl).filter (fun q => τ q = none)).card : ℝ) ≤
      θ * (TrackD.poolPts pl).card := by
  have hbiUnion : TrackD.poolPts pl = pl.biUnion TrackD.Piece.pts := rfl
  have hfilterEq : (TrackD.poolPts pl).filter (fun q => τ q = none) =
      pl.biUnion (fun X => X.pts.filter (fun q => τ q = none)) := by
    rw [hbiUnion, Finset.filter_biUnion]
  have hdisjoint' : (pl : Set (TrackD.Piece d)).PairwiseDisjoint (fun X => X.pts.filter (fun q => τ q = none)) := by
    intro X hX Y hY hne
    have hdis := hdisjoint hX hY hne
    exact hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcardFilter : ((TrackD.poolPts pl).filter (fun q => τ q = none)).card =
      ∑ X ∈ pl, (X.pts.filter (fun q => τ q = none)).card := by
    rw [hfilterEq]
    exact Finset.card_biUnion (fun X hX Y hY hne => hdisjoint' (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) hne)
  have hcardTotal : (TrackD.poolPts pl).card = ∑ X ∈ pl, X.pts.card := by
    rw [hbiUnion]
    exact Finset.card_biUnion (fun X hX Y hY hne => hdisjoint (Finset.mem_coe.mpr hX) (Finset.mem_coe.mpr hY) hne)
  rw [hcardFilter, hcardTotal, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro X hX
  exact hτ.unassigned X (hsub hX)
theorem selected_terminal_omissions_small {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) :
    Framework.LittleO
      (fun i => (((TrackD.poolPts (T.sources i)).filter
        (fun q => T.terminal i q = none)).card : ℝ))
      (fun i => ((TrackD.poolPts (T.sources i)).card : ℝ)) ∧
    Framework.LittleO
      (fun i => (((TrackD.poolPts (T.targets i)).filter
        (fun q => T.terminal i q = none)).card : ℝ))
      (fun i => ((TrackD.poolPts (T.targets i)).card : ℝ)) := by
  have htol := selection_tolerance_tendsto_zero T.precision T.precision_grows
  have hone : ∀ (pools : ℕ → Finset (TrackD.Piece d))
      (hsub : ∀ i, pools i ⊆ (T.partition i).pieces),
      Framework.LittleO
        (fun i => (((TrackD.poolPts (pools i)).filter
          (fun q => T.terminal i q = none)).card : ℝ))
        (fun i => ((TrackD.poolPts (pools i)).card : ℝ)) := by
    intro pools hsub
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    have htolc : ∀ᶠ i in atTop, selectionTolerance (T.precision i) ≤ c :=
      (htol.eventually (Iio_mem_nhds hc)).mono fun i hi => hi.le
    filter_upwards [htolc] with i hi
    have hdisjoint : (pools i : Set (TrackD.Piece d)).PairwiseDisjoint TrackD.Piece.pts :=
      (T.certificate i).good.pieces_disjoint.subset (Finset.coe_subset.mpr (hsub i))
    have hbound := terminal_unassigned_pool_bound (T.partition i)
      (selectionTolerance (T.precision i)) (T.terminal i)
      (T.certificate i).terminal (pools i) (hsub i) hdisjoint
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (((TrackD.poolPts (pools i)).filter (fun q => T.terminal i q = none)).card : ℝ) ≤
          selectionTolerance (T.precision i) * (TrackD.poolPts (pools i)).card := hbound
      _ ≤ c * (TrackD.poolPts (pools i)).card :=
        mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
  exact ⟨hone T.sources (fun i => (T.certificate i).sources_subset),
    hone T.targets (fun i => (T.certificate i).targets_subset)⟩
theorem selected_terminal_graph_dense {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) :
    ∀ᶠ i in atTop, (1 / 4 : ℝ) * (TrackD.poolPts (T.sources i)).card *
      (TrackD.poolPts (T.targets i)).card ≤ (terminalSelectedGraph T i).card := by
  have htol := selection_tolerance_tendsto_zero T.precision T.precision_grows
  have htol_small : ∀ᶠ i in atTop, 2 * selectionTolerance (T.precision i) ≤ 1 / 4 := by
    have hlim : Tendsto (fun i => 2 * selectionTolerance (T.precision i)) atTop (𝓝 (2 * 0)) :=
      htol.const_mul 2
    rw [mul_zero] at hlim
    have hpos : (0 : ℝ) < 1 / 4 := by norm_num
    exact (hlim.eventually (Iio_mem_nhds hpos)).mono fun i hi => hi.le
  filter_upwards [htol_small] with i hi
  let G_orig := (TrackD.poolPts (T.sources i) ×ˢ TrackD.poolPts (T.targets i)).filter (fun pq =>
    TrackD.SelectedIncidence (regime.P i) (F.family i) (T.terminal i)
      (selectionTolerance (T.precision i)) pq.1 pq.2)
  have hG_dense := (T.certificate i).selected
  have hbad_subset : G_orig \ (terminalSelectedGraph T i) ⊆
      TrackD.poolPts (T.sources i) ×ˢ
        ((TrackD.poolPts (T.targets i)).filter (fun q => T.terminal i q = none)) := by
    intro pq hpq
    rw [Finset.mem_sdiff] at hpq
    have hG := hpq.1
    have hnot := hpq.2
    simp only [G_orig, Finset.mem_filter, Finset.mem_product] at hG
    have hp_src : pq.1 ∈ TrackD.poolPts (T.sources i) := hG.1.1
    have hq_tgt : pq.2 ∈ TrackD.poolPts (T.targets i) := hG.1.2
    have hinc : TrackD.SelectedIncidence (regime.P i) (F.family i) (T.terminal i)
      (selectionTolerance (T.precision i)) pq.1 pq.2 := hG.2
    rw [Finset.mem_product, Finset.mem_filter]
    refine ⟨hp_src, hq_tgt, ?_⟩
    by_contra hterm_ne
    apply hnot
    simp only [terminalSelectedGraph, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hp_src, hq_tgt⟩, hinc, hterm_ne⟩
  have hbad_card : ((G_orig \ (terminalSelectedGraph T i)).card : ℝ) ≤
      (TrackD.poolPts (T.sources i)).card *
        (((TrackD.poolPts (T.targets i)).filter (fun q => T.terminal i q = none)).card : ℝ) := by
    have := Finset.card_le_card hbad_subset
    rw [Finset.card_product] at this
    exact_mod_cast this
  have hdisjoint : (T.targets i : Set (TrackD.Piece d)).PairwiseDisjoint TrackD.Piece.pts :=
    (T.certificate i).good.pieces_disjoint.subset (Finset.coe_subset.mpr (T.certificate i).targets_subset)
  have homit := terminal_unassigned_pool_bound (T.partition i)
    (selectionTolerance (T.precision i)) (T.terminal i)
    (T.certificate i).terminal (T.targets i) (T.certificate i).targets_subset hdisjoint
  have hbad_bound : ((G_orig \ (terminalSelectedGraph T i)).card : ℝ) ≤
      selectionTolerance (T.precision i) * (TrackD.poolPts (T.sources i)).card *
        (TrackD.poolPts (T.targets i)).card := by
    calc
      ((G_orig \ (terminalSelectedGraph T i)).card : ℝ) ≤
          (TrackD.poolPts (T.sources i)).card *
            (((TrackD.poolPts (T.targets i)).filter (fun q => T.terminal i q = none)).card : ℝ) := hbad_card
      _ ≤ (TrackD.poolPts (T.sources i)).card *
            (selectionTolerance (T.precision i) * (TrackD.poolPts (T.targets i)).card) :=
        mul_le_mul_of_nonneg_left homit (Nat.cast_nonneg _)
      _ = selectionTolerance (T.precision i) * (TrackD.poolPts (T.sources i)).card *
            (TrackD.poolPts (T.targets i)).card := by ring
  have hsub_G : (terminalSelectedGraph T i) ⊆ G_orig := by
    intro pq hpq
    simp only [terminalSelectedGraph, Finset.mem_filter] at hpq
    simp only [G_orig, Finset.mem_filter]
    exact ⟨hpq.1, hpq.2.1⟩
  have hlower : (terminalSelectedGraph T i).card ≥
      (G_orig.card : ℝ) - (G_orig \ (terminalSelectedGraph T i)).card := by
    have hsub : G_orig ⊆ terminalSelectedGraph T i ∪ (G_orig \ terminalSelectedGraph T i) := fun x hx => by
      by_cases h : x ∈ terminalSelectedGraph T i
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    have hle_card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle : (G_orig.card : ℝ) ≤ (terminalSelectedGraph T i).card + (G_orig \ (terminalSelectedGraph T i)).card := by
      exact_mod_cast hle_card
    linarith
  have htol_ge : (1 / 4 : ℝ) * (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card ≤
      (terminalSelectedGraph T i).card := by
    calc
      (1 / 4 : ℝ) * (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card ≤
          (1 / 2 - 2 * selectionTolerance (T.precision i)) *
            (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card := by
              have hfac : 1 / 4 ≤ 1 / 2 - 2 * selectionTolerance (T.precision i) := by linarith
              have hprod : (0 : ℝ) ≤ (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card := by positivity
              calc
                (1 / 4 : ℝ) * (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card =
                    (1 / 4 : ℝ) * ((TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card) := by ring
                _ ≤ (1 / 2 - 2 * selectionTolerance (T.precision i)) *
                      ((TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card) :=
                  mul_le_mul_of_nonneg_right hfac hprod
                _ = (1 / 2 - 2 * selectionTolerance (T.precision i)) *
                      (TrackD.poolPts (T.sources i)).card * (TrackD.poolPts (T.targets i)).card := by ring
      _ = (1 / 2 - selectionTolerance (T.precision i)) * (TrackD.poolPts (T.sources i)).card *
            (TrackD.poolPts (T.targets i)).card -
          selectionTolerance (T.precision i) * (TrackD.poolPts (T.sources i)).card *
            (TrackD.poolPts (T.targets i)).card := by ring
      _ ≤ (G_orig.card : ℝ) - ((G_orig \ (terminalSelectedGraph T i)).card : ℝ) := sub_le_sub hG_dense hbad_bound
      _ ≤ (terminalSelectedGraph T i).card := hlower
  exact htol_ge
theorem mem_terminalSelectedGraph {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (i : ℕ) (p q : RPoint d) :
    (p, q) ∈ terminalSelectedGraph T i ↔
      p ∈ TrackD.poolPts (T.sources i) ∧ q ∈ TrackD.poolPts (T.targets i) ∧
      TrackD.SelectedIncidence (regime.P i) (F.family i) (T.terminal i)
        (selectionTolerance (T.precision i)) p q ∧
      ∃ Y, T.terminal i q = some Y := by
  unfold terminalSelectedGraph
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hp, hq⟩, hinc, hnot⟩
    cases h : T.terminal i q with
    | none => contradiction
    | some Y => exact ⟨hp, hq, hinc, Y, rfl⟩
  · rintro ⟨hp, hq, hinc, Y, hY⟩
    refine ⟨⟨hp, hq⟩, hinc, ?_⟩
    rw [hY]
    intro h
    cases h
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.TerminalDepth
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
structure TerminalDepthData {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime) where
  data : TrackA.SeparatedDepthData regime (d - 1)
  from_profile : DepthFromProfile S data
  hypotheses : data.Hypotheses
  owner_agrees : ∀ i q, q ∈ (S.sequence.target i).pts → ∀ Y,
    T.terminal i q = some Y → data.owner i (TrackD.toC q) = Y
  unassigned_small : Framework.LittleO
    (fun i => (((S.sequence.target i).pts.filter
      (fun q => T.terminal i q = none)).card : ℝ))
    (fun i => ((data.targets i).card : ℝ))
  graph_dense : ∀ᶠ i in atTop, (1 / 4 : ℝ) * (data.centers i).card *
    (data.targets i).card ≤ (terminalSelectedGraph T i).card
  terminal_excluded : ∀ i p q, (p, q) ∈ terminalSelectedGraph T i →
    ¬ TrackD.ProjectsInto (F.family i p) p (data.owner i (TrackD.toC q))
  real_terminal_lines : ∀ i q, q ∈ (S.sequence.target i).pts →
    T.terminal i q ≠ none → TrackD.IsLine (data.owner i (TrackD.toC q)) →
      TrackD.IsRealFlat (data.owner i (TrackD.toC q))
theorem selected_terminal_depth {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i})
    (hplateau : S.b ⟨(d - 1) - 1, by have := regime.dimension_ge_three; omega⟩ <
      S.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩) :
    Nonempty (TerminalDepthData T S) := by
  have hd := regime.dimension_ge_three
  have hj₀ : 1 ≤ d - 1 := by omega
  have hjd : d - 1 < d := by omega
  obtain ⟨fallback, hfb⟩ := separated_profile_owners S (d - 1) hjd.le
  have hfbPool : ∀ i, TrackD.CarrierAssignment (T.targets i) (d - 1) (fallback i) := by
    intro i
    rw [htarget i]
    exact hfb i
  let own : ℕ → RPoint d → AffineVariety d :=
    fun i => terminalOwner (T.terminal i) (fallback i)
  have hownPool := terminal_owner_assignment T fallback hfbPool
  have hown : ∀ i, TrackD.CarrierAssignment {S.sequence.target i} (d - 1) (own i) := by
    intro i
    rw [← htarget i]
    exact hownPool i
  obtain ⟨D, hD, howner⟩ := separated_depth_data S (d - 1) hj₀ hjd own hown
  have hHyp : D.Hypotheses := profile_depth_hypotheses S D hD hplateau
  have hsourcePts (i : ℕ) : TrackD.poolPts (T.sources i) = (S.sequence.source i).pts := by
    rw [hsource i]
    simp [TrackD.poolPts]
  have htargetPts (i : ℕ) : TrackD.poolPts (T.targets i) = (S.sequence.target i).pts := by
    rw [htarget i]
    simp [TrackD.poolPts]
  have hsourceCard (i : ℕ) : (D.centers i).card = (TrackD.poolPts (T.sources i)).card := by
    rw [(hD.2.2.2 i).1, hsourcePts i]
    exact Finset.card_image_of_injective _ profile_toC_injective
  have htargetCard (i : ℕ) : (D.targets i).card = (TrackD.poolPts (T.targets i)).card := by
    rw [(hD.2.2.2 i).2.1, htargetPts i]
    exact Finset.card_image_of_injective _ profile_toC_injective
  have hOwner : ∀ i q, q ∈ (S.sequence.target i).pts → ∀ Y,
      T.terminal i q = some Y → D.owner i (TrackD.toC q) = Y := by
    intro i q hq Y hτ
    rw [howner i q hq]
    simp [own, terminalOwner, hτ]
  have hsmall : Framework.LittleO
      (fun i => (((S.sequence.target i).pts.filter
        (fun q => T.terminal i q = none)).card : ℝ))
      (fun i => ((D.targets i).card : ℝ)) := by
    simpa only [htargetPts, htargetCard] using (selected_terminal_omissions_small T).2
  have hdense : ∀ᶠ i in atTop, (1 / 4 : ℝ) * (D.centers i).card *
      (D.targets i).card ≤ (terminalSelectedGraph T i).card := by
    simpa only [hsourceCard, htargetCard] using selected_terminal_graph_dense T
  have hexcluded : ∀ i p q, (p, q) ∈ terminalSelectedGraph T i →
      ¬ TrackD.ProjectsInto (F.family i p) p (D.owner i (TrackD.toC q)) := by
    intro i p q hpq
    obtain ⟨_, hq, hselected, Y, hτ⟩ := (mem_terminalSelectedGraph T i p q).mp hpq
    have hq' : q ∈ (S.sequence.target i).pts := by
      simpa only [htargetPts] using hq
    rw [hOwner i q hq' Y hτ]
    exact hselected.2.2.1 Y hτ
  have hreal : ∀ i q, q ∈ (S.sequence.target i).pts →
      T.terminal i q ≠ none → TrackD.IsLine (D.owner i (TrackD.toC q)) →
        TrackD.IsRealFlat (D.owner i (TrackD.toC q)) := by
    intro i q hq hτne hline
    cases hτ : T.terminal i q with
    | none => exact (hτne hτ).elim
    | some Y =>
      rw [hOwner i q hq Y hτ] at hline ⊢
      exact (T.certificate i).terminal.realLines q Y hτ hline
  exact ⟨{
    data := D
    from_profile := hD
    hypotheses := hHyp
    owner_agrees := hOwner
    unassigned_small := hsmall
    graph_dense := hdense
    terminal_excluded := hexcluded
    real_terminal_lines := hreal }⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.ProfileDepthBatch
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d} {α : Type*} [Fintype α]
inductive DepthRateKind where
  | first
  | narrow
  | wide
  deriving DecidableEq
def ProfilePlateau (S : LimitingSeparatedProfile regime) : Type :=
  {j : Fin d // 1 ≤ j.val ∧
    S.b ⟨j.val - 1, by have := j.isLt; omega⟩ < S.b j}
def profileDepthRate (S : LimitingSeparatedProfile regime) (j : ℕ)
    (kind : DepthRateKind) (i : ℕ) : ℝ :=
  match kind with
  | .first => regime.B i * Real.exp
      (S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ * (S.sequence.target i).width)
  | .narrow => regime.B i * Real.exp (-(S.sequence.target i).width *
      ∑ t ∈ (Finset.univ : Finset (Fin d)).filter (fun t => j ≤ t.val), S.b t)
  | .wide => regime.B i * Real.exp (-2 * (S.sequence.target i).width)
def profileDepthRateAllowed (S : LimitingSeparatedProfile regime) (j : ℕ)
    (hj : j < d) (kind : DepthRateKind) : Prop :=
  match kind with
  | .first => True
  | .narrow => Tendsto (fun i => (S.sequence.source i).width /
      (S.sequence.target i).width) atTop (𝓝 0)
  | .wide => Tendsto (fun i => (S.sequence.target i).width /
      (S.sequence.source i).width) atTop (𝓝 0) ∧
      0 < S.b ⟨j, hj⟩ ∧ d - j < d - 1
theorem profile_depth_rate_conclusion {j : ℕ}
    (S : LimitingSeparatedProfile regime) (D : TrackA.SeparatedDepthData regime j)
    (hD : DepthFromProfile S D)
    (hplateau : S.b ⟨j - 1, by have := D.j_lt; omega⟩ < S.b ⟨j, D.j_lt⟩)
    (kind : DepthRateKind) (hkind : profileDepthRateAllowed S j D.j_lt kind)
    (ε : ℝ) (hε : 0 < ε) :
    D.ProjectedDegreeConclusion (profileDepthRate S j kind) ε := by
  have hhyp : D.Hypotheses := profile_depth_hypotheses S D hD hplateau
  have hconc := TrackA.dep_projected_degree D hhyp ε hε
  cases kind with
  | first =>
    have heq : D.firstRate = profileDepthRate S j .first := by
      ext i
      unfold TrackA.SeparatedDepthData.firstRate TrackA.SeparatedDepthData.cutDegree profileDepthRate
      rw [hD.2.2.1, hD.1]
    rw [← heq]
    exact hconc.1
  | narrow =>
    have heq : D.narrowRate = profileDepthRate S j .narrow := by
      ext i
      unfold TrackA.SeparatedDepthData.narrowRate profileDepthRate
      rw [hD.2.2.1, hD.1]
    rw [← heq]
    apply hconc.2.1
    dsimp [profileDepthRateAllowed] at hkind
    simpa only [hD.2.1, hD.1] using hkind
  | wide =>
    have heq : D.wideRate = profileDepthRate S j .wide := by
      ext i
      unfold TrackA.SeparatedDepthData.wideRate profileDepthRate
      rw [hD.1]
    rw [← heq]
    dsimp [profileDepthRateAllowed] at hkind
    obtain ⟨hratio, hb, hk⟩ := hkind
    apply hconc.2.2
    · simpa only [hD.1, hD.2.1] using hratio
    · simpa only [hD.2.2.1] using hb
    · exact hk
structure ProfileDepthBatchData {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    (plateau : α → ProfilePlateau S) (kind : α → DepthRateKind) (ε : α → ℝ) where
  data : (u : ProfilePlateau S) → TrackA.SeparatedDepthData regime u.val.val
  from_profile : ∀ u, DepthFromProfile S (data u)
  hypotheses : ∀ u, (data u).Hypotheses
  terminal_owner : ∀ u, u.val.val = d - 1 →
    ∀ i q, q ∈ (S.sequence.target i).pts → ∀ Y,
      T.terminal i q = some Y → (data u).owner i (TrackD.toC q) = Y
  terminal_excluded : ∀ u, u.val.val = d - 1 →
    ∀ i p q, (p, q) ∈ terminalSelectedGraph T i →
      ¬ TrackD.ProjectsInto (F.family i p) p ((data u).owner i (TrackD.toC q))
  real_terminal_lines : ∀ u, u.val.val = d - 1 →
    ∀ i q, q ∈ (S.sequence.target i).pts → T.terminal i q ≠ none →
      TrackD.IsLine ((data u).owner i (TrackD.toC q)) →
        TrackD.IsRealFlat ((data u).owner i (TrackD.toC q))
  batch : DepthBatchData (fun a => (plateau a).val.val) (fun a => data (plateau a))
    (fun i => (S.sequence.source i).pts.image TrackD.toC)
    (fun i => (S.sequence.target i).pts.image TrackD.toC)
    (fun a => profileDepthRate S (plateau a).val.val (kind a)) ε
theorem selected_profile_depth_batch {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i})
    (plateau : α → ProfilePlateau S) (kind : α → DepthRateKind) (ε : α → ℝ)
    (hε : ∀ a, 0 < ε a)
    (hkind : ∀ a, profileDepthRateAllowed S (plateau a).val.val
      (plateau a).val.isLt (kind a)) :
    Nonempty (ProfileDepthBatchData T S plateau kind ε) := by
  classical
  have hlocal (u : ProfilePlateau S) :
      ∃ D : TrackA.SeparatedDepthData regime u.val.val,
        DepthFromProfile S D ∧ D.Hypotheses ∧
        (u.val.val = d - 1 → ∀ i q, q ∈ (S.sequence.target i).pts → ∀ Y,
          T.terminal i q = some Y → D.owner i (TrackD.toC q) = Y) ∧
        (u.val.val = d - 1 → ∀ i p q, (p, q) ∈ terminalSelectedGraph T i →
          ¬ TrackD.ProjectsInto (F.family i p) p (D.owner i (TrackD.toC q))) ∧
        (u.val.val = d - 1 → ∀ i q, q ∈ (S.sequence.target i).pts →
          T.terminal i q ≠ none → TrackD.IsLine (D.owner i (TrackD.toC q)) →
            TrackD.IsRealFlat (D.owner i (TrackD.toC q))) := by
    by_cases hlast : u.val.val = d - 1
    · have hgap : S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ <
          S.b ⟨u.val.val, u.val.isLt⟩ := u.property.2
      have hfinalGap : S.b ⟨(d - 1) - 1, by have := regime.dimension_ge_three; omega⟩ <
          S.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩ := by
        simpa only [hlast] using hgap
      obtain ⟨E⟩ := selected_terminal_depth T S hsource htarget hfinalGap
      rw [hlast]
      exact ⟨E.data, E.from_profile, E.hypotheses, fun _ => E.owner_agrees,
        fun _ => E.terminal_excluded, fun _ => E.real_terminal_lines⟩
    · obtain ⟨owner, howner⟩ := separated_profile_owners S u.val.val u.val.isLt.le
      obtain ⟨D, hD, _⟩ := separated_depth_data S u.val.val u.property.1 u.val.isLt
        owner howner
      exact ⟨D, hD, profile_depth_hypotheses S D hD u.property.2,
        fun h => (hlast h).elim, fun h => (hlast h).elim, fun h => (hlast h).elim⟩
  choose data hfrom hhyp howner hexcluded hreal using hlocal
  have hcenters : ∀ a i, (data (plateau a)).centers i =
      (S.sequence.source i).pts.image TrackD.toC :=
    fun a i => ((hfrom (plateau a)).2.2.2 i).1
  have htargets : ∀ a i, (data (plateau a)).targets i =
      (S.sequence.target i).pts.image TrackD.toC :=
    fun a i => ((hfrom (plateau a)).2.2.2 i).2.1
  have hconclusion : ∀ a, (data (plateau a)).ProjectedDegreeConclusion
      (profileDepthRate S (plateau a).val.val (kind a)) (ε a) := by
    intro a
    exact profile_depth_rate_conclusion S (data (plateau a)) (hfrom (plateau a))
      (plateau a).property.2 (kind a) (hkind a) (ε a) (hε a)
  obtain ⟨batch⟩ := projected_degree_batch (fun a => (plateau a).val.val)
    (fun a => data (plateau a))
    (fun i => (S.sequence.source i).pts.image TrackD.toC)
    (fun i => (S.sequence.target i).pts.image TrackD.toC)
    (fun a => profileDepthRate S (plateau a).val.val (kind a)) ε
    hcenters htargets hconclusion
  exact ⟨{
    data := data
    from_profile := hfrom
    hypotheses := hhyp
    terminal_owner := howner
    terminal_excluded := hexcluded
    real_terminal_lines := hreal
    batch := batch }⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.ProfileBatchGraph
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d} {α : Type*} [Fintype α]
def profileBatchGraph {F : ConeCoverageSequence regime}
    {T : SelectedProfileSequence F} {S : LimitingSeparatedProfile regime}
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (i : ℕ) :
    Finset (RPoint d × RPoint d) :=
  (terminalSelectedGraph T i).filter (fun pq =>
    TrackD.toC pq.1 ∉ H.batch.badCenters i ∧
    (TrackD.toC pq.1, TrackD.toC pq.2) ∉ batchBadPairs
      (fun a => H.data (plateau a))
      (fun i => (S.sequence.source i).pts.image TrackD.toC)
      (fun i => (S.sequence.target i).pts.image TrackD.toC) H.batch.bad i)
theorem finite_graph_survives_complex_deletion (X Y : ℕ → Finset (RPoint d))
    (Γ : ℕ → Finset (RPoint d × RPoint d))
    (hΓ : ∀ i, Γ i ⊆ X i ×ˢ Y i)
    (badCenters : ℕ → Finset (Point d))
    (badPairs : ℕ → Finset (Point d × Point d))
    (hcenters : Framework.LittleO (fun i => ((badCenters i).card : ℝ))
      (fun i => ((X i).image TrackD.toC).card))
    (hpairs : Framework.LittleO (fun i => ((badPairs i).card : ℝ))
      (fun i => ((X i).image TrackD.toC).card * ((Y i).image TrackD.toC).card))
    (c : ℝ) (hc : 0 < c)
    (hdense : ∀ᶠ i in atTop, c * ((X i).image TrackD.toC).card *
      ((Y i).image TrackD.toC).card ≤ (Γ i).card) :
    ∀ᶠ i in atTop, (c / 2) * ((X i).image TrackD.toC).card *
      ((Y i).image TrackD.toC).card ≤
      (((Γ i).filter (fun pq => TrackD.toC pq.1 ∉ badCenters i ∧
        (TrackD.toC pq.1, TrackD.toC pq.2) ∉ badPairs i)).card : ℝ) := by
  have htoCInj : Function.Injective (TrackD.toC (d := d)) := by
    intro x y h
    ext k
    have hk : TrackD.toC x k = TrackD.toC y k := by rw [h]
    dsimp [TrackD.toC] at hk
    exact Complex.ofReal_injective hk
  let f : RPoint d × RPoint d → Point d × Point d :=
    fun pq => (TrackD.toC pq.1, TrackD.toC pq.2)
  have hfInj : Function.Injective f := by
    intro pq₁ pq₂ h
    dsimp [f] at h
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (htoCInj h1) (htoCInj h2)
  have hc4 : 0 < c / 4 := by linarith
  have hcen := hcenters.def hc4
  have hpr := hpairs.def hc4
  filter_upwards [hdense, hcen, hpr] with i hi hcenBound hprBound
  let NX : ℝ := ((X i).image TrackD.toC).card
  let NY : ℝ := ((Y i).image TrackD.toC).card
  let Γ' := (Γ i).filter (fun pq => TrackD.toC pq.1 ∉ badCenters i ∧
    (TrackD.toC pq.1, TrackD.toC pq.2) ∉ badPairs i)
  let B₁ := (Γ i).filter (fun pq => TrackD.toC pq.1 ∈ badCenters i)
  let B₂ := (Γ i).filter (fun pq => (TrackD.toC pq.1, TrackD.toC pq.2) ∈ badPairs i)
  have hdiffSub : Γ i \ Γ' ⊆ B₁ ∪ B₂ := by
    intro pq hpq
    rw [Finset.mem_sdiff] at hpq
    have hq := hpq.1
    have hnot := hpq.2
    have hdisj : TrackD.toC pq.1 ∈ badCenters i ∨ (TrackD.toC pq.1, TrackD.toC pq.2) ∈ badPairs i := by
      by_contra hneg
      push_neg at hneg
      apply hnot
      rw [Finset.mem_filter]
      exact ⟨hq, hneg.1, hneg.2⟩
    rw [Finset.mem_union]
    cases hdisj with
    | inl h1 => left; exact Finset.mem_filter.mpr ⟨hq, h1⟩
    | inr h2 => right; exact Finset.mem_filter.mpr ⟨hq, h2⟩
  have hcardDiff : ((Γ i \ Γ').card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
    have h1 := Finset.card_le_card hdiffSub
    have h2 := Finset.card_union_le B₁ B₂
    exact_mod_cast h1.trans h2
  have hB₁Sub : B₁ ⊆ ((X i).filter (fun p => TrackD.toC p ∈ badCenters i)) ×ˢ (Y i) := by
    intro pq hpq
    rw [Finset.mem_filter] at hpq
    have hsub := hΓ i hpq.1
    rw [Finset.mem_product] at hsub
    rw [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨hsub.1, hpq.2⟩, hsub.2⟩
  have hB₁Card : (B₁.card : ℝ) ≤ ((badCenters i).card : ℝ) * NY := by
    have hsubCard : B₁.card ≤ (((X i).filter (fun p => TrackD.toC p ∈ badCenters i)) ×ˢ (Y i)).card :=
      Finset.card_le_card hB₁Sub
    rw [Finset.card_product] at hsubCard
    have hcenSub : (((X i).filter (fun p => TrackD.toC p ∈ badCenters i)).image TrackD.toC) ⊆ badCenters i := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter] at hp
      exact hp.2
    have hcenCard : ((X i).filter (fun p => TrackD.toC p ∈ badCenters i)).card ≤ (badCenters i).card := by
      rw [← Finset.card_image_of_injective _ htoCInj]
      exact Finset.card_le_card hcenSub
    have hYcard : (Y i).card = ((Y i).image TrackD.toC).card :=
      (Finset.card_image_of_injective (Y i) htoCInj).symm
    have hB1le : B₁.card ≤ (badCenters i).card * ((Y i).image TrackD.toC).card := by
      calc
        B₁.card ≤ ((X i).filter (fun p => TrackD.toC p ∈ badCenters i)).card * (Y i).card := hsubCard
        _ ≤ (badCenters i).card * (Y i).card := Nat.mul_le_mul_right _ hcenCard
        _ = (badCenters i).card * ((Y i).image TrackD.toC).card := by rw [hYcard]
    have hcast : (B₁.card : ℝ) ≤ ((badCenters i).card : ℝ) * (((Y i).image TrackD.toC).card : ℝ) := by
      exact_mod_cast hB1le
    exact hcast
  have hB₂Card : (B₂.card : ℝ) ≤ ((badPairs i).card : ℝ) := by
    have himageSub : B₂.image f ⊆ badPairs i := by
      intro z hz
      obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_filter] at hpq
      exact hpq.2
    have hcardEq : (B₂.image f).card = B₂.card :=
      Finset.card_image_of_injective B₂ hfInj
    rw [← hcardEq]
    exact_mod_cast Finset.card_le_card himageSub
  have hB₁Bound : (B₁.card : ℝ) ≤ (c / 4) * NX * NY := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hcenBound
    calc
      (B₁.card : ℝ) ≤ ((badCenters i).card : ℝ) * NY := hB₁Card
      _ ≤ ((c / 4) * NX) * NY := mul_le_mul_of_nonneg_right hcenBound (by positivity)
      _ = (c / 4) * NX * NY := by ring
  have hB₂Bound : (B₂.card : ℝ) ≤ (c / 4) * NX * NY := by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hprBound
    calc
      (B₂.card : ℝ) ≤ ((badPairs i).card : ℝ) := hB₂Card
      _ ≤ (c / 4) * (NX * NY) := hprBound
      _ = (c / 4) * NX * NY := by ring
  have hΓ'Lower : ((Γ i).card : ℝ) - ((B₁.card : ℝ) + (B₂.card : ℝ)) ≤ (Γ'.card : ℝ) := by
    have hPartition : (Γ i \ Γ').card + Γ'.card = (Γ i).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hPartitionR : ((Γ i \ Γ').card : ℝ) + (Γ'.card : ℝ) = ((Γ i).card : ℝ) := by
      exact_mod_cast hPartition
    linarith [hcardDiff, hPartitionR]
  calc
    (c / 2) * NX * NY = c * NX * NY - ((c / 4) * NX * NY + (c / 4) * NX * NY) := by ring
    _ ≤ (Γ i).card - ((B₁.card : ℝ) + (B₂.card : ℝ)) := by linarith [hi, hB₁Bound, hB₂Bound]
    _ ≤ (Γ'.card : ℝ) := hΓ'Lower
theorem selected_profile_batch_graph {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i})
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) :
    (∀ᶠ i in atTop, (1 / 8 : ℝ) * ((S.sequence.source i).pts.image TrackD.toC).card *
      ((S.sequence.target i).pts.image TrackD.toC).card ≤ (profileBatchGraph H i).card) ∧
    (∀ i p q, (p, q) ∈ profileBatchGraph H i →
      TrackD.toC p ∉ H.batch.badCenters i ∧ ∀ a,
        (H.data (plateau a)).owner i (TrackD.toC q) ∈
          (H.data (plateau a)).retained i (H.batch.bad a i) (TrackD.toC p)) ∧
    (∀ u, u.val.val = d - 1 → ∀ i p q, (p, q) ∈ profileBatchGraph H i →
      ¬ TrackD.ProjectsInto (F.family i p) p ((H.data u).owner i (TrackD.toC q))) := by
  classical
  let X : ℕ → Finset (RPoint d) := fun i => (S.sequence.source i).pts
  let Y : ℕ → Finset (RPoint d) := fun i => (S.sequence.target i).pts
  have hsourcePool (i : ℕ) : TrackD.poolPts (T.sources i) = X i := by
    rw [hsource i]
    simp [TrackD.poolPts, X]
  have htargetPool (i : ℕ) : TrackD.poolPts (T.targets i) = Y i := by
    rw [htarget i]
    simp [TrackD.poolPts, Y]
  have hsub : ∀ i, terminalSelectedGraph T i ⊆ X i ×ˢ Y i := by
    intro i pq hpq
    obtain ⟨hp, hq, _, _, _⟩ := (mem_terminalSelectedGraph T i pq.1 pq.2).mp hpq
    exact Finset.mem_product.mpr
      ⟨by simpa only [hsourcePool] using hp, by simpa only [htargetPool] using hq⟩
  have hXcard (i : ℕ) : ((X i).image TrackD.toC).card = (X i).card :=
    Finset.card_image_of_injective _ profile_toC_injective
  have hYcard (i : ℕ) : ((Y i).image TrackD.toC).card = (Y i).card :=
    Finset.card_image_of_injective _ profile_toC_injective
  have hdense : ∀ᶠ i in atTop, (1 / 4 : ℝ) * ((X i).image TrackD.toC).card *
      ((Y i).image TrackD.toC).card ≤ (terminalSelectedGraph T i).card := by
    simpa only [hXcard, hYcard, hsourcePool, htargetPool] using
      selected_terminal_graph_dense T
  have hgraphDense := finite_graph_survives_complex_deletion X Y
    (terminalSelectedGraph T) hsub H.batch.badCenters
    (batchBadPairs (fun a => H.data (plateau a))
      (fun i => (X i).image TrackD.toC) (fun i => (Y i).image TrackD.toC) H.batch.bad)
    H.batch.centers_small H.batch.incidence_small (1 / 4) (by norm_num) hdense
  have hretainedDense : ∀ᶠ i in atTop,
      (1 / 8 : ℝ) * ((S.sequence.source i).pts.image TrackD.toC).card *
        ((S.sequence.target i).pts.image TrackD.toC).card ≤ (profileBatchGraph H i).card := by
    simpa only [profileBatchGraph, show ((1 / 4 : ℝ) / 2) = 1 / 8 by norm_num] using
      hgraphDense
  refine ⟨hretainedDense, ?_, ?_⟩
  · intro i p q hpq
    obtain ⟨hterminal, htypical, hpair⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp, hq, _, _, _⟩ := (mem_terminalSelectedGraph T i p q).mp hterminal
    have hpC : TrackD.toC p ∈ (S.sequence.source i).pts.image TrackD.toC := by
      apply Finset.mem_image.mpr
      exact ⟨p, by simpa only [hsourcePool] using hp, rfl⟩
    have hqC : TrackD.toC q ∈ (S.sequence.target i).pts.image TrackD.toC := by
      apply Finset.mem_image.mpr
      exact ⟨q, by simpa only [htargetPool] using hq, rfl⟩
    have hqNot : TrackD.toC q ∉ batchBadTargets (fun a => H.data (plateau a))
        (fun i => (S.sequence.target i).pts.image TrackD.toC) H.batch.bad i (TrackD.toC p) := by
      intro hbad
      apply hpair
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpC, hqC⟩, (Finset.mem_filter.mp hbad).2⟩
    exact ⟨htypical, H.batch.owner_retained i (TrackD.toC p) (TrackD.toC q) hqC hqNot⟩
  · intro u hlast i p q hpq
    exact H.terminal_excluded u hlast i p q (Finset.mem_filter.mp hpq).1
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionEnvelopeInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def rowDirections (p : Point d) (Q : Finset (RPoint d)) : Set (ProjectivePoint d) :=
  {z | ∃ q ∈ Q, ∃ h : TrackD.toC q ≠ p, radialProjection p (TrackD.toC q) h = z}
def rowDirectionEnvelope (p : Point d) (Q : Finset (RPoint d)) (L : ℕ) :
    ProjectiveVariety d :=
  (Bridges.projective_envelope d (rowDirections p Q) L).choose
def directionEnvelopeFailures {j : ℕ} (D : TrackA.SeparatedDepthData regime j)
    (i : ℕ) (p : Point d) (Q : Finset (RPoint d)) (L : ℕ) : Finset (RPoint d) :=
  Q.filter (fun q => ¬ (radialImage p (D.owner i (TrackD.toC q))).Subvariety
    (rowDirectionEnvelope p Q L))
theorem target_plateau_margin (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (τ : ℝ)
    (hτ : S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ < τ ∧ τ < S.b u.val) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ i in atTop,
      TrackD.OnPlateau (S.sequence.target i).path.time u.val.val ξ τ := by
  classical
  let j : ℕ := u.val.val
  let jFin : Fin d := u.val
  let prev : Fin d := ⟨j - 1, by have := u.val.isLt; omega⟩
  have hj_eq : jFin.val = j := rfl
  have hprev_eq : prev.val = j - 1 := rfl
  have hj_ge : 1 ≤ j := u.property.1
  have hτ1 : S.b prev < τ := hτ.1
  have hτ2 : τ < S.b jFin := hτ.2
  have hgap1 : (0 : ℝ) < τ - S.b prev := sub_pos.mpr hτ1
  have hgap2 : (0 : ℝ) < S.b jFin - τ := sub_pos.mpr hτ2
  let ξ : ℝ := min (τ - S.b prev) (S.b jFin - τ) / 4
  have hξpos : 0 < ξ := by
    dsimp [ξ]
    positivity
  refine ⟨ξ, hξpos, ?_⟩
  have hξ_gap1 : 4 * ξ ≤ τ - S.b prev := by
    dsimp [ξ]
    have hmin_le : min (τ - S.b prev) (S.b jFin - τ) ≤ τ - S.b prev :=
      min_le_left _ _
    linarith
  have hξ_gap2 : 4 * ξ ≤ S.b jFin - τ := by
    dsimp [ξ]
    have hmin_le : min (τ - S.b prev) (S.b jFin - τ) ≤ S.b jFin - τ :=
      min_le_right _ _
    linarith
  have hup : ∀ᶠ i in atTop, ∀ t : Fin d,
      (S.sequence.target i).path.time t ≤ S.b t + ξ := by
    apply eventually_all.mpr
    intro t
    exact (S.target_limit t).eventually (eventually_le_nhds (by linarith : S.b t < S.b t + ξ))
  have hlow : ∀ᶠ i in atTop, ∀ t : Fin d,
      S.b t - ξ ≤ (S.sequence.target i).path.time t := by
    apply eventually_all.mpr
    intro t
    exact (S.target_limit t).eventually (eventually_ge_nhds (by linarith : S.b t - ξ < S.b t))
  filter_upwards [hup, hlow] with i hup_i hlow_i
  intro t
  constructor
  · intro hlt
    have ht_le_prev : t.val ≤ prev.val := by
      rw [hprev_eq]
      omega
    have hfin_le : t ≤ prev := Fin.mk_le_mk.mpr ht_le_prev
    have hb_le : S.b t ≤ S.b prev := S.sorted hfin_le
    have htime_le : (S.sequence.target i).path.time t ≤ S.b prev + ξ := by
      linarith [hup_i t, hb_le]
    linarith [hξ_gap1, htime_le, hξpos]
  · intro hle
    have hfin_le : jFin ≤ t := Fin.mk_le_mk.mpr (by rw [hj_eq]; exact hle)
    have hb_le : S.b jFin ≤ S.b t := S.sorted hfin_le
    have htime_ge : S.b jFin - ξ ≤ (S.sequence.target i).path.time t := by
      linarith [hlow_i t, hb_le]
    linarith [hξ_gap2, htime_ge, hξpos]
theorem target_test_degree (S : LimitingSeparatedProfile regime) (τ : ℝ) :
    ∀ᶠ i in atTop, 1 ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width τ := by
  by_cases hb : τ = 0
  · subst hb
    filter_upwards [regime.B_tendsto.eventually_ge_atTop 1] with i hB
    change 1 ≤ regime.B i * Real.exp (0 * (S.sequence.target i).width)
    rw [zero_mul, Real.exp_zero, mul_one]
    exact hB
  · have hbpos : 0 < |τ| := abs_pos.mpr hb
    let ε : ℝ := 1 / (2 * |τ|)
    have hε : 0 < ε := by positivity
    have hlog : Tendsto (fun i => Real.log (regime.B i)) atTop atTop :=
      Real.tendsto_log_atTop.comp regime.B_tendsto
    filter_upwards [S.sequence.target_small.def hε, hlog.eventually_ge_atTop 0] with i hi hlog₀
    have hwidth_pos : 0 < (S.sequence.target i).width := (S.sequence.width_pos i).2
    have hsmall : (S.sequence.target i).width ≤ ε * Real.log (regime.B i) := by
      simpa only [Real.norm_eq_abs, abs_of_pos hwidth_pos, abs_of_nonneg hlog₀] using hi
    have hscale : |τ| * (S.sequence.target i).width ≤ (1 / 2 : ℝ) * Real.log (regime.B i) := by
      calc
        |τ| * (S.sequence.target i).width ≤ |τ| * (ε * Real.log (regime.B i)) :=
          mul_le_mul_of_nonneg_left hsmall (abs_nonneg τ)
        _ = (|τ| * (1 / (2 * |τ|))) * Real.log (regime.B i) := by ring
        _ = (1 / 2 : ℝ) * Real.log (regime.B i) := by
          have hne : |τ| ≠ 0 := hbpos.ne'
          have : |τ| * (1 / (2 * |τ|)) = (1 / 2 : ℝ) := by
            field_simp
          rw [this]
    have hbs : - ((1 / 2 : ℝ) * Real.log (regime.B i)) ≤ τ * (S.sequence.target i).width := by
      have hle : - (|τ| * (S.sequence.target i).width) ≤ τ * (S.sequence.target i).width := by
        have : -|τ| ≤ τ := by linarith [neg_le_abs τ]
        nlinarith [hwidth_pos]
      linarith
    have hsum : 0 ≤ Real.log (regime.B i) + τ * (S.sequence.target i).width := by
      linarith
    change 1 ≤ regime.B i * Real.exp (τ * (S.sequence.target i).width)
    have hBpos : 0 < regime.B i := regime.B_pos i
    calc
      (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (regime.B i) + τ * (S.sequence.target i).width) :=
        Real.exp_le_exp.mpr hsum
      _ = regime.B i * Real.exp (τ * (S.sequence.target i).width) := by
        rw [Real.exp_add, Real.exp_log hBpos]
theorem direction_envelope_equation_proper (p : Point d) (Q : Finset (RPoint d))
    (L : ℕ) (Y : AffineVariety d)
    (hY : ¬ (radialImage p Y).Subvariety (rowDirectionEnvelope p Q L)) :
    ∃ f : Poly d, f ∈ Bridges.homogeneousEquations (rowDirections p Q) L ∧
      f ∉ (radialImage p Y).ideal := by
  classical
  by_contra h
  push Not at h
  have hall : ∀ f ∈ Bridges.homogeneousEquations (rowDirections p Q) L,
      f ∈ (radialImage p Y).ideal := fun f hf => h f hf
  let T := rowDirections p Q
  let V := rowDirectionEnvelope p Q L
  let W := radialImage p Y
  have hspec := (Bridges.projective_envelope d T L).choose_spec
  have hVpoints : V.points = {z | ∀ f ∈ Bridges.homogeneousEquations T L,
      MvPolynomial.eval z.rep f = 0} := hspec.1
  have hWsubV : W.points ⊆ V.points := by
    intro z hz
    rw [hVpoints]
    intro f hf
    have hfW : f ∈ W.ideal := hall f hf
    have hzrep : z.rep ∈ MvPolynomial.zeroLocus ℂ W.ideal :=
      hz z.rep z.rep_nonzero (Projectivization.mk_rep z)
    have hae := MvPolynomial.mem_zeroLocus_iff.mp hzrep f hfW
    simpa [MvPolynomial.aeval_eq_eval] using hae
  have hrep_sub : ProjectiveVariety.nonzeroRepresentatives W.points ⊆
      ProjectiveVariety.nonzeroRepresentatives V.points := by
    intro v hv
    obtain ⟨hv0, hp⟩ := hv
    exact ⟨hv0, hWsubV hp⟩
  have hVeq : V.ideal = ProjectiveVariety.vanishingIdeal V.points :=
    (ProjectiveVariety.vanishingIdeal_points V).symm
  have hWeq : W.ideal = ProjectiveVariety.vanishingIdeal W.points :=
    (ProjectiveVariety.vanishingIdeal_points W).symm
  have hle : V.ideal ≤ W.ideal := by
    rw [hVeq, hWeq]
    exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrep_sub
  exact hY hle
theorem direction_envelope_proper_cuts (p : Point d) (Q : Finset (RPoint d)) (L : ℕ) :
    ∃ g : AffineVariety d → Poly d,
      (∀ Y, (g Y).totalDegree ≤ L) ∧
      (∀ Y, ¬ (radialImage p Y).Subvariety (rowDirectionEnvelope p Q L) → g Y ∉ Y.ideal) ∧
      ∀ Y q, q ∈ Q → TrackD.toC q ≠ p → MvPolynomial.eval (TrackD.toC q) (g Y) = 0 := by
  classical
  have hYexists : ∀ Y : AffineVariety d, ∃ gY : Poly d,
      (gY.totalDegree ≤ L) ∧
      (¬ (radialImage p Y).Subvariety (rowDirectionEnvelope p Q L) → gY ∉ Y.ideal) ∧
      (∀ q ∈ Q, TrackD.toC q ≠ p → MvPolynomial.eval (TrackD.toC q) gY = 0) := by
    intro Y
    by_cases hY : ¬ (radialImage p Y).Subvariety (rowDirectionEnvelope p Q L)
    · obtain ⟨f, hf_mem, hf_proper⟩ := direction_envelope_equation_proper p Q L Y hY
      obtain ⟨hf_hom, hf_van⟩ := hf_mem
      obtain ⟨g, hg_deg, hg_proper, hg_eval⟩ :=
        Request.bounded_radial_pullback p Y f hf_hom
      refine ⟨g, hg_deg, fun _ => hg_proper hf_proper, ?_⟩
      intro q hq hne
      rw [hg_eval]
      apply hf_van
      show TrackD.toC q - p ∈ ProjectiveVariety.nonzeroRepresentatives (rowDirections p Q)
      refine ⟨sub_ne_zero.mpr hne, ?_⟩
      show Projectivization.mk ℂ (TrackD.toC q - p) _ ∈ rowDirections p Q
      exact ⟨q, hq, hne, rfl⟩
    · refine ⟨0, Nat.zero_le L, fun h => False.elim (hY h), ?_⟩
      intro q _ _
      simp
  choose g hg using hYexists
  exact ⟨g, fun Y => (hg Y).1, fun Y => (hg Y).2.1, fun Y q hq hne => (hg Y).2.2 q hq hne⟩
theorem assigned_submass_of_real_subset {j : ℕ}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) (Q : Finset (RPoint d))
    (hQ : Q.image TrackD.toC ⊆ D.targets i) :
    (Q.card : ℝ) ≤ D.submass i (Q.image (fun q => D.owner i (TrackD.toC q))) := by
  classical
  let J : AffineFamily.Family d := Q.image (fun q => D.owner i (TrackD.toC q))
  have hsubmass : D.submass i J
      = (((D.targets i).filter (fun q => D.owner i q ∈ J)).card : ℝ) :=
    submass_eq_assigned_card D i J
  rw [hsubmass]
  have himgSub : Q.image TrackD.toC ⊆ (D.targets i).filter (fun q => D.owner i q ∈ J) := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have htarget : TrackD.toC q ∈ D.targets i := hQ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    have hown : D.owner i (TrackD.toC q) ∈ J :=
      Finset.mem_image.mpr ⟨q, hq, rfl⟩
    exact Finset.mem_filter.mpr ⟨htarget, hown⟩
  have hcardImg : (Q.image TrackD.toC).card = Q.card :=
    Finset.card_image_of_injective _ profile_toC_injective
  have hleNat : (Q.image TrackD.toC).card ≤ ((D.targets i).filter (fun q => D.owner i q ∈ J)).card :=
    Finset.card_le_card himgSub
  calc
    (Q.card : ℝ) = ((Q.image TrackD.toC).card : ℝ) := by rw [hcardImg]
    _ ≤ (((D.targets i).filter (fun q => D.owner i q ∈ J)).card : ℝ) := by
        exact_mod_cast hleNat
theorem retained_projected_family_pure {j : ℕ}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) (p : Point d)
    (bad : Finset (Point d × AffineVariety d)) (J : AffineFamily.Family d)
    (hJ : J ⊆ D.retained i bad p)
    (hdim : ∀ Y ∈ D.retained i bad p, (radialImage p Y).dimension = d - j)
    (houtside : ∀ Y ∈ J, ∃ x ∈ Y.points, x ≠ p) :
    ProjectiveFamily.IsPure (TrackA.projectedFamily p J) (d - j) := by
  intro W hW
  obtain ⟨Y, hYJ, rfl⟩ := Finset.mem_image.mp hW
  have hYret : Y ∈ D.retained i bad p := hJ hYJ
  have hYcar : Y ∈ D.carriers i := (Finset.mem_filter.mp hYret).1
  have hirr_car := (D.carrier_pure i Y hYcar).1
  have hirr : (radialImage p Y).IsIrreducible :=
    radialImage_irreducible p Y hirr_car (houtside Y hYJ)
  exact ⟨hirr, hdim Y hYret⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionEnvelope
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem direction_envelope_failures_small (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (D : TrackA.SeparatedDepthData regime u.val.val)
    (hD : DepthFromProfile S D) (τ : ℝ)
    (hτ : S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ < τ ∧ τ < S.b u.val) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      ∀ p : Point d, ∀ Q : Finset (RPoint d), Q ⊆ (S.sequence.target i).pts →
        (∀ q ∈ Q, TrackD.toC q ≠ p) →
        ((directionEnvelopeFailures D i p Q
          ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊).card : ℝ)
          ≤ δ * (S.sequence.target i).pts.card := by
  classical
  intro δ hδ
  obtain ⟨ξ, hξ, hplateau⟩ := target_plateau_margin S u τ hτ
  obtain ⟨θ₁, hθ₁, η, hη, hηξ, s₁, hcuts⟩ := TrackD.prof_regularity_cuts_with_margin d
    regime.dimension_ge_three δ hδ ξ hξ 1 le_rfl
  filter_upwards [S.sequence.good θ₁ hθ₁ η hη 1 le_rfl,
    hplateau, S.sequence.target_grows.eventually_ge_atTop s₁, target_test_degree S τ]
    with i hgood hplateaui hwidth htest
  intro p Q hQ hneq
  let L : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
  obtain ⟨g, hgdeg, hgproper, hgzero⟩ := direction_envelope_proper_cuts p Q L
  have hdegree : ∀ Z : AffineVariety d, ((g Z).totalDegree : ℝ) ≤
      1 * TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ := by
    intro Z
    have hnat : ((g Z).totalDegree : ℝ) ≤ (L : ℝ) := by exact_mod_cast hgdeg Z
    have hfloor : (L : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width τ := Nat.floor_le (by linarith)
    exact hnat.trans (by simpa only [one_mul] using hfloor)
  have hcap := hcuts (regime.P i) (S.sequence.target i) hgood.2 hwidth
    u.val.val u.val.isLt τ hplateaui htest g hdegree
  have hsub : directionEnvelopeFailures D i p Q L ⊆
      (S.sequence.target i).pts.filter (fun q =>
        ∃ Z ∈ (S.sequence.target i).path.localCarriers u.val.val (TrackD.toC q),
          g Z ∉ Z.ideal ∧ MvPolynomial.eval (TrackD.toC q) (g Z) = 0) := by
    intro q hq
    obtain ⟨hqQ, houtside⟩ := Finset.mem_filter.mp hq
    have hqTarget := hQ hqQ
    have hqD : TrackD.toC q ∈ D.targets i := by
      rw [(hD.2.2.2 i).2.1]
      exact Finset.mem_image.mpr ⟨q, hqTarget, rfl⟩
    have hlocal : D.owner i (TrackD.toC q) ∈
        (S.sequence.target i).path.localCarriers u.val.val (TrackD.toC q) :=
      ⟨(hD.2.2.2 i).2.2.2.1 q hqTarget, D.owner_contains i _ hqD⟩
    exact Finset.mem_filter.mpr ⟨hqTarget,
      ⟨D.owner i (TrackD.toC q), hlocal, hgproper _ houtside,
        hgzero _ q hqQ (hneq q hqQ)⟩⟩
  have hcard : ((directionEnvelopeFailures D i p Q L).card : ℝ) ≤
      (((S.sequence.target i).pts.filter (fun q =>
        ∃ Z ∈ (S.sequence.target i).path.localCarriers u.val.val (TrackD.toC q),
          g Z ∉ Z.ideal ∧ MvPolynomial.eval (TrackD.toC q) (g Z) = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans hcap
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionGroupInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def envelopeDimensionPart (F : ProjectiveFamily.Family d) (h : ℕ) :
    ProjectiveFamily.Family d := F.filter (fun C => C.dimension = h)
def rowDirectionRank (p : Point d) (Q : Finset (RPoint d)) (L : ℕ) : ℕ :=
  (ProjectiveVariety.closure (rowDirections p Q)).hilbert L
theorem row_direction_rank_envelope (p : Point d) (Q : Finset (RPoint d)) (L : ℕ) :
    (rowDirectionEnvelope p Q L).hilbert L = rowDirectionRank p Q L := by
  classical
  let T : Set (ProjectivePoint d) := rowDirections p Q
  let V := rowDirectionEnvelope p Q L
  let C0 := ProjectiveVariety.closure T
  show V.hilbert L = C0.hilbert L
  have henv := (Bridges.projective_envelope d T L).choose_spec
  have hVeq : V = (Bridges.projective_envelope d T L).choose := rfl
  have hpoints : V.points = {pp | ∀ f ∈ Bridges.homogeneousEquations T L,
      MvPolynomial.eval pp.rep f = 0} := henv.1
  have hideal : ∀ f : Poly d, f.IsHomogeneous L →
      (f ∈ V.ideal ↔ ∀ v ∈ ProjectiveVariety.nonzeroRepresentatives T,
        MvPolynomial.eval v f = 0) := henv.2.1
  have hC0ideal : C0.ideal = ProjectiveVariety.vanishingIdeal T := rfl
  have hTsubV : T ⊆ V.points := by
    intro pp hpp
    rw [hpoints]
    intro f hf
    obtain ⟨_, hfvan⟩ := hf
    apply hfvan
    refine ⟨pp.rep_nonzero, ?_⟩
    simpa using hpp
  have hIV : V.ideal ≤ C0.ideal := by
    intro f hf
    show f ∈ ProjectiveVariety.vanishingIdeal T
    have hmem : f ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives T) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro v ⟨hv, hp⟩
      have hpV : Projectivization.mk ℂ v hv ∈ V.points := hTsubV hp
      have hvZero : v ∈ MvPolynomial.zeroLocus ℂ V.ideal :=
        hpV v hv rfl
      exact MvPolynomial.mem_zeroLocus_iff.mp hvZero f hf
    simpa [ProjectiveVariety.vanishingIdeal] using hmem
  have hhom_eq : ∀ f : Poly d, f.IsHomogeneous L → (f ∈ C0.ideal ↔ f ∈ V.ideal) := by
    intro f hfhom
    constructor
    · intro hfC0
      have hvan : ∀ v ∈ ProjectiveVariety.nonzeroRepresentatives T,
          MvPolynomial.eval v f = 0 := by
        have hmem : f ∈ MvPolynomial.vanishingIdeal ℂ
            (ProjectiveVariety.nonzeroRepresentatives T) := by
          simpa [hC0ideal, ProjectiveVariety.vanishingIdeal] using hfC0
        exact MvPolynomial.mem_vanishingIdeal_iff.mp hmem
      exact (hideal f hfhom).mpr hvan
    · intro hfV
      exact hIV hfV
  let φ : (Poly d ⧸ V.ideal) →ₗ[ℂ] (Poly d ⧸ C0.ideal) :=
    (Ideal.Quotient.factorₐ ℂ hIV).toLinearMap
  have hφ_mk (q : Poly d) :
      φ ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap q) =
        (Ideal.Quotient.mkₐ ℂ C0.ideal).toLinearMap q := by
    simp [φ]
  let e : V.restrictionSpace L →ₗ[ℂ] C0.restrictionSpace L :=
    { toFun := fun x => ⟨φ x.val, by
        rcases x.property with ⟨q, hq, hqx⟩
        refine ⟨q, hq, ?_⟩
        calc
          (Ideal.Quotient.mkₐ ℂ C0.ideal).toLinearMap q =
              φ ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap q) := (hφ_mk q).symm
          _ = φ x.val := congrArg φ hqx
      ⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact φ.map_add x.val y.val
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact φ.map_smul c x.val }
  have hzero : ∀ x : V.restrictionSpace L, e x = 0 → x = 0 := by
    intro x hx
    rcases x.property with ⟨q, hq, hqx⟩
    have hφzero : φ x.val = 0 := by
      simpa [e] using congrArg Subtype.val hx
    have hqzero : (Ideal.Quotient.mkₐ ℂ C0.ideal).toLinearMap q = 0 := by
      calc
        (Ideal.Quotient.mkₐ ℂ C0.ideal).toLinearMap q =
            φ ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap q) := (hφ_mk q).symm
        _ = φ x.val := congrArg φ hqx
        _ = 0 := hφzero
    have hqC0 : q ∈ C0.ideal := Ideal.Quotient.eq_zero_iff_mem.mp hqzero
    have hqhom : q.IsHomogeneous L :=
      (MvPolynomial.mem_homogeneousSubmodule L q).mp hq
    have hqV : q ∈ V.ideal := (hhom_eq q hqhom).mp hqC0
    apply Subtype.ext
    calc
      x.val = (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap q := hqx.symm
      _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hqV
  have hinj : Function.Injective e := by
    intro x y hxy
    have heqzero : e (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hxy0 : x - y = 0 := hzero (x - y) heqzero
    exact sub_eq_zero.mp hxy0
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨q, hq, hqy⟩ := y.property
    let x : V.restrictionSpace L :=
      ⟨(Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap q, ⟨q, hq, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    calc
      φ ((Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap q) =
          (Ideal.Quotient.mkₐ ℂ C0.ideal).toLinearMap q := hφ_mk q
      _ = y.val := hqy
  have hfin : Module.finrank ℂ (V.restrictionSpace L)
      = Module.finrank ℂ (C0.restrictionSpace L) :=
    (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq
  unfold ProjectiveVariety.hilbert
  exact hfin
theorem row_direction_rank_le (p : Point d) (Q : Finset (RPoint d))
    (V : ProjectiveVariety d) (hQV : rowDirections p Q ⊆ V.points) (L : ℕ) :
    rowDirectionRank p Q L ≤ V.hilbert L := by
  classical
  let C0 := ProjectiveVariety.closure (rowDirections p Q)
  show C0.hilbert L ≤ V.hilbert L
  have hrepSub : ProjectiveVariety.nonzeroRepresentatives (rowDirections p Q) ⊆
      ProjectiveVariety.nonzeroRepresentatives V.points := by
    rintro v ⟨hv, hp⟩
    exact ⟨hv, hQV hp⟩
  have hI : V.ideal ≤ C0.ideal := by
    have hV : V.ideal = ProjectiveVariety.vanishingIdeal V.points :=
      V.vanishingIdeal_points.symm
    have hC0 : C0.ideal = ProjectiveVariety.vanishingIdeal (rowDirections p Q) := rfl
    rw [hV, hC0]
    exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrepSub
  let hfactor := OAI.PiExponentJets.W64.quotientSectionFactor V.ideal C0.ideal hI L
  have hsurj := OAI.PiExponentJets.W64.quotientSectionFactor_surjective V.ideal C0.ideal hI L
  have hsurj' : Function.Surjective hfactor := by simpa [hfactor] using hsurj
  have hrange : LinearMap.range hfactor = ⊤ := LinearMap.range_eq_top.mpr hsurj'
  have hle := hfactor.finrank_range_le
  rw [hrange, finrank_top] at hle
  show C0.hilbert L ≤ V.hilbert L
  unfold ProjectiveVariety.hilbert ProjectiveVariety.restrictionSpace
  exact hle
theorem projective_family_hilbert_mono (F : ProjectiveFamily.Family d)
    (V : ProjectiveVariety d) (hFV : ∀ C ∈ F, C.Subvariety V) (L : ℕ) :
    ProjectiveFamily.hilbert F L ≤ V.hilbert L := by
  classical
  let H := ProjectiveFamily.locus F
  show H.hilbert L ≤ V.hilbert L
  have hpointsSubset : H.points ⊆ V.points := by
    intro p hp
    rw [ProjectiveFamily.points_locus] at hp
    rcases Set.mem_iUnion.mp hp with ⟨C, hC⟩
    rcases Set.mem_iUnion.mp hC with ⟨hCF, hpC⟩
    have hsub := hFV C hCF
    intro v hv heq
    have hvC : v ∈ MvPolynomial.zeroLocus ℂ C.ideal := hpC v hv heq
    exact MvPolynomial.zeroLocus_anti_mono hsub hvC
  have hrepSub : ProjectiveVariety.nonzeroRepresentatives H.points ⊆
      ProjectiveVariety.nonzeroRepresentatives V.points := by
    rintro v ⟨hv, hp⟩
    exact ⟨hv, hpointsSubset hp⟩
  have hI : V.ideal ≤ H.ideal := by
    have hV : V.ideal = ProjectiveVariety.vanishingIdeal V.points :=
      V.vanishingIdeal_points.symm
    have hH : H.ideal = ProjectiveVariety.vanishingIdeal H.points := by
      have := H.vanishingIdeal_points
      exact this.symm
    rw [hV, hH]
    exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrepSub
  let hfactor := OAI.PiExponentJets.W64.quotientSectionFactor V.ideal H.ideal hI L
  have hsurj := OAI.PiExponentJets.W64.quotientSectionFactor_surjective V.ideal H.ideal hI L
  have hsurj' : Function.Surjective hfactor := by simpa [hfactor] using hsurj
  have hrange : LinearMap.range hfactor = ⊤ := LinearMap.range_eq_top.mpr hsurj'
  have hle := hfactor.finrank_range_le
  rw [hrange, finrank_top] at hle
  unfold ProjectiveVariety.hilbert ProjectiveVariety.restrictionSpace
  exact hle
theorem projective_degree_subset (F G : ProjectiveFamily.Family d) (hFG : F ⊆ G)
    (hG : ∀ C ∈ G, C.IsIrreducible) :
    ProjectiveFamily.degree F ≤ ProjectiveFamily.degree G := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg hFG
  intro C hC _
  have hirr : C.IsIrreducible := hG C hC
  have hNe : C.affineCone.ideal ≠ ⊤ := by
    show C.ideal ≠ ⊤
    exact hirr.ne_top
  have h1 : (1 : ℚ) ≤ C.affineCone.degree :=
    AffineVariety.one_le_degree _ hNe
  have hcone : C.affineCone.degree = C.degree :=
    ProjectiveVariety.degree_cone C
  rw [← hcone]
  linarith
theorem assigned_row_directions_subset {j : ℕ}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) (p : Point d)
    (Q : Finset (RPoint d)) (C : ProjectiveFamily.Family d)
    (hQ : Q.image TrackD.toC ⊆ D.targets i)
    (hneq : ∀ q ∈ Q, TrackD.toC q ≠ p)
    (hcover : ∀ q ∈ Q, ∃ W ∈ C,
      (radialImage p (D.owner i (TrackD.toC q))).Subvariety W) :
    rowDirections p Q ⊆ (ProjectiveFamily.locus C).points := by
  intro z hz
  obtain ⟨q, hq, hne, rfl⟩ := hz
  have htarget : TrackD.toC q ∈ D.targets i :=
    hQ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  have hmemOwner : TrackD.toC q ∈ (D.owner i (TrackD.toC q)).points :=
    D.owner_contains i _ htarget
  have hdirMem : radialProjection p (TrackD.toC q) (hneq q hq)
      ∈ (radialImage p (D.owner i (TrackD.toC q))).points := by
    apply ProjectiveVariety.subset_closure
    exact ⟨TrackD.toC q, hmemOwner, hneq q hq, rfl⟩
  obtain ⟨W, hWC, hsub⟩ := hcover q hq
  have hWpoints : radialProjection p (TrackD.toC q) (hneq q hq) ∈ W.points := by
    intro v hv heq
    have hvMem : v ∈ MvPolynomial.zeroLocus ℂ (radialImage p (D.owner i (TrackD.toC q))).ideal :=
      hdirMem v hv heq
    exact MvPolynomial.zeroLocus_anti_mono hsub hvMem
  rw [ProjectiveFamily.points_locus]
  exact Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr ⟨hWC, hWpoints⟩⟩
theorem finite_dimension_row_pigeonhole (Q : Finset (RPoint d))
    (f : RPoint d → ℕ) (l : ℕ) (hl : l ≤ d)
    (hf : ∀ q ∈ Q, l ≤ f q ∧ f q ≤ d) :
    ∃ h : ℕ, l ≤ h ∧ h ≤ d ∧
      (Q.card : ℝ) ≤ (d + 1 : ℝ) * ((Q.filter (fun q => f q = h)).card : ℝ) := by
  classical
  let S := Finset.Icc l d
  have hmemS : ∀ q ∈ Q, f q ∈ S := fun q hq => Finset.mem_Icc.mpr (hf q hq)
  have hfilterSelf : Q.filter (fun q => f q ∈ S) = Q := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact h.1
    · intro hq; exact ⟨hq, hmemS q hq⟩
  have hsumR : ∑ h ∈ S, ((Q.filter (fun q => f q = h)).card : ℝ) = (Q.card : ℝ) := by
    have hfib := Finset.sum_fiberwise_eq_sum_filter Q S f (fun _ => (1 : ℝ))
    have hleft : (∑ h ∈ S, ((Q.filter (fun q => f q = h)).card : ℝ))
        = ∑ h ∈ S, ∑ q ∈ Q.filter (fun q => f q = h), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro h _
      simp
    have hright : ((Q.card : ℝ)) = ∑ q ∈ Q.filter (fun q => f q ∈ S), (1 : ℝ) := by
      simp [hfilterSelf]
    rw [hleft, hright]
    exact hfib
  have hScard_le : (S.card : ℝ) ≤ (d + 1 : ℝ) := by
    have h1 : S.card = d + 1 - l := Nat.card_Icc l d
    have h2 : S.card ≤ d + 1 := by omega
    exact_mod_cast h2
  have hSne : S.Nonempty := by
    use l
    simp [S, Finset.mem_Icc, hl]
  by_contra hcon
  push Not at hcon
  have hlt_each : ∀ h ∈ S, (d + 1 : ℝ) * ((Q.filter (fun q => f q = h)).card : ℝ)
      < (Q.card : ℝ) := by
    intro h hh
    have hle1 : l ≤ h := (Finset.mem_Icc.mp hh).1
    have hle2 : h ≤ d := (Finset.mem_Icc.mp hh).2
    exact hcon h hle1 hle2
  have hsum_lt : ∑ h ∈ S, (d + 1 : ℝ) * ((Q.filter (fun q => f q = h)).card : ℝ)
      < ∑ h ∈ S, (Q.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hSne hlt_each
  have hleft_eq : ∑ h ∈ S, (d + 1 : ℝ) * ((Q.filter (fun q => f q = h)).card : ℝ)
      = (d + 1 : ℝ) * (Q.card : ℝ) := by
    rw [← Finset.mul_sum, hsumR]
  have hright_eq : ∑ h ∈ S, (Q.card : ℝ) = (S.card : ℝ) * (Q.card : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hleft_eq, hright_eq] at hsum_lt
  by_cases hQ0 : (Q.card : ℝ) = 0
  ·
    have hlS : l ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hl⟩
    have hlt_l := hlt_each l hlS
    rw [hQ0] at hlt_l
    have hfilter_le : ((Q.filter (fun q => f q = l)).card : ℝ) ≤ (Q.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    rw [hQ0] at hfilter_le
    have hnonneg : (0 : ℝ) ≤ (d + 1 : ℝ) * ((Q.filter (fun q => f q = l)).card : ℝ) := by
      apply mul_nonneg (by positivity) (Nat.cast_nonneg _)
    linarith
  ·
    have hQpos : (0 : ℝ) < (Q.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hQ0)
    have hle_mul : (S.card : ℝ) * (Q.card : ℝ) ≤ (d + 1 : ℝ) * (Q.card : ℝ) :=
      mul_le_mul_of_nonneg_right hScard_le hQpos.le
    linarith
structure DirectionEnvelopeGroup {j : ℕ} (D : TrackA.SeparatedDepthData regime j)
    (i : ℕ) (p : Point d) (Q : Finset (RPoint d)) (L : ℕ)
    (bad : Finset (Point d × AffineVariety d)) where
  components : ProjectiveFamily.Family d
  components_spec : ∀ C ∈ components,
    C.IsIrreducible ∧ C.IsComponentOf (rowDirectionEnvelope p Q L) ∧ C.dimension ≤ d
  components_locus : ProjectiveFamily.locus components = rowDirectionEnvelope p Q L
  components_defined : ProjectiveFamily.ComponentsDefinedInDegree components L
  dimension : ℕ
  dimension_ge : d - j ≤ dimension
  dimension_le : dimension ≤ d
  choice : ProjectiveVariety d → ProjectiveVariety d
  row : Finset (RPoint d)
  row_subset : row ⊆ Q
  owner_retained : ∀ q ∈ row, D.owner i (TrackD.toC q) ∈ D.retained i bad p
  owner_dimension : ∀ q ∈ row, (radialImage p (D.owner i (TrackD.toC q))).dimension = d - j
  chosen_member : ∀ q ∈ row, choice (radialImage p (D.owner i (TrackD.toC q))) ∈
    envelopeDimensionPart components dimension
  chosen_contains : ∀ q ∈ row, (radialImage p (D.owner i (TrackD.toC q))).Subvariety
    (choice (radialImage p (D.owner i (TrackD.toC q))))
  chosen_equal : ∀ q ∈ row,
    (radialImage p (D.owner i (TrackD.toC q))).dimension = dimension →
    radialImage p (D.owner i (TrackD.toC q)) =
      choice (radialImage p (D.owner i (TrackD.toC q)))
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionGroups
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem dense_direction_envelope_group {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (S : LimitingSeparatedProfile regime)
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (a : α) (τ : ℝ)
    (hτ : S.b ⟨(plateau a).val.val - 1, by have := (plateau a).val.isLt; omega⟩ < τ ∧
      τ < S.b (plateau a).val) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p ∈ (S.sequence.source i).pts.image TrackD.toC, p ∉ H.batch.badCenters i →
      ∀ Q : Finset (RPoint d), Q ⊆ (S.sequence.target i).pts →
        (∀ q ∈ Q, TrackD.toC q ≠ p) →
        (∀ q ∈ Q, TrackD.toC q ∉ batchBadTargets (fun a => H.data (plateau a))
          (fun i => (S.sequence.target i).pts.image TrackD.toC) H.batch.bad i p) →
        ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q.card →
        ∃ G : DirectionEnvelopeGroup (H.data (plateau a)) i p Q
          ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
          (H.batch.bad a i),
          (ρ / (2 * (d + 1 : ℝ))) *
            (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ G.row.card := by
  classical
  let D := H.data (plateau a)
  have hfrom : DepthFromProfile S D := H.from_profile (plateau a)
  have htargetCard (i : ℕ) : ((S.sequence.target i).pts.image TrackD.toC).card =
      (S.sequence.target i).pts.card :=
    Finset.card_image_of_injective _ profile_toC_injective
  intro ρ hρ
  have hhalf : 0 < ρ / 2 := by positivity
  filter_upwards [direction_envelope_failures_small S (plateau a) D hfrom τ hτ
      (ρ / 2) hhalf, H.batch.dimension] with i hcapture hdim
  intro p hp htypical Q hQ hneq hsurvives hdense
  let L : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
  let V := rowDirectionEnvelope p Q L
  let R : Finset (RPoint d) := Q \ directionEnvelopeFailures D i p Q L
  let J : AffineFamily.Family d := R.image (fun q => D.owner i (TrackD.toC q))
  have hRQ : R ⊆ Q := Finset.sdiff_subset
  have hqD (q : RPoint d) (hq : q ∈ Q) : TrackD.toC q ∈ D.targets i := by
    rw [(hfrom.2.2.2 i).2.1]
    exact Finset.mem_image.mpr ⟨q, hQ hq, rfl⟩
  have hbadSub : directionEnvelopeFailures D i p Q L ⊆ Q := Finset.filter_subset _ _
  have hcard : (R.card : ℝ) + (directionEnvelopeFailures D i p Q L).card = Q.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hbadSub
  have hbad := hcapture p Q hQ hneq
  rw [← htargetCard i] at hbad
  have hRmass : (ρ / 2) * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤
      (R.card : ℝ) := by linarith
  have hJsub : J ⊆ D.retained i (H.batch.bad a i) p := by
    intro Y hY
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    have hqQ := hRQ hq
    have hqTarget : TrackD.toC q ∈ (S.sequence.target i).pts.image TrackD.toC :=
      Finset.mem_image.mpr ⟨q, hQ hqQ, rfl⟩
    exact H.batch.owner_retained i p (TrackD.toC q) hqTarget (hsurvives q hqQ) a
  have hJenv : ∀ Y ∈ J, (radialImage p Y).Subvariety V := by
    intro Y hY
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    by_contra hnot
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hRQ hq, hnot⟩)
  have houtside : ∀ Y ∈ J, ∃ x ∈ Y.points, x ≠ p := by
    intro Y hY
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    exact ⟨TrackD.toC q, D.owner_contains i _ (hqD q (hRQ hq)), hneq q (hRQ hq)⟩
  have hpure := retained_projected_family_pure D i p (H.batch.bad a i) J hJsub
    (hdim a p hp htypical) houtside
  have henvspec := (Bridges.projective_envelope d (rowDirections p Q) L).choose_spec
  obtain ⟨C, hC, hlocus⟩ := Request.homogeneous_envelope_carriers d
    regime.dimension_ge_three L (Bridges.homogeneousEquations (rowDirections p Q) L)
    (fun f hf => hf.1) V henvspec.1
  have hdefined : ProjectiveFamily.ComponentsDefinedInDegree C L := by
    refine ⟨Bridges.homogeneousEquations (rowDirections p Q) L, ?_, ?_⟩
    · intro f hf
      exact ⟨L, le_rfl, hf.1⟩
    · intro W hW
      exact henvspec.2.2 W (hC W hW).2.1
  have hcontainers : ∀ W ∈ TrackA.projectedFamily p J,
      ∃ U ∈ C, W.Subvariety U ∧ W.dimension ≤ U.dimension ∧
        (W.dimension = U.dimension → W = U) := by
    intro W hW
    have hWV : W.Subvariety V := by
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hW
      exact hJenv Y hY
    exact Request.projective_irreducible_container V C
      (fun U hU => (hC U hU).1) hlocus W (hpure W hW).1 hWV
  let choice (W : ProjectiveVariety d) : ProjectiveVariety d :=
    if hW : W ∈ TrackA.projectedFamily p J then (hcontainers W hW).choose else W
  have hchoice (W : ProjectiveVariety d) (hW : W ∈ TrackA.projectedFamily p J) :
      choice W ∈ C ∧ W.Subvariety (choice W) ∧ W.dimension ≤ (choice W).dimension ∧
        (W.dimension = (choice W).dimension → W = choice W) := by
    simpa only [choice, dif_pos hW] using (hcontainers W hW).choose_spec
  have hWmem (q : RPoint d) (hq : q ∈ R) :
      radialImage p (D.owner i (TrackD.toC q)) ∈ TrackA.projectedFamily p J :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
  let f (q : RPoint d) : ℕ := (choice (radialImage p (D.owner i (TrackD.toC q)))).dimension
  have hf : ∀ q ∈ R, d - (plateau a).val.val ≤ f q ∧ f q ≤ d := by
    intro q hq
    have hch := hchoice _ (hWmem q hq)
    have hdimq := (hpure _ (hWmem q hq)).2
    exact ⟨hdimq.symm.trans_le hch.2.2.1, (hC _ hch.1).2.2⟩
  obtain ⟨h, hlh, hhd, hrow⟩ := finite_dimension_row_pigeonhole R f
    (d - (plateau a).val.val) (Nat.sub_le _ _) hf
  let R' := R.filter (fun q => f q = h)
  have hR'R : R' ⊆ R := Finset.filter_subset _ _
  let G : DirectionEnvelopeGroup D i p Q L (H.batch.bad a i) :=
    { components := C
      components_spec := hC
      components_locus := hlocus
      components_defined := hdefined
      dimension := h
      dimension_ge := hlh
      dimension_le := hhd
      choice := choice
      row := R'
      row_subset := hR'R.trans hRQ
      owner_retained := by
        intro q hq
        exact hJsub (Finset.mem_image_of_mem _ (hR'R hq))
      owner_dimension := by
        intro q hq
        exact (hpure _ (hWmem q (hR'R hq))).2
      chosen_member := by
        intro q hq
        exact Finset.mem_filter.mpr
          ⟨(hchoice _ (hWmem q (hR'R hq))).1, (Finset.mem_filter.mp hq).2⟩
      chosen_contains := by
        intro q hq
        exact (hchoice _ (hWmem q (hR'R hq))).2.1
      chosen_equal := by
        intro q hq heq
        apply (hchoice _ (hWmem q (hR'R hq))).2.2.2
        exact heq.trans (Finset.mem_filter.mp hq).2.symm }
  refine ⟨G, ?_⟩
  have htotal : (ρ / 2) * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤
      (d + 1 : ℝ) * (R'.card : ℝ) := hRmass.trans hrow
  change (ρ / (2 * (d + 1 : ℝ))) *
    (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ (R'.card : ℝ)
  calc
    _ = ((ρ / 2) * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ)) /
        (d + 1 : ℝ) := by
      field_simp [show (d + 1 : ℝ) ≠ 0 by positivity] <;> ring
    _ ≤ (R'.card : ℝ) := (div_le_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm] using htotal)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionRank
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem direction_envelope_component_rank (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : Point d) (Q : Finset (RPoint d))
      (L : ℕ) (hL : 1 ≤ L) (F : ProjectiveFamily.Family d)
      (hF : ∀ C ∈ F, C.IsIrreducible)
      (hlocus : ProjectiveFamily.locus F = rowDirectionEnvelope p Q L)
      (hdefined : ProjectiveFamily.ComponentsDefinedInDegree F L) (h : ℕ),
      c * (ProjectiveFamily.degree (envelopeDimensionPart F h) : ℝ) * (L : ℝ)^h ≤
        rowDirectionRank p Q L ∧
      ∀ (Q' : Finset (RPoint d)), rowDirections p Q' ⊆
        (ProjectiveFamily.locus (envelopeDimensionPart F h)).points → ∀ E : ℕ,
        (rowDirectionRank p Q' E : ℝ) ≤
          (ProjectiveFamily.degree (envelopeDimensionPart F h) : ℝ) * ((E+h).choose h : ℝ) := by
  classical
  obtain ⟨c, hc, hlow⟩ := TrackA.poly_hilbert_projective_at_L d
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  refine ⟨(c : ℝ), hcR, ?_⟩
  intro p Q L hL F hF hlocus hdefined h
  let C := envelopeDimensionPart F h
  have hpure : ProjectiveFamily.IsPure C h := by
    intro W hW
    obtain ⟨hWF, hdim⟩ := Finset.mem_filter.mp hW
    exact ⟨hF W hWF, hdim⟩
  have hCdefined : ProjectiveFamily.ComponentsDefinedInDegree C L := by
    obtain ⟨E, hE, hcomp⟩ := hdefined
    refine ⟨E, hE, ?_⟩
    intro W hW
    exact hcomp W (Finset.mem_filter.mp hW).1
  have hlists : TrackA.FromProjectiveLists C L := by
    refine ⟨1, fun _ => C, fun _ => L, ?_⟩
    constructor
    · intro a
      exact ⟨hL, hCdefined⟩
    constructor
    · intro W
      simp
    · simp
  have hCenv : ∀ W ∈ C, W.Subvariety (rowDirectionEnvelope p Q L) := by
    intro W hW
    change (rowDirectionEnvelope p Q L).ideal ≤ W.ideal
    rw [← hlocus, ← ProjectiveVariety.vanishingIdeal_points,
      ← ProjectiveVariety.vanishingIdeal_points W]
    apply MvPolynomial.vanishingIdeal_anti_mono (k := ℂ)
    rintro v ⟨hv, hpW⟩
    refine ⟨hv, ?_⟩
    rw [ProjectiveFamily.points_locus]
    exact Set.mem_iUnion.mpr ⟨W, Set.mem_iUnion.mpr
      ⟨(Finset.mem_filter.mp hW).1, hpW⟩⟩
  have hlower := hlow C h L hpure hL hlists
  have hmono := projective_family_hilbert_mono C (rowDirectionEnvelope p Q L) hCenv L
  rw [row_direction_rank_envelope] at hmono
  have hlowerR : (c : ℝ) * (ProjectiveFamily.degree C : ℝ) * (L : ℝ)^h ≤
      (ProjectiveFamily.hilbert C L : ℝ) := by exact_mod_cast hlower
  refine ⟨hlowerR.trans (by exact_mod_cast hmono), ?_⟩
  intro Q' hQ' E
  have hpoint := row_direction_rank_le p Q' (ProjectiveFamily.locus C) hQ' E
  have hupper := TrackA.poly_hilbert_projective_upper C h hpure E
  have hupperR : (ProjectiveFamily.hilbert C E : ℝ) ≤
      (ProjectiveFamily.degree C : ℝ) * ((E+h).choose h : ℝ) := by exact_mod_cast hupper
  exact (show (rowDirectionRank p Q' E : ℝ) ≤ (ProjectiveFamily.hilbert C E : ℝ) by
    exact_mod_cast hpoint).trans hupperR
theorem dense_direction_envelope_rank_variant {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (S : LimitingSeparatedProfile regime)
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (a : α) (τ : ℝ)
    (hτ : S.b ⟨(plateau a).val.val - 1, by have := (plateau a).val.isLt; omega⟩ < τ ∧
      τ < S.b (plateau a).val) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p ∈ (S.sequence.source i).pts.image TrackD.toC, p ∉ H.batch.badCenters i →
      ∀ Q : Finset (RPoint d), Q ⊆ (S.sequence.target i).pts →
        (∀ q ∈ Q, TrackD.toC q ≠ p) →
        (∀ q ∈ Q, TrackD.toC q ∉ batchBadTargets (fun a => H.data (plateau a))
          (fun i => (S.sequence.target i).pts.image TrackD.toC) H.batch.bad i p) →
        ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q.card →
        ∃ h : ℕ, d - (plateau a).val.val ≤ h ∧ h ≤ d ∧
          ∃ Q' : Finset (RPoint d), Q' ⊆ Q ∧
            (ρ / (2 * (d + 1 : ℝ))) *
              (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q'.card ∧
            let L := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊;
            (h = d - (plateau a).val.val ∧
              c * ((H.data (plateau a)).degreeBudget i /
                profileDepthRate S (plateau a).val.val (kind a) i *
                Real.exp (-ε a * (H.data (plateau a)).s i)) * (L : ℝ)^h ≤
                  rowDirectionRank p Q L) ∨
            (d - (plateau a).val.val < h ∧ ∀ E : ℕ,
              c * (rowDirectionRank p Q' E : ℝ) * (L : ℝ)^h ≤
                (rowDirectionRank p Q L : ℝ) * ((E+h).choose h : ℝ)) := by
  classical
  obtain ⟨c, hc, hrank⟩ := direction_envelope_component_rank d
  refine ⟨c, hc, ?_⟩
  intro ρ hρ
  let δ : ℝ := ρ / (2 * (d + 1 : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let D := H.data (plateau a)
  have hfrom : DepthFromProfile S D := H.from_profile (plateau a)
  filter_upwards [dense_direction_envelope_group S H a τ hτ ρ hρ,
    H.batch.degree δ hδ, target_test_degree S τ] with i hgroup hdegree htest
  intro p hp htypical Q hQ hneq hsurvives hdense
  let L : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
  have hL : 1 ≤ L := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr
    (by simpa only [Nat.cast_one] using htest)
  obtain ⟨G, hGmass⟩ := hgroup p hp htypical Q hQ hneq hsurvives hdense
  have hparts := hrank p Q L hL G.components
    (fun W hW => (G.components_spec W hW).1) G.components_locus G.components_defined G.dimension
  let C := envelopeDimensionPart G.components G.dimension
  have hCirr : ∀ W ∈ C, W.IsIrreducible := by
    intro W hW
    exact (G.components_spec W (Finset.mem_filter.mp hW).1).1
  have hrowTargets : G.row.image TrackD.toC ⊆ D.targets i := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    rw [(hfrom.2.2.2 i).2.1]
    exact Finset.mem_image.mpr ⟨q, hQ (G.row_subset hq), rfl⟩
  let J : AffineFamily.Family d := G.row.image (fun q => D.owner i (TrackD.toC q))
  have hJsub : J ⊆ D.retained i (H.batch.bad a i) p := by
    intro Y hY
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
    exact G.owner_retained q hq
  have hJmass : δ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤
      D.submass i J := hGmass.trans (assigned_submass_of_real_subset D i G.row hrowTargets)
  have hrowDirs : rowDirections p G.row ⊆ (ProjectiveFamily.locus C).points := by
    apply assigned_row_directions_subset D i p G.row C hrowTargets
      (fun q hq => hneq q (G.row_subset hq))
    intro q hq
    exact ⟨G.choice (radialImage p (D.owner i (TrackD.toC q))),
      G.chosen_member q hq, G.chosen_contains q hq⟩
  refine ⟨G.dimension, G.dimension_ge, G.dimension_le, G.row, G.row_subset, hGmass, ?_⟩
  change (G.dimension = d - (plateau a).val.val ∧
    c * (D.degreeBudget i / profileDepthRate S (plateau a).val.val (kind a) i *
      Real.exp (-ε a * D.s i)) * (L : ℝ)^G.dimension ≤ rowDirectionRank p Q L) ∨
    (d - (plateau a).val.val < G.dimension ∧ ∀ E : ℕ,
      c * (rowDirectionRank p G.row E : ℝ) * (L : ℝ)^G.dimension ≤
        (rowDirectionRank p Q L : ℝ) * ((E+G.dimension).choose G.dimension : ℝ))
  by_cases heq : G.dimension = d - (plateau a).val.val
  · refine Or.inl ⟨heq, ?_⟩
    have hprojSub : TrackA.projectedFamily p J ⊆ C := by
      intro W hW
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hY
      rw [G.chosen_equal q hq ((G.owner_dimension q hq).trans heq.symm)]
      exact G.chosen_member q hq
    have hdegSub := projective_degree_subset (TrackA.projectedFamily p J) C hprojSub hCirr
    have hdegSubR : (ProjectiveFamily.degree (TrackA.projectedFamily p J) : ℝ) ≤
        (ProjectiveFamily.degree C : ℝ) := by exact_mod_cast hdegSub
    have hlow := hdegree a p hp htypical J hJsub hJmass
    have hpow : 0 ≤ (L : ℝ)^G.dimension := pow_nonneg (Nat.cast_nonneg _) _
    calc
      _ ≤ c * (ProjectiveFamily.degree (TrackA.projectedFamily p J) : ℝ) *
          (L : ℝ)^G.dimension :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hc.le) hpow
      _ ≤ c * (ProjectiveFamily.degree C : ℝ) * (L : ℝ)^G.dimension :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdegSubR hc.le) hpow
      _ ≤ (rowDirectionRank p Q L : ℝ) := hparts.1
  · refine Or.inr ⟨by have := G.dimension_ge; omega, ?_⟩
    intro E
    have hupper := hparts.2 G.row hrowDirs E
    have hpow : 0 ≤ (L : ℝ)^G.dimension := pow_nonneg (Nat.cast_nonneg _) _
    have hchoose : 0 ≤ ((E+G.dimension).choose G.dimension : ℝ) := Nat.cast_nonneg _
    calc
      c * (rowDirectionRank p G.row E : ℝ) * (L : ℝ)^G.dimension ≤
          c * ((ProjectiveFamily.degree C : ℝ) *
            ((E+G.dimension).choose G.dimension : ℝ)) * (L : ℝ)^G.dimension :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hc.le) hpow
      _ = (c * (ProjectiveFamily.degree C : ℝ) * (L : ℝ)^G.dimension) *
          ((E+G.dimension).choose G.dimension : ℝ) := by ring
      _ ≤ (rowDirectionRank p Q L : ℝ) * ((E+G.dimension).choose G.dimension : ℝ) :=
        mul_le_mul_of_nonneg_right hparts.1 hchoose
end
end DistinctDistances.SparseCones
end
