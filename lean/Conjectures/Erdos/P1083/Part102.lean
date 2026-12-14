import Mathlib
import Conjectures.Erdos.P1083.Part101

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackE.CommonProfiles
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
structure CommonPoolProfile {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) where
  s : ℕ → ℝ
  width : ∀ i, ∀ X ∈ T.sources i ∪ T.targets i, X.width = s i
  width_pos : ∀ i, 0 < s i
  width_grows : Tendsto s atTop atTop
  b : Fin d → ℝ
  limit : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
    ∀ X ∈ T.sources i ∪ T.targets i, ∀ a, |X.path.time a - b a| ≤ ρ
  good : ∀ θ : ℝ, 0 < θ → ∀ ξ : ℝ, 0 < ξ → ∀ K : ℝ, 1 ≤ K →
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      TrackD.PoolGood (regime.P i) θ ξ K ρ (T.sources i) (s i) b ∧
      TrackD.PoolGood (regime.P i) θ ξ K ρ (T.targets i) (s i) b
  sorted : Monotone b
  sum_zero : ∑ a, b a = 0
  balance : ∃ c : ℝ, 0 < c ∧
    b ⟨0, by have := regime.dimension_ge_three; omega⟩ ≤ -c ∧
    c ≤ b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩ ∧
    b ⟨0, by have := regime.dimension_ge_three; omega⟩ +
      b ⟨1, by have := regime.dimension_ge_three; omega⟩ ≤ -c
  source_size : Framework.ExpEquivalent (fun _ => Unit)
    (fun i _ => ((TrackD.poolPts (T.sources i)).card : ℝ)) (fun i _ => regime.N i) s
  target_size : Framework.ExpEquivalent (fun _ => Unit)
    (fun i _ => ((TrackD.poolPts (T.targets i)).card : ℝ)) (fun i _ => regime.N i) s
theorem selected_common_pool_profile {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F)
    (hwidth : ∀ i, ∃ s : ℝ, ∀ X ∈ T.sources i ∪ T.targets i, X.width = s) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      Nonempty (CommonPoolProfile (T.comp φ hφ)) := by
  choose s hwidth using hwidth
  choose X hX using fun i => (T.certificate i).targets_nonempty
  have hmem (i : ℕ) : X i ∈ T.sources i ∪ T.targets i :=
    Finset.mem_union_right _ (hX i)
  have hdata (i : ℕ) :
      TrackD.PieceGood (regime.P i) (selectionTolerance (T.precision i))
        (selectionTolerance (T.precision i)) (selectionScale (T.precision i)) (X i) ∧
      selectionScale (T.precision i) ≤ (X i).width :=
    (T.certificate i).good.pieces_good (X i)
      ((T.certificate i).targets_subset (hX i))
  have hspos (i : ℕ) : 0 < s i := by
    rw [← hwidth i (X i) (hmem i)]
    have hscale : 0 < selectionScale (T.precision i) := by
      unfold selectionScale
      positivity
    exact hscale.trans_le (hdata i).2
  have hngrows : Tendsto (fun i => (T.precision i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp T.precision_grows
  have hsgrows : Tendsto s atTop atTop := by
    apply Filter.tendsto_atTop_mono _ hngrows
    intro i
    have h := (hdata i).2
    rw [hwidth i (X i) (hmem i)] at h
    unfold selectionScale at h
    linarith
  have hbase (i : ℕ) : TrackD.PieceGood (regime.P i) 1 1 1 (X i) := by
    have hn : 0 ≤ (T.precision i : ℝ) := Nat.cast_nonneg _
    have htol : selectionTolerance (T.precision i) ≤ 1 := by
      unfold selectionTolerance
      apply (div_le_one₀ (by positivity)).mpr
      linarith
    have hscale : 1 ≤ selectionScale (T.precision i) := by
      unfold selectionScale
      linarith
    have hw : 0 ≤ (X i).width := by
      rw [hwidth i (X i) (hmem i)]
      exact (hspos i).le
    exact selection_piece_good_weaken _ _ hw htol htol hscale (hdata i).1
  have hbounded : ∀ᶠ i in atTop, ∀ a, -1 ≤ (X i).path.time a ∧
      (X i).path.time a ≤ 2 :=
    Eventually.of_forall fun i a => by
      have h := (hbase i).time_range a
      exact ⟨h.1, by linarith [h.2]⟩
  obtain ⟨φ, hφ, b, hlim⟩ := Framework.exists_profile_subsequence
    (fun i => (X i).path.time) (-1) 2 hbounded
  let T' := T.comp φ hφ
  let X' : ℕ → TrackD.Piece d := fun i => X (φ i)
  let s' : ℕ → ℝ := fun i => s (φ i)
  have hmem' (i : ℕ) : X' i ∈ T'.sources i ∪ T'.targets i := hmem (φ i)
  have hwidth' (i : ℕ) : ∀ Y ∈ T'.sources i ∪ T'.targets i, Y.width = s' i :=
    hwidth (φ i)
  have hspos' (i : ℕ) : 0 < s' i := hspos (φ i)
  have hlim' : Framework.ProfileConverges (fun i => (X' i).path.time) b := hlim
  obtain ⟨hsorted, hsum, hbalance⟩ := selected_piece_budget_limits T' X' hmem' b hlim'
  have hclose := selected_uniform_profile_limit T' X' hmem' b hlim'
  have htol' := selection_tolerance_tendsto_zero T'.precision T'.precision_grows
  have hgood : ∀ θ : ℝ, 0 < θ → ∀ ξ : ℝ, 0 < ξ → ∀ K : ℝ, 1 ≤ K →
      ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
        TrackD.PoolGood ((regime.comp φ hφ).P i) θ ξ K ρ (T'.sources i) (s' i) b ∧
        TrackD.PoolGood ((regime.comp φ hφ).P i) θ ξ K ρ (T'.targets i) (s' i) b := by
    intro θ hθ ξ hξ K hK ρ hρ
    filter_upwards [selected_piece_good_eventually T' θ hθ ξ hξ K hK,
      hclose ρ hρ, htol'.eventually (Iio_mem_nhds hθ)] with i hpieces hclosei hθi
    have one (pl : Finset (TrackD.Piece d))
        (hsub : pl ⊆ (T'.partition i).pieces)
        (hunion : pl ⊆ T'.sources i ∪ T'.targets i) :
        TrackD.PoolGood ((regime.comp φ hφ).P i) θ ξ K ρ pl (s' i) b := by
      have hpool := pool_good_of_partition ((regime.comp φ hφ).P i) (T'.partition i)
        ((F.comp φ hφ).delta i) (selectionTolerance (T'.precision i))
        (selectionTolerance (T'.precision i)) (selectionScale (T'.precision i))
        (selectionScale (T'.precision i)) ρ (s' i) b
        ((regime.comp φ hφ).N_pos i) (T'.certificate i).good pl hsub
        (fun Y hY => hwidth' i Y (hunion hY))
        (fun Y hY => hclosei Y (hunion hY))
      refine ⟨fun Y hY => hpieces Y (hunion hY), hpool.width,
        hpool.close, ?_, hpool.disjoint⟩
      exact hpool.count.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hθi.le (hspos' i).le))
    exact ⟨one (T'.sources i) (T'.certificate i).sources_subset
        (Finset.subset_union_left),
      one (T'.targets i) (T'.certificate i).targets_subset
        (Finset.subset_union_right)⟩
  obtain ⟨hsourceSize, htargetSize⟩ := selected_pool_mass_equivalent T' s' hspos' hwidth'
  refine ⟨φ, hφ, ⟨{
    s := s'
    width := hwidth'
    width_pos := hspos'
    width_grows := hsgrows.comp hφ.tendsto_atTop
    b := b
    limit := hclose
    good := hgood
    sorted := hsorted
    sum_zero := hsum
    balance := hbalance
    source_size := hsourceSize
    target_size := htargetSize }⟩⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CommonRank
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def commonLabelRank (i₀ : Fin d) (Γ : Finset (RPoint d × RPoint d)) (L : ℕ) : ℕ :=
  restrictionRank ((fun pq : RPoint d × RPoint d =>
    TrackD.labelPt i₀ (TrackD.toC pq.1) (TrackD.toC pq.2)) ''
      (Γ : Set (RPoint d × RPoint d))) L
def commonLastTime {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (M : CommonPoolProfile T) : ℝ :=
  M.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩
def commonRankTarget {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (M : CommonPoolProfile T) (i : ℕ) (τ : ℝ) : ℝ :=
  (TrackD.sigma (regime.B i) (M.s i) M.b τ)^2 *
    min 1 (TrackD.testDeg (regime.B i) (M.s i) τ /
      (TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨0, by have := regime.dimension_ge_three; omega⟩ *
       TrackD.cutScale (regime.B i) (M.s i) M.b
        ⟨1, by have := regime.dimension_ge_three; omega⟩))
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionPropagationInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def profileDirectionRankTarget (S : LimitingSeparatedProfile regime) (i : ℕ) (b : ℝ) : ℝ :=
  TrackD.sigma (regime.B i) (S.sequence.target i).width S.b b *
    TrackD.testDeg (regime.B i) (S.sequence.target i).width b / regime.A i
def StrictPlateauEligible (S : LimitingSeparatedProfile regime) (u : ProfilePlateau S) : Prop :=
  u.val.val + 1 < d ∨ Tendsto (fun i => (S.sequence.target i).width /
    (S.sequence.source i).width) atTop (𝓝 0)
def profileRateEndpointLog (S : LimitingSeparatedProfile regime) (u : ProfilePlateau S)
    (kind : DepthRateKind) : ℝ :=
  match kind with
  | .first => S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ + S.b u.val
  | .narrow => -∑ t ∈ (Finset.univ : Finset (Fin d)).filter
      (fun t => u.val.val < t.val), S.b t
  | .wide => S.b u.val - 2
theorem target_initial_plateau_margin (S : LimitingSeparatedProfile regime) (τ : ℝ)
    (hτ : τ < S.b ⟨0, by have := regime.dimension_ge_three; omega⟩) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ i in atTop,
      TrackD.OnPlateau (S.sequence.target i).path.time 0 ξ τ := by
  have hd3 := regime.dimension_ge_three
  let b0 : ℝ := S.b ⟨0, by omega⟩
  have hb0_eq : b0 = S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ := rfl
  have hτ' : τ < b0 := by rw [hb0_eq]; exact hτ
  refine ⟨(b0 - τ) / 2, by linarith, ?_⟩
  have hgap : ∀ t : Fin d, τ + (b0 - τ) / 2 < S.b t := by
    intro t
    have h0le : (⟨0, by omega⟩ : Fin d) ≤ t := Fin.le_def.mpr (Nat.zero_le _)
    have hle : b0 ≤ S.b t := S.sorted h0le
    linarith
  have hev : ∀ t : Fin d, ∀ᶠ i in atTop,
      τ + (b0 - τ) / 2 ≤ (S.sequence.target i).path.time t := by
    intro t
    exact Filter.Tendsto.eventually_const_le (hgap t) (S.target_limit t)
  have hall : ∀ᶠ i in atTop, ∀ t ∈ (Finset.univ : Finset (Fin d)),
      τ + (b0 - τ) / 2 ≤ (S.sequence.target i).path.time t :=
    Framework.eventually_finite _ _ (fun t _ => hev t)
  filter_upwards [hall] with i hi
  intro t
  constructor
  · intro hlt
    omega
  · intro _
    have h := hi t (Finset.mem_univ _)
    linarith [h]
theorem nonzero_direction_pullback {L : ℕ} (p : Point d) (f : Poly d)
    (hf : f.IsHomogeneous L) (hfnz : f ≠ 0) :
    ∃ g : Poly d, g.totalDegree ≤ L ∧ g ≠ 0 ∧
      ∀ x : Point d, MvPolynomial.eval x g = MvPolynomial.eval (x - p) f := by
  obtain ⟨g, hg_deg, _, hg_eval⟩ :=
    Request.bounded_radial_pullback p AffineVariety.whole f hf
  refine ⟨g, hg_deg, ?_, hg_eval⟩
  intro hg0
  have hvanish : ∀ y : Point d, MvPolynomial.eval y f = 0 := by
    intro y
    have hx := hg_eval (y + p)
    have hsub : (y + p) - p = y := by simp
    rw [hsub] at hx
    have hzero : MvPolynomial.eval (y + p) g = 0 := by
      rw [hg0]
      simp
    rw [hzero] at hx
    exact hx.symm
  have hfone : f = 0 := hf.eq_zero_of_forall_eval_eq_zero hvanish
  exact hfnz hfone
theorem row_direction_rank_full (hd : 1 ≤ d) (p : Point d)
    (Q : Finset (RPoint d)) (L : ℕ)
    (hzero : ∀ f : Poly d, f.IsHomogeneous L →
      f ∈ (rowDirectionEnvelope p Q L).ideal → f = 0) :
    rowDirectionRank p Q L = (L + (d - 1)).choose (d - 1) := by
  classical
  let V := rowDirectionEnvelope p Q L
  have hEnv : V.hilbert L = rowDirectionRank p Q L :=
    row_direction_rank_envelope p Q L
  rw [← hEnv]
  have hBot : Module.finrank ℂ
      (OAI.PiExponentJets.W64.quotientSection (⊥ : Ideal (Poly d)) L) =
      (L + (d - 1)).choose (d - 1) := by
    have h1 := OAI.PiExponentJets.W64.quotientSection_bot_finrank_multichoose
      (σ := Fin d) (k := ℂ) L
    rw [Fintype.card_fin] at h1
    rw [Nat.multichoose_eq] at h1
    have hadd : d + L - 1 = L + (d - 1) := by omega
    rw [hadd] at h1
    have hsymm : (L + (d - 1)).choose L = (L + (d - 1)).choose (d - 1) :=
      Nat.choose_symm_add
    rw [hsymm] at h1
    exact h1
  let I := V.ideal
  have hIJ : (⊥ : Ideal (Poly d)) ≤ I := bot_le
  let φ := OAI.PiExponentJets.W64.quotientSectionFactor
    (⊥ : Ideal (Poly d)) I hIJ L
  have hsurj : Function.Surjective φ :=
    OAI.PiExponentJets.W64.quotientSectionFactor_surjective _ _ hIJ L
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro x hx
    have hxv : φ x = 0 := LinearMap.mem_ker.mp hx
    have hval : (Ideal.Quotient.factorₐ ℂ hIJ) x.1 = 0 := congrArg Subtype.val hxv
    obtain ⟨q, hq, hqx⟩ := Submodule.mem_map.mp x.2
    have hqx' : (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (Poly d))).toLinearMap q = x.1 := hqx
    have hmem : q ∈ I := by
      have h0 : (Ideal.Quotient.factorₐ ℂ hIJ)
          ((Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (Poly d))).toLinearMap q) = 0 := by
        rw [hqx']
        exact hval
      have hmk : (Ideal.Quotient.mkₐ ℂ I) q = 0 := by
        have h1 : ((Ideal.Quotient.factorₐ ℂ hIJ).comp
          (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (Poly d)))) q = 0 := by
          rw [AlgHom.comp_apply]
          exact h0
        rw [Ideal.Quotient.factorₐ_comp_mk] at h1
        exact h1
      have : Ideal.Quotient.mk I q = 0 := by
        simpa only [Ideal.Quotient.mkₐ_eq_mk] using hmk
      exact Ideal.Quotient.eq_zero_iff_mem.mp this
    have hhom : q.IsHomogeneous L := (MvPolynomial.mem_homogeneousSubmodule L q).mp hq
    have hq0 : q = 0 := hzero q hhom hmem
    have hx1 : x.1 = 0 := by
      rw [← hqx']
      rw [hq0]
      simp
    exact Subtype.ext hx1
  let e := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hfin : Module.finrank ℂ
      (OAI.PiExponentJets.W64.quotientSection I L) =
      Module.finrank ℂ
        (OAI.PiExponentJets.W64.quotientSection (⊥ : Ideal (Poly d)) L) :=
    e.finrank_eq.symm
  have hV : V.hilbert L = Module.finrank ℂ
      (OAI.PiExponentJets.W64.quotientSection I L) := rfl
  rw [hV, hfin]
  exact hBot
theorem initial_profile_rank_margin (S : LimitingSeparatedProfile regime) (τ : ℝ)
    (hτ : τ < S.b ⟨0, by have := regime.dimension_ge_three; omega⟩) :
    ∀ᶠ i in atTop,
      profileDirectionRankTarget S i τ * Real.exp ((-τ) * (S.sequence.target i).width) ≤
        ( (⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
          (S.sequence.target i).width τ⌋₊ + (d - 1)).choose (d - 1) : ℝ) := by
  classical
  have hd3 := regime.dimension_ge_three
  have hd1 : 1 ≤ d := by omega
  let b0 : ℝ := S.b ⟨0, by omega⟩
  have hb0_eq : b0 = S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ := rfl
  have hτ' : τ < b0 := by rw [hb0_eq]; exact hτ
  obtain ⟨c, hcpos, hb0_le, _, _⟩ := S.balance
  have hb0_neg : b0 < 0 := by linarith
  have hτ_neg : τ < 0 := lt_trans hτ' hb0_neg
  have hξpos : 0 < (b0 - τ) / 2 := by linarith
  have hplat : TrackD.OnPlateau S.b 0 ((b0 - τ) / 2) τ := by
    intro t
    constructor
    · intro hlt
      omega
    · intro _
      have h0le : (⟨0, by omega⟩ : Fin d) ≤ t := Fin.le_def.mpr (Nat.zero_le _)
      have hle : b0 ≤ S.b t := S.sorted h0le
      linarith
  have hwidth_grows := S.sequence.target_grows
  have hτw_bot : Tendsto (fun i => τ * (S.sequence.target i).width) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg hτ_neg).mpr hwidth_grows
  have hexp_tend : Tendsto (fun i => Real.exp (τ * (S.sequence.target i).width))
      atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hτw_bot
  have hfact_pos : 0 < ((Nat.factorial (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hCpos : 0 < 1 / ((Nat.factorial (d - 1) : ℕ) : ℝ) :=
    one_div_pos.mpr hfact_pos
  have hexp_ev : ∀ᶠ i in atTop,
      Real.exp (τ * (S.sequence.target i).width) ≤
        1 / ((Nat.factorial (d - 1) : ℕ) : ℝ) := by
    have hmem : Set.Iio (1 / ((Nat.factorial (d - 1) : ℕ) : ℝ)) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds hCpos
    filter_upwards [hexp_tend.eventually hmem] with i hi
    exact le_of_lt hi
  filter_upwards [hexp_ev] with i hi
  let B := regime.B i
  let w := (S.sequence.target i).width
  let T := TrackD.testDeg B w τ
  have hBpos : 0 < B := regime.B_pos i
  have hBnonneg : 0 ≤ B := le_of_lt hBpos
  have hwpos : 0 < w := (S.sequence.width_pos i).2
  have hwnonneg : 0 ≤ w := le_of_lt hwpos
  have hBne : B ≠ 0 := ne_of_gt hBpos
  have hTpos : 0 < T := TrackD.RankCore.testDeg_pos hBpos w τ
  have hTnonneg : 0 ≤ T := le_of_lt hTpos
  have hBeq : B = TrackD.cfgB (regime.P i) := rfl
  have hTdef : T = B * Real.exp (τ * w) := rfl
  have hA : regime.A i = B ^ 2 := regime.A_eq_B_sq i
  have hsigma : TrackD.sigma B w S.b τ = T ^ d :=
    TrackD.RankCore.plateau_zero_sigma B w τ hBnonneg hwnonneg S.b
      ((b0 - τ) / 2) (le_of_lt hξpos) hplat
  have htarget : profileDirectionRankTarget S i τ = T ^ d * T / regime.A i := by
    unfold profileDirectionRankTarget
    rw [hsigma]
  have hLHS_eq : profileDirectionRankTarget S i τ * Real.exp ((-τ) * w) =
      T ^ (d - 1) * Real.exp (τ * w) := by
    have hB2ne : B ^ 2 ≠ 0 := pow_ne_zero 2 hBne
    have hadd : (d - 1) + 2 = d + 1 := by omega
    have hpow_eq : T ^ d * T = T ^ (d - 1) * T ^ 2 := by
      calc T ^ d * T = T ^ (d + 1) := (pow_succ T d).symm
        _ = T ^ ((d - 1) + 2) := by rw [hadd]
        _ = T ^ (d - 1) * T ^ 2 := pow_add T (d - 1) 2
    have hT2 : T ^ 2 / B ^ 2 * Real.exp ((-τ) * w) = Real.exp (τ * w) := by
      rw [hTdef, mul_pow]
      have hcancel : (B ^ 2 * (Real.exp (τ * w)) ^ 2) / B ^ 2 =
          (Real.exp (τ * w)) ^ 2 := by field_simp
      rw [hcancel]
      rw [pow_two]
      have h1 : Real.exp (τ * w) * Real.exp (τ * w) * Real.exp ((-τ) * w) =
          Real.exp (τ * w) * (Real.exp (τ * w) * Real.exp ((-τ) * w)) := by ring
      rw [h1]
      have h2 : Real.exp (τ * w) * Real.exp ((-τ) * w) = 1 := by
        rw [← Real.exp_add]
        have heq : τ * w + (-τ) * w = 0 := by ring
        rw [heq, Real.exp_zero]
      rw [h2, mul_one]
    calc profileDirectionRankTarget S i τ * Real.exp ((-τ) * w)
        = (T ^ d * T / B ^ 2) * Real.exp ((-τ) * w) := by
          rw [htarget, hA]
      _ = (T ^ d * T * Real.exp ((-τ) * w)) / B ^ 2 := by
          rw [div_mul_eq_mul_div]
      _ = ((T ^ (d - 1) * T ^ 2) * Real.exp ((-τ) * w)) / B ^ 2 := by
          rw [hpow_eq]
      _ = T ^ (d - 1) * ((T ^ 2 * Real.exp ((-τ) * w)) / B ^ 2) := by
          rw [mul_assoc, mul_div_assoc]
      _ = T ^ (d - 1) * (T ^ 2 / B ^ 2 * Real.exp ((-τ) * w)) := by
          rw [← div_mul_eq_mul_div]
      _ = T ^ (d - 1) * Real.exp (τ * w) := by rw [hT2]
  rw [hLHS_eq]
  let F := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) w τ⌋₊
  have hFeq : F = ⌊T⌋₊ := rfl
  have hTle : T ≤ (F : ℝ) + 1 := by
    rw [hFeq]
    exact le_of_lt (Nat.lt_floor_add_one T)
  have hpow_le : T ^ (d - 1) ≤ ((F : ℝ) + 1) ^ (d - 1) :=
    pow_le_pow_left₀ hTnonneg hTle _
  have hchoose_ge : ((F : ℝ) + 1) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ) ≤
      ((F + (d - 1)).choose (d - 1) : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) (d - 1) (F + (d - 1))
    have heq : F + (d - 1) + 1 - (d - 1) = F + 1 := by omega
    rw [heq] at h
    have hcast : ((F + 1 : ℕ) : ℝ) = (F : ℝ) + 1 := by
      simp [Nat.cast_add, Nat.cast_one]
    rw [hcast] at h
    exact h
  have hTpow_nonneg : 0 ≤ T ^ (d - 1) := pow_nonneg hTnonneg _
  have h1 : T ^ (d - 1) * Real.exp (τ * w) ≤
      T ^ (d - 1) * (1 / ((Nat.factorial (d - 1) : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hi hTpow_nonneg
  have h2 : T ^ (d - 1) * (1 / ((Nat.factorial (d - 1) : ℕ) : ℝ)) =
      T ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ) := by
    rw [mul_one_div]
  have h3 : T ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ) ≤
      ((F : ℝ) + 1) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hpow_le (le_of_lt hfact_pos)
  calc T ^ (d - 1) * Real.exp (τ * w)
      ≤ T ^ (d - 1) * (1 / ((Nat.factorial (d - 1) : ℕ) : ℝ)) := h1
    _ = T ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ) := h2
    _ ≤ ((F : ℝ) + 1) ^ (d - 1) / ((Nat.factorial (d - 1) : ℕ) : ℝ) := h3
    _ ≤ ((F + (d - 1)).choose (d - 1) : ℝ) := hchoose_ge
theorem same_dimension_floor_growth (d h : ℕ) (hh : h ≤ d)
    (c U V x : ℝ) (hc : 0 ≤ c) (hU : 0 ≤ U) (hx : 1 ≤ x)
    (hbound : c * U * (⌊x⌋₊ : ℝ)^h ≤ V) :
    (c / (4 : ℝ)^d) * U * x^h ≤ V := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hfloor1 : 1 ≤ ⌊x⌋₊ := by
    have h := Nat.floor_mono hx
    simpa using h
  have hfloorR1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloor1
  have hFnonneg : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx_le : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
  have hpow : x ^ h ≤ (2 * (⌊x⌋₊ : ℝ)) ^ h := pow_le_pow_left₀ hx0 hx_le h
  have h2pow : (2 * (⌊x⌋₊ : ℝ)) ^ h = (2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h := mul_pow _ _ _
  have h2h_le : (2 : ℝ) ^ h ≤ (4 : ℝ) ^ d := by
    calc (2 : ℝ) ^ h ≤ (4 : ℝ) ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
      _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hh
  have h4pos : 0 < (4 : ℝ) ^ d := by positivity
  have hCU : 0 ≤ c * U := mul_nonneg hc hU
  have hCUF : 0 ≤ c * U * (⌊x⌋₊ : ℝ) ^ h :=
    mul_nonneg hCU (pow_nonneg hFnonneg _)
  have hVnonneg : 0 ≤ V := le_trans hCUF hbound
  have hcoeff_nonneg : 0 ≤ (c / (4 : ℝ) ^ d) * U := by
    apply mul_nonneg
    · exact div_nonneg hc (le_of_lt h4pos)
    · exact hU
  have hstep : (c / (4 : ℝ) ^ d) * U * x ^ h ≤
      (c / (4 : ℝ) ^ d) * U * ((2 * (⌊x⌋₊ : ℝ)) ^ h) :=
    mul_le_mul_of_nonneg_left hpow hcoeff_nonneg
  rw [h2pow] at hstep
  have heq : (c / (4 : ℝ) ^ d) * U * ((2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h) =
      (c * U * (⌊x⌋₊ : ℝ) ^ h) * ((2 : ℝ) ^ h / (4 : ℝ) ^ d) := by ring
  rw [heq] at hstep
  have hfrac_nonneg : 0 ≤ (2 : ℝ) ^ h / (4 : ℝ) ^ d :=
    div_nonneg (pow_nonneg (by norm_num) _) (le_of_lt h4pos)
  have hfrac_le_one : (2 : ℝ) ^ h / (4 : ℝ) ^ d ≤ 1 :=
    (div_le_one h4pos).mpr h2h_le
  have hmid : (c * U * (⌊x⌋₊ : ℝ) ^ h) * ((2 : ℝ) ^ h / (4 : ℝ) ^ d) ≤
      V * ((2 : ℝ) ^ h / (4 : ℝ) ^ d) :=
    mul_le_mul_of_nonneg_right hbound hfrac_nonneg
  have hfinal : V * ((2 : ℝ) ^ h / (4 : ℝ) ^ d) ≤ V := by
    calc V * ((2 : ℝ) ^ h / (4 : ℝ) ^ d) ≤ V * 1 :=
          mul_le_mul_of_nonneg_left hfrac_le_one hVnonneg
      _ = V := mul_one _
  exact le_trans (le_trans hstep hmid) hfinal
theorem borrowed_floor_growth (d h : ℕ) (hh : h ≤ d)
    (c U V x y : ℝ) (hc : 0 ≤ c) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hbound : c * U * (⌊x⌋₊ : ℝ)^h ≤ V * ((⌊y⌋₊ + h).choose h : ℝ)) :
    (c / (4 : ℝ)^d) * U * (x / y)^h ≤ V := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hy0 : 0 ≤ y := le_trans (by norm_num) hy
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy
  have hfloorX1 : 1 ≤ ⌊x⌋₊ := by
    have h := Nat.floor_mono hx
    simpa using h
  have hfloorY1 : 1 ≤ ⌊y⌋₊ := by
    have h := Nat.floor_mono hy
    simpa using h
  have hFXnonneg : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  have hFYnonneg : 0 ≤ (⌊y⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfloorX_R1 : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloorX1
  have hfloorY_R1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hfloorY1
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hYle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hx_le : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
  have hYadd_le : (⌊y⌋₊ : ℝ) + 1 ≤ 2 * y := by linarith
  have hpowX : x ^ h ≤ (2 * (⌊x⌋₊ : ℝ)) ^ h := pow_le_pow_left₀ hx0 hx_le h
  have h2powX : (2 * (⌊x⌋₊ : ℝ)) ^ h = (2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h := mul_pow _ _ _
  have hchoose_nat : (⌊y⌋₊ + h).choose h ≤ (⌊y⌋₊ + 1) ^ h :=
    Nat.choose_add_le_add_one_pow _ _
  have hchooseR : ((⌊y⌋₊ + h).choose h : ℝ) ≤ ((⌊y⌋₊ + 1 : ℕ) : ℝ) ^ h := by
    exact_mod_cast hchoose_nat
  have hcast_add : ((⌊y⌋₊ + 1 : ℕ) : ℝ) = (⌊y⌋₊ : ℝ) + 1 := by
    simp [Nat.cast_add, Nat.cast_one]
  rw [hcast_add] at hchooseR
  have hpowY : ((⌊y⌋₊ : ℝ) + 1) ^ h ≤ (2 * y) ^ h := by
    apply pow_le_pow_left₀ _ hYadd_le h
    linarith
  have h2powY : (2 * y) ^ h = (2 : ℝ) ^ h * y ^ h := mul_pow _ _ _
  rw [h2powY] at hpowY
  have hchoose_le : ((⌊y⌋₊ + h).choose h : ℝ) ≤ (2 : ℝ) ^ h * y ^ h :=
    le_trans hchooseR hpowY
  have h4pos : 0 < (4 : ℝ) ^ d := by positivity
  have h2h_nonneg : 0 ≤ (2 : ℝ) ^ h := pow_nonneg (by norm_num) _
  have hyh_nonneg : 0 ≤ y ^ h := pow_nonneg hy0 _
  have h2h_le_4d : (2 : ℝ) ^ h ≤ (4 : ℝ) ^ d := by
    calc (2 : ℝ) ^ h ≤ (4 : ℝ) ^ h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
      _ ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hh
  have h4h_le_4d : (4 : ℝ) ^ h ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hh
  have hCU_nonneg : 0 ≤ c * U := mul_nonneg hc hU
  have hXstep : c * U * x ^ h ≤ c * U * ((2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h) := by
    have hle : x ^ h ≤ (2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h := by
      calc x ^ h ≤ (2 * (⌊x⌋₊ : ℝ)) ^ h := hpowX
        _ = (2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h := h2powX
    exact mul_le_mul_of_nonneg_left hle hCU_nonneg
  have hXeq : c * U * ((2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h) =
      (c * U * (⌊x⌋₊ : ℝ) ^ h) * (2 : ℝ) ^ h := by ring
  have hbound_mul : (c * U * (⌊x⌋₊ : ℝ) ^ h) * (2 : ℝ) ^ h ≤
      (V * ((⌊y⌋₊ + h).choose h : ℝ)) * (2 : ℝ) ^ h :=
    mul_le_mul_of_nonneg_right hbound h2h_nonneg
  have hchoose_mul : (V * ((⌊y⌋₊ + h).choose h : ℝ)) * (2 : ℝ) ^ h ≤
      V * ((4 : ℝ) ^ d * y ^ h) := by
    have h1 : V * ((⌊y⌋₊ + h).choose h : ℝ) * (2 : ℝ) ^ h ≤
        V * ((2 : ℝ) ^ h * y ^ h) * (2 : ℝ) ^ h := by
      apply mul_le_mul_of_nonneg_right _ h2h_nonneg
      exact mul_le_mul_of_nonneg_left hchoose_le hV
    have h2 : V * ((2 : ℝ) ^ h * y ^ h) * (2 : ℝ) ^ h =
        V * (((2 : ℝ) ^ h * (2 : ℝ) ^ h) * y ^ h) := by ring
    have h3 : (2 : ℝ) ^ h * (2 : ℝ) ^ h = (4 : ℝ) ^ h := by
      rw [← mul_pow]
      norm_num
    have h4 : V * (((2 : ℝ) ^ h * (2 : ℝ) ^ h) * y ^ h) ≤ V * ((4 : ℝ) ^ d * y ^ h) := by
      apply mul_le_mul_of_nonneg_left _ hV
      apply mul_le_mul_of_nonneg_right _ hyh_nonneg
      calc (2 : ℝ) ^ h * (2 : ℝ) ^ h = (4 : ℝ) ^ h := h3
        _ ≤ (4 : ℝ) ^ d := h4h_le_4d
    calc V * ((⌊y⌋₊ + h).choose h : ℝ) * (2 : ℝ) ^ h
        ≤ V * ((2 : ℝ) ^ h * y ^ h) * (2 : ℝ) ^ h := h1
      _ = V * (((2 : ℝ) ^ h * (2 : ℝ) ^ h) * y ^ h) := h2
      _ ≤ V * ((4 : ℝ) ^ d * y ^ h) := h4
  have hmain : c * U * x ^ h ≤ V * ((4 : ℝ) ^ d * y ^ h) := by
    calc c * U * x ^ h ≤ c * U * ((2 : ℝ) ^ h * (⌊x⌋₊ : ℝ) ^ h) := hXstep
      _ = (c * U * (⌊x⌋₊ : ℝ) ^ h) * (2 : ℝ) ^ h := hXeq
      _ ≤ (V * ((⌊y⌋₊ + h).choose h : ℝ)) * (2 : ℝ) ^ h := hbound_mul
      _ ≤ V * ((4 : ℝ) ^ d * y ^ h) := hchoose_mul
  have hyh_pos : 0 < y ^ h := pow_pos hypos h
  have hdenom_pos : 0 < (4 : ℝ) ^ d * y ^ h := mul_pos h4pos hyh_pos
  have heq : (c / (4 : ℝ) ^ d) * U * (x / y) ^ h =
      (c * U * x ^ h) / ((4 : ℝ) ^ d * y ^ h) := by
    rw [div_pow]
    field_simp
  rw [heq]
  exact (div_le_iff₀ hdenom_pos).mpr hmain
theorem limiting_profile_time_upper (S : LimitingSeparatedProfile regime) :
    ∀ t : Fin d, S.b t ≤ 1 := by
  intro t
  have hlim := S.target_limit t
  have hle_all : ∀ ε : ℝ, 0 < ε → S.b t ≤ 1 + ε := by
    intro ε hε
    have hev : ∀ᶠ i in atTop,
        (S.sequence.target i).path.time t ≤ 1 + ε := by
      filter_upwards [S.sequence.good ε hε 1 (by norm_num) 1 le_rfl] with i hi
      have hrange := hi.2.time_range t
      linarith [hrange.2]
    exact le_of_tendsto hlim hev
  by_contra hcon
  have hlt : 1 < S.b t := lt_of_not_ge hcon
  have hpos : 0 < (S.b t - 1) / 2 := by linarith
  have hle := hle_all ((S.b t - 1) / 2) hpos
  linarith
theorem positive_later_profile_sum (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (hpos : 0 < S.b u.val) (hfinal : u.val.val + 1 < d) :
    0 < ∑ t ∈ (Finset.univ : Finset (Fin d)).filter
      (fun t => u.val.val < t.val), S.b t := by
  classical
  let s : Finset (Fin d) :=
    (Finset.univ : Finset (Fin d)).filter (fun t => u.val.val < t.val)
  have hwit : (⟨u.val.val + 1, hfinal⟩ : Fin d) ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.lt_succ_self _
  have hne : s.Nonempty := ⟨_, hwit⟩
  apply Finset.sum_pos _ hne
  intro t ht
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have hle : u.val ≤ t := Fin.le_def.mpr (Nat.le_of_lt ht)
  have hmono := S.sorted hle
  linarith
theorem profile_rate_endpoint_identity (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (kind : DepthRateKind) (i : ℕ) :
    profileDepthRate S u.val.val kind i *
      TrackD.testDeg (regime.B i) (S.sequence.target i).width (S.b u.val) / regime.A i =
      Real.exp (profileRateEndpointLog S u kind * (S.sequence.target i).width) := by
  classical
  cases u with
  | mk j hj =>
    have hA : regime.A i = (regime.B i) ^ 2 := regime.A_eq_B_sq i
    have hBne : regime.B i ≠ 0 := ne_of_gt (regime.B_pos i)
    cases kind with
    | first =>
      simp only [profileDepthRate, profileRateEndpointLog]
      unfold TrackD.testDeg
      rw [hA]
      have hexp : Real.exp (S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ *
          (S.sequence.target i).width) *
          Real.exp (S.b j * (S.sequence.target i).width) =
          Real.exp ((S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ + S.b j) *
            (S.sequence.target i).width) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc regime.B i * Real.exp (S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ *
              (S.sequence.target i).width) *
              (regime.B i * Real.exp (S.b j * (S.sequence.target i).width)) /
              (regime.B i) ^ 2
          = Real.exp (S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ *
              (S.sequence.target i).width) *
            Real.exp (S.b j * (S.sequence.target i).width) := by
            field_simp
        _ = _ := hexp
    | narrow =>
      simp only [profileDepthRate, profileRateEndpointLog]
      unfold TrackD.testDeg
      rw [hA]
      have hsum : ∑ t ∈ (Finset.univ : Finset (Fin d)).filter
            (fun t => j.val ≤ t.val), S.b t =
          S.b j + ∑ t ∈ (Finset.univ : Finset (Fin d)).filter
            (fun t => j.val < t.val), S.b t := by
        have hset : (Finset.univ : Finset (Fin d)).filter
              (fun t => j.val ≤ t.val) =
            insert j ((Finset.univ : Finset (Fin d)).filter
              (fun t => j.val < t.val)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert]
          constructor
          · intro hle
            by_cases heq : t.val = j.val
            · left
              exact Fin.ext heq
            · right
              omega
          · rintro (rfl | hlt)
            · omega
            · omega
        have hnotmem : j ∉ (Finset.univ : Finset (Fin d)).filter
            (fun t => j.val < t.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hset, Finset.sum_insert hnotmem]
      have hexp : Real.exp (-(S.sequence.target i).width * ∑ t ∈
              (Finset.univ : Finset (Fin d)).filter
              (fun t => j.val ≤ t.val), S.b t) *
          Real.exp (S.b j * (S.sequence.target i).width) =
          Real.exp ((-∑ t ∈ (Finset.univ : Finset (Fin d)).filter
              (fun t => j.val < t.val), S.b t) *
            (S.sequence.target i).width) := by
        rw [← Real.exp_add]
        congr 1
        rw [hsum]
        ring
      calc regime.B i * Real.exp (-(S.sequence.target i).width * ∑ t ∈
                (Finset.univ : Finset (Fin d)).filter
                (fun t => j.val ≤ t.val), S.b t) *
              (regime.B i * Real.exp (S.b j * (S.sequence.target i).width)) /
              (regime.B i) ^ 2
          = Real.exp (-(S.sequence.target i).width * ∑ t ∈
                (Finset.univ : Finset (Fin d)).filter
                (fun t => j.val ≤ t.val), S.b t) *
            Real.exp (S.b j * (S.sequence.target i).width) := by
            field_simp
        _ = _ := hexp
    | wide =>
      simp only [profileDepthRate, profileRateEndpointLog]
      unfold TrackD.testDeg
      rw [hA]
      have hexp : Real.exp (-2 * (S.sequence.target i).width) *
          Real.exp (S.b j * (S.sequence.target i).width) =
          Real.exp ((S.b j - 2) * (S.sequence.target i).width) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc regime.B i * Real.exp (-2 * (S.sequence.target i).width) *
              (regime.B i * Real.exp (S.b j * (S.sequence.target i).width)) /
              (regime.B i) ^ 2
          = Real.exp (-2 * (S.sequence.target i).width) *
            Real.exp (S.b j * (S.sequence.target i).width) := by
            field_simp
        _ = _ := hexp
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionInitialRank
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem initial_direction_rank_full (S : LimitingSeparatedProfile regime) (τ : ℝ)
    (hτ : τ < S.b ⟨0, by have := regime.dimension_ge_three; omega⟩) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
      ∀ p : Point d, ∀ Q : Finset (RPoint d), Q ⊆ (S.sequence.target i).pts →
        (∀ q ∈ Q, TrackD.toC q ≠ p) →
        ρ * ((S.sequence.target i).pts.card : ℝ) ≤ Q.card →
        rowDirectionRank p Q
          ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊ =
            (⌊TrackD.testDeg (TrackD.cfgB (regime.P i))
              (S.sequence.target i).width τ⌋₊ + (d - 1)).choose (d - 1) := by
  classical
  obtain ⟨ξ, hξ, hplateau⟩ := target_initial_plateau_margin S τ hτ
  intro ρ hρ
  have hhalf : 0 < ρ / 2 := by positivity
  filter_upwards [S.sequence.good (ρ / 2) hhalf ξ hξ 1 le_rfl,
    hplateau, target_test_degree S τ] with i hgood hplateaui htest
  intro p Q hQ hneq hdense
  let L : ℕ := ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
  apply row_direction_rank_full (by have := regime.dimension_ge_three; omega) p Q L
  intro f hf hfV
  by_contra hfnz
  obtain ⟨g, hgdeg, hgnz, hgeval⟩ := nonzero_direction_pullback p f hf hfnz
  have henvspec := (Bridges.projective_envelope d (rowDirections p Q) L).choose_spec
  have hfzero := (henvspec.2.1 f hf).mp hfV
  have hvanish : ∀ q ∈ Q, MvPolynomial.eval (TrackD.toC q - p) f = 0 := by
    intro q hq
    apply hfzero (TrackD.toC q - p)
    refine ⟨sub_ne_zero.mpr (hneq q hq), ?_⟩
    exact ⟨q, hq, hneq q hq, rfl⟩
  have hdegree : (g.totalDegree : ℝ) ≤
      1 * TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ := by
    have hg : (g.totalDegree : ℝ) ≤ (L : ℝ) := by exact_mod_cast hgdeg
    have hfloor : (L : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width τ := Nat.floor_le (by linarith)
    simpa only [one_mul] using hg.trans hfloor
  have hcapture := hgood.2.noCapture 0 (by have := regime.dimension_ge_three; omega)
    τ hplateaui htest g hdegree
  have hsub : Q ⊆ (S.sequence.target i).path.captured 0 (S.sequence.target i).pts g := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨hQ hq, ?_, ?_⟩
    · rw [hgeval]
      exact hvanish q hq
    · intro Z hZ
      rw [initial_carrier_ideal _ Z hZ.1]
      simpa only [Ideal.mem_bot] using hgnz
  have hcard : (Q.card : ℝ) ≤
      (((S.sequence.target i).path.captured 0 (S.sequence.target i).pts g).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hN : 0 < TrackD.cfgN (regime.P i) := by
    simpa only [TrackD.cfgN, Regime.N] using regime.N_pos i
  have hmass : 0 < ((S.sequence.target i).pts.card : ℝ) :=
    (mul_pos hN (Real.exp_pos _)).trans_le (S.sequence.base_good i).2.size
  have hpos := mul_pos hρ hmass
  have hbound := hcard.trans hcapture
  nlinarith
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.DirectionGrowth
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem dense_direction_rank_power_variant {α : Type*} [Fintype α]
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
            let x := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ;
            (h = d - (plateau a).val.val ∧
              c * ((H.data (plateau a)).degreeBudget i /
                profileDepthRate S (plateau a).val.val (kind a) i *
                Real.exp (-ε a * (H.data (plateau a)).s i)) * x^h ≤
                  rowDirectionRank p Q ⌊x⌋₊) ∨
            (d - (plateau a).val.val < h ∧ ∀ t : ℝ,
              let y := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width t;
              1 ≤ y → c * (rowDirectionRank p Q' ⌊y⌋₊ : ℝ) * (x / y)^h ≤
                rowDirectionRank p Q ⌊x⌋₊) := by
  classical
  obtain ⟨c, hc, hAlt⟩ := dense_direction_envelope_rank_variant S H a τ hτ
  have hden : 0 < (4 : ℝ)^d := by positivity
  refine ⟨c / (4 : ℝ)^d, div_pos hc hden, ?_⟩
  intro ρ hρ
  filter_upwards [hAlt ρ hρ, target_test_degree S τ] with i hAlt_i htest
  intro p hp htypical Q hQ hneq hsurvives hdense
  obtain ⟨h, hlh, hhd, Q', hQ'Q, hQ'mass, hchoice⟩ :=
    hAlt_i p hp htypical Q hQ hneq hsurvives hdense
  let x := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ
  let D := H.data (plateau a)
  let U := D.degreeBudget i / profileDepthRate S (plateau a).val.val (kind a) i *
    Real.exp (-ε a * D.s i)
  refine ⟨h, hlh, hhd, Q', hQ'Q, hQ'mass, ?_⟩
  change (h = d - (plateau a).val.val ∧
    (c / (4 : ℝ)^d) * U * x^h ≤ rowDirectionRank p Q ⌊x⌋₊) ∨
    (d - (plateau a).val.val < h ∧ ∀ t : ℝ,
      let y := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width t;
      1 ≤ y → (c / (4 : ℝ)^d) * (rowDirectionRank p Q' ⌊y⌋₊ : ℝ) * (x / y)^h ≤
        rowDirectionRank p Q ⌊x⌋₊)
  rcases hchoice with ⟨heq, hsame⟩ | ⟨hlt, hborrow⟩
  · refine Or.inl ⟨heq, ?_⟩
    have hB : 0 < regime.B i := regime.B_pos i
    have hbudget : 0 ≤ D.degreeBudget i := by
      unfold TrackA.SeparatedDepthData.degreeBudget TrackA.SeparatedDepthData.cutDegree
      exact Finset.prod_nonneg (fun _ _ => mul_nonneg hB.le (Real.exp_nonneg _))
    have hrate : 0 < profileDepthRate S (plateau a).val.val (kind a) i := by
      cases hk : kind a <;> simp only [profileDepthRate, hk] <;> positivity
    have hU : 0 ≤ U := mul_nonneg (div_nonneg hbudget hrate.le) (Real.exp_nonneg _)
    exact same_dimension_floor_growth d h hhd c U (rowDirectionRank p Q ⌊x⌋₊) x
      hc.le hU htest hsame
  · refine Or.inr ⟨hlt, ?_⟩
    intro t y hy
    have hb := hborrow ⌊y⌋₊
    exact borrowed_floor_growth d h hhd c (rowDirectionRank p Q' ⌊y⌋₊)
      (rowDirectionRank p Q ⌊x⌋₊) x y hc.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      htest hy hb
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.StrictMargins
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem exists_uniform_plateau_rate_margin (S : LimitingSeparatedProfile regime) :
    ∃ (η : ℝ) (kind : ProfilePlateau S → DepthRateKind), 0 < η ∧
      (∀ u, profileDepthRateAllowed S u.val.val u.val.isLt (kind u)) ∧
      ∀ u, StrictPlateauEligible S u → profileRateEndpointLog S u (kind u) ≤ -η := by
  classical
  letI : Fintype (ProfilePlateau S) := by
    unfold ProfilePlateau
    infer_instance
  obtain ⟨κ, hκ, hb₀, hblast, hb₀₁⟩ := S.balance
  have hfirst : S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ < 0 := by linarith
  have hselect : ∀ u : ProfilePlateau S, StrictPlateauEligible S u →
      ∃ k : DepthRateKind, profileDepthRateAllowed S u.val.val u.val.isLt k ∧
        profileRateEndpointLog S u k < 0 := by
    intro u hu
    by_cases hfirstPlateau : u.val.val = 1
    · refine ⟨.first, trivial, ?_⟩
      have hindex : u.val = (⟨1, by have := regime.dimension_ge_three; omega⟩ : Fin d) :=
        Fin.ext hfirstPlateau
      change S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ + S.b u.val < 0
      rw [hindex]
      linarith
    · by_cases hnonpos : S.b u.val ≤ 0
      · refine ⟨.first, trivial, ?_⟩
        change S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ + S.b u.val < 0
        linarith
      · have hpos : 0 < S.b u.val := lt_of_not_ge hnonpos
        by_cases hwide : Tendsto (fun i => (S.sequence.target i).width /
            (S.sequence.source i).width) atTop (𝓝 0)
        · refine ⟨.wide, ?_, ?_⟩
          · exact ⟨hwide, hpos, by have := u.property.1; have := u.val.isLt; omega⟩
          · change S.b u.val - 2 < 0
            have := limiting_profile_time_upper S u.val
            linarith
        · have hnarrow : Tendsto (fun i => (S.sequence.source i).width /
              (S.sequence.target i).width) atTop (𝓝 0) :=
            S.sequence.separated.resolve_right hwide
          have hfinal : u.val.val + 1 < d := hu.resolve_right hwide
          refine ⟨.narrow, hnarrow, ?_⟩
          have hsum := positive_later_profile_sum S u hpos hfinal
          change -(∑ t ∈ (Finset.univ : Finset (Fin d)).filter
            (fun t => u.val.val < t.val), S.b t) < 0
          linarith
  let choice (u : ProfilePlateau S) : DepthRateKind :=
    if hu : StrictPlateauEligible S u then (hselect u hu).choose else .first
  have hchoice (u : ProfilePlateau S) (hu : StrictPlateauEligible S u) :
      profileDepthRateAllowed S u.val.val u.val.isLt (choice u) ∧
        profileRateEndpointLog S u (choice u) < 0 := by
    simpa only [choice, dif_pos hu] using (hselect u hu).choose_spec
  have hallowed : ∀ u, profileDepthRateAllowed S u.val.val u.val.isLt (choice u) := by
    intro u
    by_cases hu : StrictPlateauEligible S u
    · exact (hchoice u hu).1
    · simp only [choice, dif_neg hu, profileDepthRateAllowed]
  let g (u : ProfilePlateau S) : ℝ :=
    if hu : StrictPlateauEligible S u then -profileRateEndpointLog S u (choice u) else 1
  have hgpos : ∀ u, 0 < g u := by
    intro u
    by_cases hu : StrictPlateauEligible S u
    · have := (hchoice u hu).2
      simp only [g, dif_pos hu]
      linarith
    · simp only [g, dif_neg hu]
      norm_num
  let M : Finset ℝ := insert 1 (Finset.univ.image g)
  have hM : M.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let η : ℝ := M.min' hM
  have hpositive : ∀ z ∈ M, 0 < z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · norm_num
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact hgpos u
  have hη : 0 < η := hpositive η (Finset.min'_mem M hM)
  refine ⟨η, choice, hη, hallowed, ?_⟩
  intro u hu
  have hle : η ≤ g u := Finset.min'_le M _
    (Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem g (Finset.mem_univ u))))
  simp only [g, dif_pos hu] at hle
  linarith
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.StrictRankInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def profilePlateauLeft (S : LimitingSeparatedProfile regime) (u : ProfilePlateau S) : ℝ :=
  S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩
def plateauRankMargin (m : ℝ) (j : ℕ) : ℝ := m / (4 : ℝ)^j
def DenseSurvivingDirectionRow {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {S : LimitingSeparatedProfile regime}
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε)
    (i : ℕ) (p : Point d) (Q : Finset (RPoint d)) (ρ : ℝ) : Prop :=
  p ∈ (S.sequence.source i).pts.image TrackD.toC ∧ p ∉ H.batch.badCenters i ∧
    Q ⊆ (S.sequence.target i).pts ∧ (∀ q ∈ Q, TrackD.toC q ≠ p) ∧
    (∀ q ∈ Q, TrackD.toC q ∉ batchBadTargets (fun a => H.data (plateau a))
      (fun i => (S.sequence.target i).pts.image TrackD.toC) H.batch.bad i p) ∧
    ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q.card
def DirectionRowRankMargin {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    {S : LimitingSeparatedProfile regime}
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (τ m : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop,
    ∀ p : Point d, ∀ Q : Finset (RPoint d), DenseSurvivingDirectionRow H i p Q ρ →
      profileDirectionRankTarget S i τ * Real.exp (m * (S.sequence.target i).width) ≤
        rowDirectionRank p Q
          ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊
theorem limiting_plateau_boundary (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (τ : ℝ)
    (hτ : profilePlateauLeft S u < τ ∧ τ < S.b u.val) :
    TrackD.OnPlateau S.b u.val.val 0 (profilePlateauLeft S u) ∧
      TrackD.OnPlateau S.b u.val.val 0 τ := by
  obtain ⟨hlt, htu⟩ := hτ
  unfold profilePlateauLeft at hlt ⊢
  have hsorted := S.sorted
  constructor
  · intro i
    constructor
    · intro hi
      have hle : i ≤ (⟨u.val.val - 1, by have := u.val.isLt; omega⟩ : Fin d) :=
        Fin.mk_le_mk.mpr (by omega)
      have h := hsorted hle
      simpa using h
    · intro hi
      have hle : (⟨u.val.val - 1, by have := u.val.isLt; omega⟩ : Fin d) ≤ i :=
        Fin.mk_le_mk.mpr (by omega)
      have h := hsorted hle
      simpa using h
  · intro i
    constructor
    · intro hi
      have hle : i ≤ (⟨u.val.val - 1, by have := u.val.isLt; omega⟩ : Fin d) :=
        Fin.mk_le_mk.mpr (by omega)
      have h := hsorted hle
      simp only [add_zero] at ⊢
      linarith
    · intro hi
      have hle : u.val ≤ i := Fin.le_def.mpr hi
      have h := hsorted hle
      simp only [add_zero] at ⊢
      linarith
theorem exists_preceding_open_test (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (κ : ℝ) (hκ : 0 < κ) :
    ∃ a : ℝ, a < profilePlateauLeft S u ∧ profilePlateauLeft S u - a ≤ κ ∧
      (a < S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ ∨
        ∃ v : ProfilePlateau S, v.val.val < u.val.val ∧ StrictPlateauEligible S v ∧
          profilePlateauLeft S v < a ∧ a < S.b v.val) := by
  classical
  have hz_eq : profilePlateauLeft S u =
      S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ := rfl
  have hu_ge1 : 1 ≤ u.val.val := u.property.1
  let F : Finset (Fin d) := Finset.univ.filter
    (fun t => S.b t = S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩)
  have hmem : (⟨u.val.val - 1, by have := u.val.isLt; omega⟩ : Fin d) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : F.Nonempty := ⟨_, hmem⟩
  obtain ⟨j0, hj0_mem, hj0_min⟩ : ∃ j0 ∈ F, ∀ t ∈ F, j0 ≤ t :=
    ⟨F.min' hne, Finset.min'_mem F hne, fun t ht => Finset.min'_le F t ht⟩
  rw [Finset.mem_filter] at hj0_mem
  obtain ⟨_, hj0_eq⟩ := hj0_mem
  have hj0_le : j0 ≤ (⟨u.val.val - 1, by have := u.val.isLt; omega⟩ : Fin d) :=
    hj0_min _ hmem
  have hj0_val_le : j0.val ≤ u.val.val - 1 := Fin.le_def.mp hj0_le
  have hj0_lt_u : j0.val < u.val.val := by omega
  have hu_lt : u.val.val < d := u.val.isLt
  by_cases hr0 : j0.val = 0
  ·
    have hj0_eq0 : j0 = (⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d) :=
      Fin.ext hr0
    have hb0_eq : S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ =
        S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ := by
      rw [← hj0_eq, hj0_eq0]
    refine ⟨S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ - κ / 2, by
      simp only [hz_eq]; linarith, by simp only [hz_eq]; linarith, ?_⟩
    left
    rw [hb0_eq]
    linarith
  ·
    have hj0_ge1 : 1 ≤ j0.val := by omega
    have hprev_le : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ ≤ S.b j0 := by
      apply S.sorted
      exact Fin.mk_le_mk.mpr (by omega)
    have hprev_lt : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ < S.b j0 := by
      by_contra hnot
      push Not at hnot
      have heq : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ = S.b j0 :=
        le_antisymm hprev_le hnot
      have ht_mem : (⟨j0.val - 1, by have := j0.isLt; omega⟩ : Fin d) ∈ F := by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq, hj0_eq]
      have hle_min := hj0_min _ ht_mem
      have hval : j0.val ≤ j0.val - 1 := Fin.le_def.mp hle_min
      omega
    let v : ProfilePlateau S := ⟨j0, hj0_ge1, hprev_lt⟩
    have hv_elig : StrictPlateauEligible S v := Or.inl (by
      show v.val.val + 1 < d
      simp only [v]
      omega)
    have hbv_eq : S.b v.val =
        S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ := hj0_eq
    have hleftv_eq : profilePlateauLeft S v =
        S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ := rfl
    let M : ℝ := max (S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩)
      (S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ - κ)
    have hM_lt : M < S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ := by
      simp only [M, max_lt_iff]
      constructor
      · rw [← hj0_eq]; exact hprev_lt
      · linarith [hκ]
    let a : ℝ := (M + S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩) / 2
    have hM_a : M < a := by simp only [a]; linarith [hM_lt]
    have ha_z : a < S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ := by
      simp only [a]; linarith [hM_lt]
    have hM_ge1 : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ ≤ M := le_max_left _ _
    have hM_ge2 : S.b ⟨u.val.val - 1, by have := u.val.isLt; omega⟩ - κ ≤ M :=
      le_max_right _ _
    refine ⟨a, by simp only [hz_eq]; linarith [ha_z], by simp only [hz_eq]; linarith [hM_a, hM_ge2, hκ], ?_⟩
    right
    refine ⟨v, hj0_lt_u, hv_elig, ?_, ?_⟩
    · simp only [hleftv_eq]
      exact lt_of_le_of_lt hM_ge1 hM_a
    · simp only [hbv_eq]
      exact ha_z
theorem profile_same_dimension_margin (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (D : TrackA.SeparatedDepthData regime u.val.val)
    (hD : DepthFromProfile S D) (kind : DepthRateKind)
    (η ε c τ : ℝ) (hη : 0 < η) (hε : 0 < ε) (hεη : ε ≤ η / 4)
    (hc : 0 < c) (hlog : profileRateEndpointLog S u kind ≤ -η)
    (hτ : profilePlateauLeft S u < τ ∧ τ < S.b u.val) :
    ∀ᶠ i in atTop,
      profileDirectionRankTarget S i τ * Real.exp ((η / 2) * (S.sequence.target i).width) ≤
        c * (D.degreeBudget i / profileDepthRate S u.val.val kind i *
          Real.exp (-ε * D.s i)) *
          (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ)^
            (d - u.val.val) := by
  have hμ : (0 : ℝ) < η / 2 - ε := by linarith
  obtain ⟨s₀, hs₀⟩ := TrackD.RankCore.lower_constant hc hμ
  have h_abs : ∀ᶠ i in atTop,
      Real.exp (-(η / 2 - ε) * (S.sequence.target i).width) ≤ c := by
    filter_upwards [S.sequence.target_grows.eventually_ge_atTop s₀] with i hi
    exact hs₀ _ hi
  filter_upwards [h_abs] with i hi
  have hs_eq : D.s i = (S.sequence.target i).width := congrFun hD.1 i
  have hb_eq : D.b = S.b := hD.2.2.1
  have hs_pos : (0 : ℝ) < (S.sequence.target i).width := (S.sequence.width_pos i).2
  have hBpos : (0 : ℝ) < regime.B i := regime.B_pos i
  have hApos : (0 : ℝ) < regime.A i := regime.A_pos i
  have hB_nonneg : (0 : ℝ) ≤ regime.B i := hBpos.le
  have hs_nonneg : (0 : ℝ) ≤ (S.sequence.target i).width := hs_pos.le
  have hTτ_pos : (0 : ℝ) <
      TrackD.testDeg (regime.B i) (S.sequence.target i).width τ :=
    TrackD.RankCore.testDeg_pos hBpos _ _
  have hRpos : (0 : ℝ) < profileDepthRate S u.val.val kind i := by
    cases kind <;> simp only [profileDepthRate] <;> positivity
  obtain ⟨_, hb_plateau⟩ := limiting_plateau_boundary S u τ hτ
  have hsigma_eq : TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ =
      D.degreeBudget i *
        (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ) ^
          (d - u.val.val) := by
    have hdeg_eq : D.degreeBudget i =
        ∏ t ∈ Finset.univ.filter (fun t : Fin d => t.val < u.val.val),
          TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t := by
      unfold TrackA.SeparatedDepthData.degreeBudget
      apply Finset.prod_congr rfl
      intro t _
      unfold TrackA.SeparatedDepthData.cutDegree TrackD.cutScale TrackD.testDeg
      rw [hb_eq, hs_eq]
    unfold TrackD.sigma
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : Fin d => t.val < u.val.val)
      (fun t => min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
        (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t))
    have hsigma_split :
        (∏ t : Fin d, min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
          (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t)) =
        (∏ t ∈ Finset.univ.filter (fun t : Fin d => t.val < u.val.val),
          min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
            (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t)) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.val < u.val.val),
          min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
            (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t)) := by
      rw [← hsplit]
    rw [hsigma_split]
    have hfirst :
        (∏ t ∈ Finset.univ.filter (fun t : Fin d => t.val < u.val.val),
          min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
            (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t)) =
        ∏ t ∈ Finset.univ.filter (fun t : Fin d => t.val < u.val.val),
          TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t := by
      apply Finset.prod_congr rfl
      intro t ht
      rw [Finset.mem_filter] at ht
      have hle : S.b t ≤ τ := by
        have h := (hb_plateau t).1 ht.2
        simpa using h
      have hDle : TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t ≤
          TrackD.testDeg (regime.B i) (S.sequence.target i).width τ := by
        unfold TrackD.cutScale
        exact TrackD.RankCore.testDeg_mono hB_nonneg hs_nonneg hle
      exact min_eq_right hDle
    have hsecond :
        (∏ t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.val < u.val.val),
          min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
            (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t)) =
        (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ) ^
          (d - u.val.val) := by
      have hconst :
          (∏ t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.val < u.val.val),
            min (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ)
              (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t)) =
          ∏ _t ∈ Finset.univ.filter (fun t : Fin d => ¬ t.val < u.val.val),
            TrackD.testDeg (regime.B i) (S.sequence.target i).width τ := by
        apply Finset.prod_congr rfl
        intro t ht
        rw [Finset.mem_filter] at ht
        have hle : τ ≤ S.b t := by
          have hnot : ¬ t.val < u.val.val := ht.2
          have hge : u.val.val ≤ t.val := by omega
          have h := (hb_plateau t).2 hge
          simpa using h
        have hTle : TrackD.testDeg (regime.B i) (S.sequence.target i).width τ ≤
            TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b t := by
          unfold TrackD.cutScale
          exact TrackD.RankCore.testDeg_mono hB_nonneg hs_nonneg hle
        exact min_eq_left hTle
      rw [hconst, Finset.prod_const]
      have hcard : (Finset.univ.filter (fun t : Fin d => ¬ t.val < u.val.val)).card =
          d - u.val.val := by
        have heq : Finset.univ.filter (fun t : Fin d => ¬ t.val < u.val.val) =
            Finset.univ.filter (fun t : Fin d => u.val.val ≤ t.val) := by
          apply Finset.filter_congr
          intro t _
          simp only [not_lt]
        rw [heq]
        exact TrackD.RankCore.card_after _ (by have := u.val.isLt; omega)
      rw [hcard]
    rw [hfirst, hsecond, hdeg_eq]
  have hrank_eq : profileDirectionRankTarget S i τ =
      D.degreeBudget i *
        (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ) ^
          (d - u.val.val) *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ /
        regime.A i := by
    unfold profileDirectionRankTarget
    rw [hsigma_eq]
  have hτ_le : τ ≤ S.b u.val := hτ.2.le
  have hT_mono : TrackD.testDeg (regime.B i) (S.sequence.target i).width τ ≤
      TrackD.testDeg (regime.B i) (S.sequence.target i).width (S.b u.val) :=
    TrackD.RankCore.testDeg_mono hB_nonneg hs_nonneg hτ_le
  have hident := profile_rate_endpoint_identity S u kind i
  have hident' : profileDepthRate S u.val.val kind i *
      TrackD.testDeg (regime.B i) (S.sequence.target i).width (S.b u.val) /
        regime.A i =
      Real.exp (profileRateEndpointLog S u kind * (S.sequence.target i).width) :=
    hident
  have hexp_bound : profileDepthRate S u.val.val kind i *
      TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i ≤
      Real.exp (-η * (S.sequence.target i).width) := by
    have hle1 : profileDepthRate S u.val.val kind i *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i ≤
        profileDepthRate S u.val.val kind i *
          TrackD.testDeg (regime.B i) (S.sequence.target i).width (S.b u.val) /
          regime.A i := by
      apply div_le_div_of_nonneg_right _ hApos.le
      exact mul_le_mul_of_nonneg_left hT_mono hRpos.le
    rw [hident'] at hle1
    have hle2 : Real.exp (profileRateEndpointLog S u kind *
        (S.sequence.target i).width) ≤
        Real.exp (-η * (S.sequence.target i).width) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right hlog hs_nonneg
    exact hle1.trans hle2
  have hkey : profileDepthRate S u.val.val kind i *
      TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
      Real.exp ((η / 2 + ε) * (S.sequence.target i).width) ≤ c := by
    have hexp_add : Real.exp (-η * (S.sequence.target i).width) *
        Real.exp ((η / 2 + ε) * (S.sequence.target i).width) =
        Real.exp (-(η / 2 - ε) * (S.sequence.target i).width) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hle : profileDepthRate S u.val.val kind i *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
        Real.exp ((η / 2 + ε) * (S.sequence.target i).width) ≤
        Real.exp (-η * (S.sequence.target i).width) *
          Real.exp ((η / 2 + ε) * (S.sequence.target i).width) :=
      mul_le_mul_of_nonneg_right hexp_bound (Real.exp_nonneg _)
    rw [hexp_add] at hle
    exact hle.trans hi
  have hEpos : (0 : ℝ) < D.degreeBudget i := by
    unfold TrackA.SeparatedDepthData.degreeBudget TrackA.SeparatedDepthData.cutDegree
    apply Finset.prod_pos
    intro t _
    rw [hb_eq, hs_eq]
    positivity
  have hPpos : (0 : ℝ) <
      (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ) ^
        (d - u.val.val) :=
    pow_pos hTτ_pos _
  rw [hrank_eq]
  have hBcfg : regime.B i = TrackD.cfgB (regime.P i) := rfl
  rw [hBcfg]
  rw [hs_eq]
  have hkey2 : profileDepthRate S u.val.val kind i *
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ /
        regime.A i *
      Real.exp ((η / 2 + ε) * (S.sequence.target i).width) ≤ c := by
    have : profileDepthRate S u.val.val kind i *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
        Real.exp ((η / 2 + ε) * (S.sequence.target i).width) ≤ c := hkey
    rwa [hBcfg] at this
  have hexp_add' : Real.exp ((η / 2 + ε) * (S.sequence.target i).width) =
      Real.exp ((η / 2) * (S.sequence.target i).width) *
        Real.exp (ε * (S.sequence.target i).width) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_neg' : Real.exp (-ε * (S.sequence.target i).width) =
      (Real.exp (ε * (S.sequence.target i).width))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have hRexp_pos : (0 : ℝ) < profileDepthRate S u.val.val kind i *
      Real.exp (ε * (S.sequence.target i).width) :=
    mul_pos hRpos (Real.exp_pos _)
  have hEPpos : (0 : ℝ) < D.degreeBudget i *
      (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ) ^
        (d - u.val.val) :=
    mul_pos hEpos hPpos
  have hle_div : TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ *
      Real.exp ((η / 2) * (S.sequence.target i).width) / regime.A i ≤
      c / (profileDepthRate S u.val.val kind i *
        Real.exp (ε * (S.sequence.target i).width)) := by
    rw [le_div_iff₀ hRexp_pos]
    have heq : TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ *
        Real.exp ((η / 2) * (S.sequence.target i).width) / regime.A i *
        (profileDepthRate S u.val.val kind i *
          Real.exp (ε * (S.sequence.target i).width)) =
        profileDepthRate S u.val.val kind i *
          TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ /
          regime.A i *
          Real.exp ((η / 2 + ε) * (S.sequence.target i).width) := by
      rw [hexp_add']
      ring
    rw [heq]
    exact hkey2
  have hmul := mul_le_mul_of_nonneg_left hle_div hEPpos.le
  have hLHS_eq : D.degreeBudget i *
      (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ) ^
        (d - u.val.val) *
      (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ *
        Real.exp ((η / 2) * (S.sequence.target i).width) / regime.A i) =
      D.degreeBudget i *
        (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ) ^
          (d - u.val.val) *
        TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ /
        regime.A i *
        Real.exp ((η / 2) * (S.sequence.target i).width) := by
    ring
  have hRHS_eq : D.degreeBudget i *
      (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ) ^
        (d - u.val.val) *
      (c / (profileDepthRate S u.val.val kind i *
        Real.exp (ε * (S.sequence.target i).width))) =
      c * (D.degreeBudget i / profileDepthRate S u.val.val kind i *
        Real.exp (-ε * (S.sequence.target i).width)) *
        (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ) ^
          (d - u.val.val) := by
    rw [hexp_neg']
    ring
  rw [hLHS_eq, hRHS_eq] at hmul
  exact hmul
theorem target_absorb_lower_constant (S : LimitingSeparatedProfile regime)
    (c μ : ℝ) (hc : 0 < c) (hμ : 0 < μ) :
    ∀ᶠ i in atTop, Real.exp (-μ * (S.sequence.target i).width) ≤ c := by
  obtain ⟨s₀, hs₀⟩ := TrackD.RankCore.lower_constant hc hμ
  filter_upwards [S.sequence.target_grows.eventually_ge_atTop s₀] with i hi
  exact hs₀ _ hi
theorem plateau_rank_margin_bounds (m : ℝ) (hm : 0 < m) :
    (∀ j, 0 < plateauRankMargin m j ∧ plateauRankMargin m j ≤ m) ∧
    (∀ r j : ℕ, r < j → 4 * plateauRankMargin m j ≤ plateauRankMargin m r) ∧
    (∀ j : ℕ, j ≤ d → plateauRankMargin m d ≤ plateauRankMargin m j) := by
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4ge1 : (1 : ℝ) ≤ 4 := by norm_num
  have hpow_pos : ∀ j : ℕ, (0 : ℝ) < (4 : ℝ) ^ j := fun j => pow_pos h4pos j
  have hpow_ge1 : ∀ j : ℕ, (1 : ℝ) ≤ (4 : ℝ) ^ j := fun j => one_le_pow₀ h4ge1
  have hpow_mono : ∀ a b : ℕ, a ≤ b → (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b := fun a b h =>
    pow_le_pow_right₀ h4ge1 h
  refine ⟨?_, ?_, ?_⟩
  · intro j
    constructor
    · unfold plateauRankMargin
      exact div_pos hm (hpow_pos j)
    · unfold plateauRankMargin
      have h1 : m / (4 : ℝ) ^ j ≤ m / 1 :=
        div_le_div_of_nonneg_left hm.le one_pos (hpow_ge1 j)
      simpa using h1
  · intro r j hrj
    unfold plateauRankMargin
    have hpos_r := hpow_pos r
    have hpos_j := hpow_pos j
    have hle : (4 : ℝ) ^ (r + 1) ≤ (4 : ℝ) ^ j := hpow_mono _ _ (by omega)
    have hpow_succ : (4 : ℝ) ^ (r + 1) = 4 * (4 : ℝ) ^ r := by ring
    have hkey : 4 * m * (4 : ℝ) ^ r ≤ m * (4 : ℝ) ^ j := by
      calc 4 * m * (4 : ℝ) ^ r = m * (4 * (4 : ℝ) ^ r) := by ring
        _ = m * (4 : ℝ) ^ (r + 1) := by rw [hpow_succ]
        _ ≤ m * (4 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hle hm.le
    rw [le_div_iff₀ hpos_r]
    have heq : 4 * (m / (4 : ℝ) ^ j) * (4 : ℝ) ^ r =
        (4 * m * (4 : ℝ) ^ r) / (4 : ℝ) ^ j := by field_simp
    rw [heq, div_le_iff₀ hpos_j]
    exact hkey
  · intro j hj
    unfold plateauRankMargin
    have hpos_j := hpow_pos j
    have hpos_d : (0 : ℝ) < (4 : ℝ) ^ d := hpow_pos d
    have hle : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ d := hpow_mono _ _ hj
    exact div_le_div_of_nonneg_left hm.le hpos_j hle
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.StrictRankNumerics
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem direction_target_cluster_growth {B A s a z b κ : ℝ}
    (hB : 0 ≤ B) (hA : 0 < A) (hs : 0 ≤ s)
    (haz : a ≤ z) (hzb : z ≤ b) (hgap : z - a ≤ κ)
    (t : Fin d → ℝ) (j : ℕ) (hj : j ≤ d)
    (hz : TrackD.OnPlateau t j 0 z) (hb : TrackD.OnPlateau t j 0 b) :
    TrackD.sigma B s t b * TrackD.testDeg B s b / A ≤
      (TrackD.sigma B s t a * TrackD.testDeg B s a / A) *
        Real.exp ((((d - j : ℕ) : ℝ) + 1) * (b - a) * s + (d : ℝ) * κ * s) := by
  have hg := TrackD.RankCore.sigma_cluster_growth hB hs haz hzb hgap t j hj hz hb
  have hTa : 0 ≤ TrackD.testDeg B s a := mul_nonneg hB (Real.exp_nonneg _)
  have hTb : 0 ≤ TrackD.testDeg B s b := mul_nonneg hB (Real.exp_nonneg _)
  calc
    TrackD.sigma B s t b * TrackD.testDeg B s b / A ≤
        (TrackD.sigma B s t a *
          Real.exp ((((d - j : ℕ) : ℝ) * (b - a) + (d : ℝ) * κ) * s)) *
          TrackD.testDeg B s b / A :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hTb) hA.le
    _ = _ := by
      rw [TrackD.RankCore.testDeg_shift B s a b]
      rw [show ((((d - j : ℕ) : ℝ) + 1) * (b - a) * s + (d : ℝ) * κ * s) =
        ((((d - j : ℕ) : ℝ) * (b - a) + (d : ℝ) * κ) * s) + ((b - a) * s) by ring,
        Real.exp_add]
      ring
theorem direction_target_propagate_step {B A s a z b κ m μ c R R' : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hs : 0 ≤ s)
    (haz : a ≤ z) (hzb : z ≤ b) (hgap : z - a ≤ κ)
    (t : Fin d → ℝ) (j h : ℕ) (hj : j ≤ d) (hdim : d - j + 1 ≤ h)
    (hz : TrackD.OnPlateau t j 0 z) (hb : TrackD.OnPlateau t j 0 b)
    (hc : Real.exp (-μ * s) ≤ c)
    (hstart : (TrackD.sigma B s t a * TrackD.testDeg B s a / A) *
      Real.exp (m * s) ≤ R')
    (hcompare : c * R' * (TrackD.testDeg B s b / TrackD.testDeg B s a)^h ≤ R) :
    (TrackD.sigma B s t b * TrackD.testDeg B s b / A) *
      Real.exp ((m - μ - (d : ℝ) * κ) * s) ≤ R := by
  have htarget : 0 ≤ TrackD.sigma B s t a * TrackD.testDeg B s a / A :=
    div_nonneg (mul_nonneg (TrackD.RankCore.sigma_nonneg hB.le _ _ _)
      (TrackD.RankCore.testDeg_pos hB _ _).le) hA.le
  have hR' : 0 ≤ R' := (mul_nonneg htarget (Real.exp_nonneg _)).trans hstart
  have hg := direction_target_cluster_growth hB.le hA hs haz hzb hgap t j hj hz hb
  have hcmp := TrackD.RankCore.comparison_exp hB hc hR' h (by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcompare)
  have hdim' : ((d - j : ℕ) : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hdim
  have hab : 0 ≤ b - a := sub_nonneg.mpr (haz.trans hzb)
  calc
    (TrackD.sigma B s t b * TrackD.testDeg B s b / A) *
        Real.exp ((m - μ - (d : ℝ) * κ) * s) ≤
      ((TrackD.sigma B s t a * TrackD.testDeg B s a / A) *
        Real.exp ((((d - j : ℕ) : ℝ) + 1) * (b - a) * s + (d : ℝ) * κ * s)) *
          Real.exp ((m - μ - (d : ℝ) * κ) * s) :=
      mul_le_mul_of_nonneg_right hg (Real.exp_nonneg _)
    _ = ((TrackD.sigma B s t a * TrackD.testDeg B s a / A) * Real.exp (m * s)) *
        Real.exp (((((d - j : ℕ) : ℝ) + 1) * (b - a) - μ) * s) := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ R' * Real.exp (((((d - j : ℕ) : ℝ) + 1) * (b - a) - μ) * s) :=
      mul_le_mul_of_nonneg_right hstart (Real.exp_nonneg _)
    _ ≤ R' * Real.exp (((h : ℝ) * (b - a) - μ) * s) := by
      apply mul_le_mul_of_nonneg_left _ hR'
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_right hdim' hab) μ) hs
    _ ≤ R := hcmp
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.StrictRankInduction
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem separated_direction_rank_induction {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} {T : SelectedProfileSequence F}
    (S : LimitingSeparatedProfile regime)
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (cover : ∀ u, ∃ a, plateau a = u)
    (η m : ℝ) (hη : 0 < η) (hm : 0 < m) (hmη : m ≤ η / 2)
    (hmfirst : m ≤ -S.b ⟨0, by have := regime.dimension_ge_three; omega⟩)
    (hε : ∀ a, 0 < ε a ∧ ε a ≤ η / 4)
    (hlog : ∀ a, StrictPlateauEligible S (plateau a) →
      profileRateEndpointLog S (plateau a) (kind a) ≤ -η) :
    ∀ u : ProfilePlateau S, StrictPlateauEligible S u → ∀ τ : ℝ,
      profilePlateauLeft S u < τ ∧ τ < S.b u.val →
      DirectionRowRankMargin H τ (plateauRankMargin m u.val.val) := by
  classical
  have htarget (i : ℕ) (τ : ℝ) : 0 ≤ profileDirectionRankTarget S i τ := by
    unfold profileDirectionRankTarget
    exact div_nonneg
      (mul_nonneg (TrackD.RankCore.sigma_nonneg (regime.B_pos i).le _ _ _)
        (TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _).le) (regime.A_pos i).le
  have hmono {τ x y : ℝ} (hxy : x ≤ y) (hy : DirectionRowRankMargin H τ y) :
      DirectionRowRankMargin H τ x := by
    intro ρ hρ
    filter_upwards [hy ρ hρ] with i hi
    intro p Q hrow
    exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy (S.sequence.width_pos i).2.le))
      (htarget i τ)).trans (hi p Q hrow)
  obtain ⟨hpositive, hfour, hfinal⟩ := plateau_rank_margin_bounds (d := d) m hm
  have hind : ∀ n : ℕ, ∀ u : ProfilePlateau S, u.val.val = n →
      StrictPlateauEligible S u → ∀ τ : ℝ,
      profilePlateauLeft S u < τ ∧ τ < S.b u.val →
      DirectionRowRankMargin H τ (plateauRankMargin m n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hun hu τ hτ
      obtain ⟨a₀, ha₀⟩ := cover u
      have hnpos : 1 ≤ n := by have := u.property.1; omega
      let q : ℝ := plateauRankMargin m n
      have hq : 0 < q := (hpositive n).1
      have hqm : 4 * q ≤ m := by
        have hh := hfour 0 n (by omega)
        simpa only [q, plateauRankMargin, pow_zero, div_one] using hh
      let κ : ℝ := q / (d + 1 : ℝ)
      have hκ : 0 < κ := div_pos hq (by positivity)
      obtain ⟨a, hal, hgap, hprevious⟩ := exists_preceding_open_test S u κ hκ
      have hpreviousRank : DirectionRowRankMargin H a (4 * q) := by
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
        · have hvn : v.val.val < n := by omega
          have hprior := ih v.val.val hvn v rfl hv a ⟨hav, hav'⟩
          exact hmono (by simpa only [q] using hfour v.val.val n hvn) hprior
      have hgaple : (d : ℝ) * κ ≤ q := by
        have hden : 0 < (d + 1 : ℝ) := by positivity
        have heq : κ * (d + 1 : ℝ) = q := by
          dsimp [κ]
          exact div_mul_cancel₀ _ hden.ne'
        nlinarith
      obtain ⟨c, hc, hchoice⟩ := dense_direction_rank_power_variant S H a₀ τ (by
        simpa only [ha₀, profilePlateauLeft] using hτ)
      have hsame := profile_same_dimension_margin S u (H.data u) (H.from_profile u)
        (kind a₀) η (ε a₀) c τ hη (hε a₀).1 (hε a₀).2 hc
        (by simpa only [ha₀] using hlog a₀ (by simpa only [ha₀] using hu)) hτ
      obtain ⟨hz, hb⟩ := limiting_plateau_boundary S u τ hτ
      intro ρ hρ
      let ρ' : ℝ := ρ / (2 * (d + 1 : ℝ))
      have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
      filter_upwards [hchoice ρ hρ, hpreviousRank ρ' hρ', hsame,
        target_absorb_lower_constant S c q hc hq, target_test_degree S a]
        with i hchoice_i hprior_i hsame_i hc_i htest
      intro p Q hrow
      obtain ⟨hp, htypical, hQ, hneq, hsurvives, hdense⟩ := hrow
      obtain ⟨h, hlh, hhd, Q', hQ'Q, hQ'dense, hcases⟩ :=
        hchoice_i p hp htypical Q hQ hneq hsurvives hdense
      rcases hcases with ⟨heq, hequal⟩ | ⟨hlt, hborrow⟩
      · have hequal' : c * ((H.data u).degreeBudget i /
            profileDepthRate S u.val.val (kind a₀) i *
            Real.exp (-ε a₀ * (H.data u).s i)) *
            (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ)^
              (d - u.val.val) ≤
            rowDirectionRank p Q
              ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊ := by
          have hbudgetEq := congrArg (fun v : ProfilePlateau S => (H.data v).degreeBudget i) ha₀
          have hwidthEq := congrArg (fun v : ProfilePlateau S => (H.data v).s i) ha₀
          simpa only [heq, ha₀, hbudgetEq, hwidthEq] using hequal
        have hqη : q ≤ η / 2 := (hpositive n).2.trans hmη
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqη
            (S.sequence.width_pos i).2.le)) (htarget i τ)).trans (hsame_i.trans hequal')
      · have hrow' : DenseSurvivingDirectionRow H i p Q' ρ' :=
          ⟨hp, htypical, hQ'Q.trans hQ, fun q hq => hneq q (hQ'Q hq),
            fun q hq => hsurvives q (hQ'Q hq), hQ'dense⟩
        have hstart := hprior_i p Q' hrow'
        have hcompare := hborrow a htest
        have hdim : d - u.val.val + 1 ≤ h := by rw [ha₀] at hlt; omega
        have hstep := direction_target_propagate_step (regime.B_pos i) (regime.A_pos i)
          (S.sequence.width_pos i).2.le hal.le hτ.1.le hgap S.b u.val.val h
          u.val.isLt.le hdim hz hb hc_i hstart (by
            simpa only [TrackD.cfgB, Regime.B, Regime.N] using hcompare)
        have hstep' : profileDirectionRankTarget S i τ *
            Real.exp ((4 * q - q - (d : ℝ) * κ) * (S.sequence.target i).width) ≤
            rowDirectionRank p Q
              ⌊TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ⌋₊ := by
          simpa only [profileDirectionRankTarget, TrackD.cfgB, Regime.B, Regime.N] using hstep
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (by linarith : q ≤ 4 * q - q - (d : ℝ) * κ)
            (S.sequence.width_pos i).2.le)) (htarget i τ)).trans hstep'
  intro u hu τ hτ
  exact hind u.val.val u rfl hu τ hτ
theorem separated_direction_rank_margin (S : LimitingSeparatedProfile regime) :
    ∃ (c ε : ℝ) (kind : ProfilePlateau S → DepthRateKind),
      0 < c ∧ 0 < ε ∧
      (∀ u, profileDepthRateAllowed S u.val.val u.val.isLt (kind u)) ∧
      ∀ (α : Type*) [Fintype α] {F : ConeCoverageSequence regime}
        {T : SelectedProfileSequence F} (plateau : α → ProfilePlateau S)
        (hcover : ∀ u, ∃ a, plateau a = u)
        (H : ProfileDepthBatchData T S plateau (fun a => kind (plateau a)) (fun _ => ε)),
        ∀ u : ProfilePlateau S, StrictPlateauEligible S u → ∀ τ : ℝ,
          profilePlateauLeft S u < τ ∧ τ < S.b u.val → DirectionRowRankMargin H τ c := by
  classical
  obtain ⟨η, kind, hη, hallowed, hlog⟩ := exists_uniform_plateau_rate_margin S
  obtain ⟨κ, hκ, hb₀, _, _⟩ := S.balance
  let m : ℝ := min (η / 2) (-S.b ⟨0, by have := regime.dimension_ge_three; omega⟩)
  have hm : 0 < m := lt_min (by positivity) (by linarith)
  have hmη : m ≤ η / 2 := min_le_left _ _
  have hmfirst : m ≤ -S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ :=
    min_le_right _ _
  obtain ⟨hpositive, _, hfinal⟩ := plateau_rank_margin_bounds (d := d) m hm
  refine ⟨plateauRankMargin m d, η / 8, kind, (hpositive d).1,
    by positivity, hallowed, ?_⟩
  intro α _ F T plateau hcover H u hu τ hτ
  have hsmall : ∀ a : α, 0 < η / 8 ∧ η / 8 ≤ η / 4 := fun _ => by constructor <;> linarith
  have hlogs : ∀ a : α, StrictPlateauEligible S (plateau a) →
      profileRateEndpointLog S (plateau a) (kind (plateau a)) ≤ -η :=
    fun a ha => hlog (plateau a) ha
  have hbound := separated_direction_rank_induction S H hcover η m hη hm hmη
    hmfirst hsmall hlogs u hu τ hτ
  intro ρ hρ
  filter_upwards [hbound ρ hρ] with i hi
  intro p Q hrow
  have htarget : 0 ≤ profileDirectionRankTarget S i τ := by
    unfold profileDirectionRankTarget
    exact div_nonneg
      (mul_nonneg (TrackD.RankCore.sigma_nonneg (regime.B_pos i).le _ _ _)
        (TrackD.RankCore.testDeg_pos (regime.B_pos i) _ _).le) (regime.A_pos i).le
  exact (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hfinal u.val.val u.val.isLt.le)
      (S.sequence.width_pos i).2.le)) htarget).trans (hi p Q hrow)
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.SeparatedEndpointInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def profileLastTime (S : LimitingSeparatedProfile regime) : ℝ :=
  S.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩
theorem exists_final_open_plateau (S : LimitingSeparatedProfile regime) :
    ∃ u : ProfilePlateau S, S.b u.val = profileLastTime S := by
  classical
  unfold profileLastTime
  obtain ⟨c, hc, hb0, hblast, _⟩ := S.balance
  have hlt : S.b ⟨0, by have := regime.dimension_ge_three; omega⟩ <
      S.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩ := by linarith
  let F : Finset (Fin d) :=
    Finset.univ.filter (fun t => S.b t = S.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩)
  have hmem_last : (⟨d - 1, by have := regime.dimension_ge_three; omega⟩ : Fin d) ∈ F := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : F.Nonempty := ⟨_, hmem_last⟩
  obtain ⟨j0, hj0_mem, hj0_min⟩ : ∃ j0 ∈ F, ∀ t ∈ F, j0 ≤ t :=
    ⟨F.min' hne, Finset.min'_mem F hne, fun t ht => Finset.min'_le F t ht⟩
  rw [Finset.mem_filter] at hj0_mem
  obtain ⟨_, hj0_eq⟩ := hj0_mem
  have hj0_ne0 : j0.val ≠ 0 := by
    intro h0
    have hj0_eq0 : j0 = (⟨0, by have := regime.dimension_ge_three; omega⟩ : Fin d) :=
      Fin.ext (by omega)
    rw [hj0_eq0] at hj0_eq
    linarith
  have hj0_ge1 : 1 ≤ j0.val := by omega
  have hprev_lt : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ < S.b j0 := by
    have hle : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ ≤ S.b j0 := by
      apply S.sorted
      exact Fin.mk_le_mk.mpr (by omega)
    by_contra hnot
    push Not at hnot
    have heq : S.b ⟨j0.val - 1, by have := j0.isLt; omega⟩ = S.b j0 :=
      le_antisymm hle hnot
    have ht0_mem : (⟨j0.val - 1, by have := j0.isLt; omega⟩ : Fin d) ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [heq, hj0_eq]
    have hle_min := hj0_min _ ht0_mem
    have hval : j0.val ≤ j0.val - 1 := Fin.le_def.mp hle_min
    omega
  refine ⟨⟨j0, hj0_ge1, hprev_lt⟩, hj0_eq⟩
theorem exists_final_testing_time (S : LimitingSeparatedProfile regime)
    (u : ProfilePlateau S) (hu : S.b u.val = profileLastTime S)
    (c : ℝ) (hc : 0 < c) :
    ∃ τ : ℝ, profilePlateauLeft S u < τ ∧ τ < S.b u.val ∧
      (d : ℝ) * (profileLastTime S - τ) < c / 2 := by
  have hd3 := regime.dimension_ge_three
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hleft_lt : profilePlateauLeft S u < S.b u.val := u.property.2
  have hlast_eq : S.b u.val = profileLastTime S := hu
  have hleft_last : profilePlateauLeft S u < profileLastTime S := hlast_eq ▸ hleft_lt
  have hdiv_pos : (0 : ℝ) < c / (2 * ((d : ℝ) + 1)) := by positivity
  let M : ℝ := max (profilePlateauLeft S u) (profileLastTime S - c / (2 * ((d : ℝ) + 1)))
  have hM_lt : M < profileLastTime S := by
    simp only [M, max_lt_iff]
    constructor
    · exact hleft_last
    · linarith
  let τ : ℝ := (M + profileLastTime S) / 2
  have hMτ : M < τ := by simp only [τ]; linarith
  have hτlast : τ < profileLastTime S := by simp only [τ]; linarith
  have hleftM : profilePlateauLeft S u ≤ M := le_max_left _ _
  have hdivM : profileLastTime S - c / (2 * ((d : ℝ) + 1)) ≤ M := le_max_right _ _
  have hleftτ : profilePlateauLeft S u < τ := lt_of_le_of_lt hleftM hMτ
  have hτb : τ < S.b u.val := hlast_eq ▸ hτlast
  refine ⟨τ, hleftτ, hτb, ?_⟩
  have hlastM_le : profileLastTime S - M ≤ c / (2 * ((d : ℝ) + 1)) := by linarith
  have hlastτ_eq : profileLastTime S - τ = (profileLastTime S - M) / 2 := by
    simp only [τ]; ring
  have hlastτ_le : profileLastTime S - τ ≤ c / (4 * ((d : ℝ) + 1)) := by
    rw [hlastτ_eq]
    have : (profileLastTime S - M) / 2 ≤ (c / (2 * ((d : ℝ) + 1))) / 2 :=
      div_le_div_of_nonneg_right hlastM_le (by norm_num : (0:ℝ) ≤ 2)
    have heq : (c / (2 * ((d : ℝ) + 1))) / 2 = c / (4 * ((d : ℝ) + 1)) := by
      rw [div_div]
      congr 1
      ring
    rwa [heq] at this
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := hd_pos.le
  have hprod_le : (d : ℝ) * (profileLastTime S - τ) ≤
      (d : ℝ) * (c / (4 * ((d : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hlastτ_le hd_nonneg
  have hprod_lt : (d : ℝ) * (c / (4 * ((d : ℝ) + 1))) < c / 2 := by
    have hposA : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_lt_iff₀ hposA]
    nlinarith [hc, hd_pos, mul_pos hc hd_pos]
  exact lt_of_le_of_lt hprod_le hprod_lt
theorem profile_sigma_last (S : LimitingSeparatedProfile regime) (i : ℕ) :
    TrackD.sigma (regime.B i) (S.sequence.target i).width S.b (profileLastTime S) =
      regime.N i := by
  have hd3 := regime.dimension_ge_three
  have hdpos_nat : 0 < d := by omega
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos_nat
  have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdpos
  have hBpos := regime.B_pos i
  have hNpos := regime.N_pos i
  have hspos := (S.sequence.width_pos i).2
  have hlast : ∀ j : Fin d, S.b j ≤ profileLastTime S := by
    intro j
    unfold profileLastTime
    apply S.sorted
    show j ≤ ⟨d - 1, by omega⟩
    rw [Fin.le_def]
    simp only
    omega
  have hmin : ∀ j : Fin d,
      min (TrackD.testDeg (regime.B i) (S.sequence.target i).width (profileLastTime S))
        (TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b j) =
      TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b j := by
    intro j
    apply min_eq_right
    show TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b j ≤
      TrackD.testDeg (regime.B i) (S.sequence.target i).width (profileLastTime S)
    unfold TrackD.cutScale
    exact TrackD.RankCore.testDeg_mono hBpos.le hspos.le (hlast j)
  have hsig : TrackD.sigma (regime.B i) (S.sequence.target i).width S.b (profileLastTime S) =
      ∏ j : Fin d, TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b j := by
    unfold TrackD.sigma
    apply Finset.prod_congr rfl
    intro j _
    exact hmin j
  rw [hsig]
  have hcut : ∀ j : Fin d, TrackD.cutScale (regime.B i) (S.sequence.target i).width S.b j =
      regime.B i * Real.exp (S.b j * (S.sequence.target i).width) := by
    intro j
    rfl
  simp_rw [hcut]
  rw [Finset.prod_mul_distrib]
  have hprodB : (∏ _ : Fin d, regime.B i) = regime.B i ^ d := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprodB]
  have hexp : (∏ j : Fin d, Real.exp (S.b j * (S.sequence.target i).width)) =
      Real.exp ((∑ j : Fin d, S.b j) * (S.sequence.target i).width) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_mul]
  rw [hexp, S.sum_zero]
  simp only [zero_mul, Real.exp_zero, mul_one]
  have hBdef : regime.B i = regime.N i ^ ((1 : ℝ) / (d : ℝ)) := rfl
  rw [hBdef]
  have hrpow : (regime.N i ^ ((1 : ℝ) / (d : ℝ))) ^ d =
      regime.N i ^ (((1 : ℝ) / (d : ℝ)) * (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [hrpow]
  have hone : ((1 : ℝ) / (d : ℝ)) * (d : ℝ) = 1 := by
    field_simp
  rw [hone, Real.rpow_one]
theorem endpoint_rank_target_dominates_cones (F : ConeCoverageSequence regime)
    (S : LimitingSeparatedProfile regime) (C c τ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hτ : τ < profileLastTime S)
    (hgap : (d : ℝ) * (profileLastTime S - τ) < c / 2) :
    ∀ᶠ i in atTop,
      (C * F.delta i * regime.N i / regime.A i) *
        (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ + 1) <
      profileDirectionRankTarget S i τ * Real.exp (c * (S.sequence.target i).width) := by
  have hc2 : (0 : ℝ) < c / 2 := by linarith
  have hδ1 : ∀ᶠ i in atTop, F.delta i ≤ 1 := by
    have hlim := F.delta_tendsto.eventually (Iio_mem_nhds (show (1 : ℝ) > 0 by norm_num))
    filter_upwards [hlim] with i hi
    exact hi.le
  have hT1 := target_test_degree S τ
  obtain ⟨s₀, hs₀⟩ := TrackD.RankCore.absorb_constant (show (0 : ℝ) < 2 * C + 1 by positivity) hc2
  have hAbs : ∀ᶠ i in atTop,
      (2 * C + 1 : ℝ) ≤ Real.exp ((c / 2) * (S.sequence.target i).width) := by
    filter_upwards [S.sequence.target_grows.eventually_ge_atTop s₀] with i hi
    exact hs₀ _ hi
  filter_upwards [hδ1, hT1, hAbs] with i hδi hT1i hAbsi
  have hs_pos : (0 : ℝ) < (S.sequence.target i).width := (S.sequence.width_pos i).2
  have hs_nonneg : (0 : ℝ) ≤ (S.sequence.target i).width := hs_pos.le
  have hBpos : (0 : ℝ) < regime.B i := regime.B_pos i
  have hApos : (0 : ℝ) < regime.A i := regime.A_pos i
  have hNpos : (0 : ℝ) < regime.N i := regime.N_pos i
  have hB_nonneg : (0 : ℝ) ≤ regime.B i := hBpos.le
  have hTpos : (0 : ℝ) < TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width τ := by
    have hBcfg : regime.B i = TrackD.cfgB (regime.P i) := rfl
    rw [← hBcfg]
    exact TrackD.RankCore.testDeg_pos hBpos _ _
  have hTge1 : (1 : ℝ) ≤ TrackD.testDeg (TrackD.cfgB (regime.P i))
      (S.sequence.target i).width τ := hT1i
  have hτ_le : τ ≤ profileLastTime S := hτ.le
  have hlip := TrackD.RankCore.sigma_lipschitz hB_nonneg hs_nonneg hτ_le S.b
  have hsig_last := profile_sigma_last S i
  have hBcfg : regime.B i = TrackD.cfgB (regime.P i) := rfl
  have hrank_eq : profileDirectionRankTarget S i τ =
      TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i := rfl
  have hLower : regime.N i *
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ /
        regime.A i *
      Real.exp ((c / 2) * (S.sequence.target i).width) ≤
      profileDirectionRankTarget S i τ * Real.exp (c * (S.sequence.target i).width) := by
    rw [hrank_eq, ← hBcfg]
    have hNle : regime.N i ≤
        TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
          Real.exp ((d : ℝ) * (profileLastTime S - τ) *
            (S.sequence.target i).width) := by
      rw [← hsig_last]
      exact hlip
    have hTA_nonneg : (0 : ℝ) ≤ TrackD.testDeg (regime.B i)
        (S.sequence.target i).width τ / regime.A i *
        Real.exp ((c / 2) * (S.sequence.target i).width) :=
      mul_nonneg (div_nonneg (TrackD.RankCore.testDeg_pos hBpos _ _).le hApos.le)
        (Real.exp_nonneg _)
    have hstep1 : regime.N i *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
        Real.exp ((c / 2) * (S.sequence.target i).width) ≤
        (TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
          Real.exp ((d : ℝ) * (profileLastTime S - τ) *
            (S.sequence.target i).width)) *
          TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
        Real.exp ((c / 2) * (S.sequence.target i).width) := by
      have hmul := mul_le_mul_of_nonneg_right hNle hTA_nonneg
      calc regime.N i * TrackD.testDeg (regime.B i) (S.sequence.target i).width τ /
            regime.A i * Real.exp ((c / 2) * (S.sequence.target i).width)
          = (regime.N i) *
            (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
              Real.exp ((c / 2) * (S.sequence.target i).width)) := by ring
        _ ≤ (TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
              Real.exp ((d : ℝ) * (profileLastTime S - τ) *
                (S.sequence.target i).width)) *
            (TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
              Real.exp ((c / 2) * (S.sequence.target i).width)) :=
          mul_le_mul_of_nonneg_right hNle (mul_nonneg (div_nonneg (TrackD.RankCore.testDeg_pos hBpos _ _).le hApos.le) (Real.exp_nonneg _))
        _ = (TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
              Real.exp ((d : ℝ) * (profileLastTime S - τ) *
                (S.sequence.target i).width)) *
            TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
            Real.exp ((c / 2) * (S.sequence.target i).width) := by ring
    have hexp_le : Real.exp ((d : ℝ) * (profileLastTime S - τ) *
          (S.sequence.target i).width) *
        Real.exp ((c / 2) * (S.sequence.target i).width) ≤
        Real.exp (c * (S.sequence.target i).width) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hle : (d : ℝ) * (profileLastTime S - τ) + c / 2 ≤ c := by linarith
      have hmul : ((d : ℝ) * (profileLastTime S - τ) + c / 2) *
          (S.sequence.target i).width ≤
          c * (S.sequence.target i).width :=
        mul_le_mul_of_nonneg_right hle hs_nonneg
      have heq : (d : ℝ) * (profileLastTime S - τ) * (S.sequence.target i).width +
          (c / 2) * (S.sequence.target i).width =
          ((d : ℝ) * (profileLastTime S - τ) + c / 2) *
            (S.sequence.target i).width := by ring
      linarith [hmul, heq]
    have hSTA_nonneg : (0 : ℝ) ≤ TrackD.sigma (regime.B i)
        (S.sequence.target i).width S.b τ *
        TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i :=
      div_nonneg (mul_nonneg (TrackD.RankCore.sigma_nonneg hB_nonneg _ _ _)
        (TrackD.RankCore.testDeg_pos hBpos _ _).le) hApos.le
    calc regime.N i * TrackD.testDeg (regime.B i) (S.sequence.target i).width τ /
          regime.A i * Real.exp ((c / 2) * (S.sequence.target i).width)
        ≤ (TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
            Real.exp ((d : ℝ) * (profileLastTime S - τ) *
              (S.sequence.target i).width)) *
          TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
          Real.exp ((c / 2) * (S.sequence.target i).width) := hstep1
      _ = TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
          TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
          (Real.exp ((d : ℝ) * (profileLastTime S - τ) *
            (S.sequence.target i).width) *
            Real.exp ((c / 2) * (S.sequence.target i).width)) := by ring
      _ ≤ TrackD.sigma (regime.B i) (S.sequence.target i).width S.b τ *
          TrackD.testDeg (regime.B i) (S.sequence.target i).width τ / regime.A i *
          Real.exp (c * (S.sequence.target i).width) :=
        mul_le_mul_of_nonneg_left hexp_le hSTA_nonneg
  have hLower_cfg : regime.N i *
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ /
        regime.A i *
      Real.exp ((c / 2) * (S.sequence.target i).width) ≤
      profileDirectionRankTarget S i τ * Real.exp (c * (S.sequence.target i).width) := by
    simpa only [← hBcfg] using hLower
  have hConeLt : C * F.delta i *
      (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ + 1) <
      TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ *
        Real.exp ((c / 2) * (S.sequence.target i).width) := by
    have hT1_le : TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width τ + 1 ≤
        2 * TrackD.testDeg (TrackD.cfgB (regime.P i))
          (S.sequence.target i).width τ := by linarith
    have h2Cδ_lt : 2 * C * F.delta i <
        Real.exp ((c / 2) * (S.sequence.target i).width) := by
      have hδ_le : F.delta i ≤ 1 := hδi
      have hδ_pos : (0 : ℝ) < F.delta i := F.delta_pos i
      have h2Cδ_le : 2 * C * F.delta i ≤ 2 * C := by
        nlinarith [hC, hδ_le, hδ_pos]
      have h2C_lt : 2 * C < 2 * C + 1 := by linarith
      calc 2 * C * F.delta i ≤ 2 * C := h2Cδ_le
        _ < 2 * C + 1 := h2C_lt
        _ ≤ Real.exp ((c / 2) * (S.sequence.target i).width) := hAbsi
    calc C * F.delta i *
          (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ + 1)
        ≤ C * F.delta i * (2 * TrackD.testDeg (TrackD.cfgB (regime.P i))
            (S.sequence.target i).width τ) :=
          mul_le_mul_of_nonneg_left hT1_le (mul_nonneg hC.le (F.delta_pos i).le)
      _ = (2 * C * F.delta i) *
          TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ := by ring
      _ < Real.exp ((c / 2) * (S.sequence.target i).width) *
          TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ :=
        mul_lt_mul_of_pos_right h2Cδ_lt hTpos
      _ = TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ *
          Real.exp ((c / 2) * (S.sequence.target i).width) := by ring
  have hNApos : (0 : ℝ) < regime.N i / regime.A i :=
    div_pos hNpos hApos
  have hFinal : (C * F.delta i * regime.N i / regime.A i) *
      (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ + 1) <
      regime.N i * TrackD.testDeg (TrackD.cfgB (regime.P i))
        (S.sequence.target i).width τ / regime.A i *
        Real.exp ((c / 2) * (S.sequence.target i).width) := by
    have heq1 : (C * F.delta i * regime.N i / regime.A i) *
        (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ + 1) =
        (regime.N i / regime.A i) * (C * F.delta i *
          (TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ + 1)) := by ring
    have heq2 : regime.N i * TrackD.testDeg (TrackD.cfgB (regime.P i))
          (S.sequence.target i).width τ / regime.A i *
          Real.exp ((c / 2) * (S.sequence.target i).width) =
        (regime.N i / regime.A i) * (TrackD.testDeg (TrackD.cfgB (regime.P i))
            (S.sequence.target i).width τ *
          Real.exp ((c / 2) * (S.sequence.target i).width)) := by ring
    rw [heq1, heq2]
    exact mul_lt_mul_of_pos_left hConeLt hNApos
  exact hFinal.trans_le hLower_cfg
theorem covered_row_direction_rank_upper (C : ProjectiveFamily.Family d)
    (hC : TrackD.IsDirectionalFamily C) (p : RPoint d) (Q : Finset (RPoint d))
    (hQ : ∀ q ∈ Q, TrackD.DirIn C p q) (L : ℕ) :
    (rowDirectionRank (TrackD.toC p) Q L : ℝ) ≤
      (ProjectiveFamily.degree C : ℝ) * (L + 1 : ℝ) := by
  classical
  have hPure : ProjectiveFamily.IsPure C 1 := by
    intro V hV
    obtain ⟨hirr, hdim, _⟩ := hC V hV
    exact ⟨hirr, hdim⟩
  have hSub : rowDirections (TrackD.toC p) Q ⊆ (ProjectiveFamily.locus C).points := by
    intro z hz
    obtain ⟨q, hq, h, rfl⟩ := hz
    obtain ⟨h', hmem⟩ := hQ q hq
    have heq : radialProjection (TrackD.toC p) (TrackD.toC q) h =
        radialProjection (TrackD.toC p) (TrackD.toC q) h' := rfl
    rw [heq] at *
    have hmem' : radialProjection (TrackD.toC p) (TrackD.toC q) h' ∈
        ⋃ γ ∈ C, γ.points := by
      simpa only [TrackD.familyPoints] using hmem
    have hlocus := ProjectiveFamily.points_locus C
    rw [hlocus]
    exact hmem'
  have hLe : rowDirectionRank (TrackD.toC p) Q L ≤
      (ProjectiveFamily.locus C).hilbert L :=
    row_direction_rank_le _ _ _ hSub L
  have hUpperQ : ((ProjectiveFamily.hilbert C L : ℕ) : ℚ) ≤
      ProjectiveFamily.degree C * (((L + 1).choose 1 : ℕ) : ℚ) := by
    have h := TrackA.poly_hilbert_projective_upper C 1 hPure L
    simpa only [Nat.add_comm L 1] using h
  have hChoose : ((L + 1).choose 1 : ℕ) = L + 1 := Nat.choose_one_right _
  have hRankQ : ((rowDirectionRank (TrackD.toC p) Q L : ℕ) : ℚ) ≤
      ((ProjectiveFamily.hilbert C L : ℕ) : ℚ) := by
    have h' : rowDirectionRank (TrackD.toC p) Q L ≤ ProjectiveFamily.hilbert C L := by
      simpa only [ProjectiveFamily.hilbert] using hLe
    exact_mod_cast h'
  have hChainQ : ((rowDirectionRank (TrackD.toC p) Q L : ℕ) : ℚ) ≤
      ProjectiveFamily.degree C * (((L + 1).choose 1 : ℕ) : ℚ) :=
    hRankQ.trans hUpperQ
  rw [hChoose] at hChainQ
  have hChainR : ((rowDirectionRank (TrackD.toC p) Q L : ℕ) : ℝ) ≤
      (ProjectiveFamily.degree C : ℝ) * ((L + 1 : ℕ) : ℝ) := by
    exact_mod_cast hChainQ
  simpa only [Nat.cast_add, Nat.cast_one] using hChainR
theorem exists_dense_physical_graph_row (X Y : Finset (RPoint d))
    (Γ : Finset (RPoint d × RPoint d)) (hΓ : Γ ⊆ X ×ˢ Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) (ρ : ℝ) (hρ : 0 < ρ)
    (hdense : ρ * (X.card : ℝ) * Y.card ≤ Γ.card) :
    ∃ p ∈ X, ρ * (Y.card : ℝ) ≤ ((Y.filter (fun q => (p, q) ∈ Γ)).card : ℝ) := by
  classical
  by_contra hneg
  push Not at hneg
  have hlt : ∀ p ∈ X,
      ((Y.filter (fun q => (p, q) ∈ Γ)).card : ℝ) < ρ * (Y.card : ℝ) :=
    fun p hp => hneg p hp
  have hsum_nat : ∑ p ∈ X, (Y.filter (fun q => (p, q) ∈ Γ)).card = Γ.card := by
    have hdisj : Set.PairwiseDisjoint (↑X : Set (RPoint d))
        (fun p => Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p)) := by
      intro p _ q _ hne
      apply Finset.disjoint_left.mpr
      intro pq h1 h2
      obtain ⟨_, h1eq⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, h2eq⟩ := Finset.mem_filter.mp h2
      exact hne (h1eq.symm.trans h2eq)
    have hcover : Γ = X.biUnion (fun p => Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p)) := by
      ext pq
      constructor
      · intro hpq
        have hmem := hΓ hpq
        rw [Finset.mem_product] at hmem
        exact Finset.mem_biUnion.mpr ⟨pq.1, hmem.1, Finset.mem_filter.mpr ⟨hpq, rfl⟩⟩
      · intro hpq
        obtain ⟨p, _, hmem⟩ := Finset.mem_biUnion.mp hpq
        exact (Finset.mem_filter.mp hmem).1
    have hcard_eq : ∀ p ∈ X, (Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p)).card =
        (Y.filter (fun q => (p, q) ∈ Γ)).card := by
      intro p hp
      have himg : Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p) =
          (Y.filter (fun q => (p, q) ∈ Γ)).image (fun q => (p, q)) := by
        ext pq
        constructor
        · intro hmem
          obtain ⟨hmemΓ, hfst⟩ := Finset.mem_filter.mp hmem
          have hmemXY := hΓ hmemΓ
          rw [Finset.mem_product] at hmemXY
          have hpq_eq : pq = (p, pq.2) := by
            obtain ⟨a, b⟩ := pq
            simp at hfst ⊢
            rw [hfst]
          rw [hpq_eq]
          apply Finset.mem_image.mpr
          refine ⟨pq.2, ?_, rfl⟩
          rw [Finset.mem_filter]
          constructor
          · exact hmemXY.2
          · have : (p, pq.2) ∈ Γ := hpq_eq ▸ hmemΓ
            exact this
        · intro hmem
          obtain ⟨q, hqmem, rfl⟩ := Finset.mem_image.mp hmem
          rw [Finset.mem_filter] at hqmem
          obtain ⟨_, hqΓ⟩ := hqmem
          exact Finset.mem_filter.mpr ⟨hqΓ, rfl⟩
      rw [himg]
      exact Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)
    have hbiUnion_card : (X.biUnion (fun p => Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p))).card =
        ∑ p ∈ X, (Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p)).card :=
      Finset.card_biUnion hdisj
    rw [← hcover, hbiUnion_card] at *
    have : ∑ p ∈ X, (Y.filter (fun q => (p, q) ∈ Γ)).card =
        ∑ p ∈ X, (Γ.filter (fun pq : RPoint d × RPoint d => pq.1 = p)).card := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hcard_eq p hp]
    rw [this]
  have hsum_real : (∑ p ∈ X, ((Y.filter (fun q => (p, q) ∈ Γ)).card : ℝ)) =
      (Γ.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hsum_lt : (∑ p ∈ X, ((Y.filter (fun q => (p, q) ∈ Γ)).card : ℝ)) <
      (∑ _p ∈ X, ρ * (Y.card : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hX hlt
  rw [hsum_real] at hsum_lt
  have hsum_eq : (∑ _p ∈ X, ρ * (Y.card : ℝ)) = ρ * (X.card : ℝ) * Y.card := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum_eq] at hsum_lt
  linarith
theorem profile_batch_row_facts {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (S : LimitingSeparatedProfile regime)
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i})
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε)
    (i : ℕ) (p : RPoint d) (Q : Finset (RPoint d)) (hQ : Q.Nonempty)
    (hedges : ∀ q ∈ Q, (p, q) ∈ profileBatchGraph H i) (ρ : ℝ)
    (hdense : ρ * (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q.card) :
    p ∈ regime.P i ∧ DenseSurvivingDirectionRow H i (TrackD.toC p) Q ρ ∧
      (∀ q ∈ Q, TrackD.DirIn (F.family i p) p q) := by
  classical
  obtain ⟨q0, hq0⟩ := hQ
  have hmem0 := hedges q0 hq0
  rw [profileBatchGraph, Finset.mem_filter] at hmem0
  obtain ⟨hterm0, hgood0⟩ := hmem0
  have hterm_mem := (mem_terminalSelectedGraph T i p q0).mp hterm0
  obtain ⟨hp_pool, _, hinc0, _⟩ := hterm_mem
  have hsource_pool : TrackD.poolPts (T.sources i) = (S.sequence.source i).pts := by
    rw [hsource i]
    simp [TrackD.poolPts]
  have htarget_pool : TrackD.poolPts (T.targets i) = (S.sequence.target i).pts := by
    rw [htarget i]
    simp [TrackD.poolPts]
  have hp_src : p ∈ (S.sequence.source i).pts := by
    rwa [hsource_pool] at hp_pool
  have hp_P : p ∈ regime.P i := (S.sequence.base_good i).1.subset hp_src
  have hQ_sub : Q ⊆ (S.sequence.target i).pts := by
    intro q hq
    have hmem := hedges q hq
    rw [profileBatchGraph, Finset.mem_filter] at hmem
    obtain ⟨hterm, _⟩ := hmem
    have hmemT := (mem_terminalSelectedGraph T i p q).mp hterm
    obtain ⟨_, hq_pool, _, _⟩ := hmemT
    rwa [htarget_pool] at hq_pool
  have hp_image : TrackD.toC p ∈ (S.sequence.source i).pts.image TrackD.toC :=
    Finset.mem_image.mpr ⟨p, hp_src, rfl⟩
  have hcenters_eq : (fun i => (S.sequence.source i).pts.image TrackD.toC) i =
      (S.sequence.source i).pts.image TrackD.toC := rfl
  have hp_notbad : TrackD.toC p ∉ H.batch.badCenters i := hgood0.1
  have hneq : ∀ q ∈ Q, TrackD.toC q ≠ TrackD.toC p := by
    intro q hq
    have hmem := hedges q hq
    rw [profileBatchGraph, Finset.mem_filter] at hmem
    obtain ⟨hterm, _⟩ := hmem
    have hmemT := (mem_terminalSelectedGraph T i p q).mp hterm
    obtain ⟨_, _, hinc, _⟩ := hmemT
    obtain ⟨hne, _, _, _⟩ := hinc
    exact fun heq => hne ((profile_toC_injective heq).symm)
  have hsurvives : ∀ q ∈ Q, TrackD.toC q ∉ batchBadTargets
      (fun a => H.data (plateau a))
      (fun i => (S.sequence.target i).pts.image TrackD.toC) H.batch.bad i (TrackD.toC p) := by
    intro q hq hbad
    have hmem := hedges q hq
    rw [profileBatchGraph, Finset.mem_filter] at hmem
    obtain ⟨_, hgood⟩ := hmem
    apply hgood.2
    have hq_image : TrackD.toC q ∈ (S.sequence.target i).pts.image TrackD.toC := by
      have hq_src : q ∈ (S.sequence.target i).pts := hQ_sub hq
      exact Finset.mem_image.mpr ⟨q, hq_src, rfl⟩
    have hp_c : TrackD.toC p ∈ (S.sequence.source i).pts.image TrackD.toC := hp_image
    rw [batchBadPairs, Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨hp_c, hq_image⟩, ?_⟩
    rw [batchBadTargets, Finset.mem_filter] at hbad
    obtain ⟨_, a, ha⟩ := hbad
    exact ⟨a, ha⟩
  have hDir : ∀ q ∈ Q, TrackD.DirIn (F.family i p) p q := by
    intro q hq
    have hmem := hedges q hq
    rw [profileBatchGraph, Finset.mem_filter] at hmem
    obtain ⟨hterm, _⟩ := hmem
    have hmemT := (mem_terminalSelectedGraph T i p q).mp hterm
    obtain ⟨_, _, hinc, _⟩ := hmemT
    obtain ⟨_, hdir, _, _⟩ := hinc
    exact hdir
  refine ⟨hp_P, ⟨hp_image, hp_notbad, hQ_sub, hneq, hsurvives, hdense⟩, hDir⟩
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.SeparatedEndpoint
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
theorem strict_separated_endpoint_contradiction {α : Type*} [Fintype α]
    {F : ConeCoverageSequence regime} (T : SelectedProfileSequence F)
    (S : LimitingSeparatedProfile regime)
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i})
    {plateau : α → ProfilePlateau S} {kind : α → DepthRateKind} {ε : α → ℝ}
    (H : ProfileDepthBatchData T S plateau kind ε) (c τ : ℝ) (hc : 0 < c)
    (hτ : τ < profileLastTime S)
    (hgap : (d : ℝ) * (profileLastTime S - τ) < c / 2)
    (hrank : DirectionRowRankMargin H τ c) : False := by
  classical
  obtain ⟨hgraph, _, _⟩ := selected_profile_batch_graph T S hsource htarget H
  have hρ : 0 < (1 / 8 : ℝ) := by norm_num
  have hdominates := endpoint_rank_target_dominates_cones F S 1 c τ
    (by norm_num) hc hτ hgap
  obtain ⟨i, hgraph_i, hrank_i, hdominates_i, htest_i⟩ :=
    (hgraph.and ((hrank (1 / 8) hρ).and
      (hdominates.and (target_test_degree S τ)))).exists
  let X := (S.sequence.source i).pts
  let Y := (S.sequence.target i).pts
  let Γ := profileBatchGraph H i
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
    have hpX : pq.1 ∈ X := by
      simpa only [hsource i, TrackD.poolPts, Finset.singleton_biUnion] using hp
    have hqY : pq.2 ∈ Y := by
      simpa only [htarget i, TrackD.poolPts, Finset.singleton_biUnion] using hq
    exact Finset.mem_product.mpr ⟨hpX, hqY⟩
  have hgraph' : (1 / 8 : ℝ) * (X.card : ℝ) * Y.card ≤ Γ.card := by
    simpa only [Finset.card_image_of_injective _ profile_toC_injective] using hgraph_i
  obtain ⟨p, hpX, hrowDense⟩ :=
    exists_dense_physical_graph_row X Y Γ hΓ hX hY (1 / 8) hρ hgraph'
  let Q := Y.filter (fun q => (p, q) ∈ Γ)
  have hQ : Q.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos hρ hYpos).trans_le hrowDense)
  have hedges : ∀ q ∈ Q, (p, q) ∈ profileBatchGraph H i :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hrowDenseC : (1 / 8 : ℝ) *
      (((S.sequence.target i).pts.image TrackD.toC).card : ℝ) ≤ Q.card := by
    simpa only [Finset.card_image_of_injective _ profile_toC_injective] using hrowDense
  obtain ⟨hpP, hrow, hcovered⟩ := profile_batch_row_facts T S hsource htarget H
    i p Q hQ hedges (1 / 8) hrowDenseC
  let x := TrackD.testDeg (TrackD.cfgB (regime.P i)) (S.sequence.target i).width τ
  let L : ℕ := ⌊x⌋₊
  have hlower := hrank_i (TrackD.toC p) Q hrow
  have hupper := covered_row_direction_rank_upper (F.family i p)
    (F.directional i p hpP) p Q hcovered L
  have hfloor : (L : ℝ) ≤ x := Nat.floor_le (by dsimp [x]; linarith)
  have hLp : (L + 1 : ℝ) ≤ x + 1 := by linarith
  have hxp : 0 ≤ x + 1 := by dsimp [x]; linarith
  have hdegreeQ : 0 ≤ ProjectiveFamily.degree (F.family i p) := by
    unfold ProjectiveFamily.degree
    exact Finset.sum_nonneg (fun V _ => projective_degree_nonneg V)
  have hdegreeR : 0 ≤ (ProjectiveFamily.degree (F.family i p) : ℝ) := by
    exact_mod_cast hdegreeQ
  have hcontradiction : (rowDirectionRank (TrackD.toC p) Q L : ℝ) <
      profileDirectionRankTarget S i τ * Real.exp (c * (S.sequence.target i).width) := by
    calc
      _ ≤ (ProjectiveFamily.degree (F.family i p) : ℝ) * (L + 1 : ℝ) := hupper
      _ ≤ (ProjectiveFamily.degree (F.family i p) : ℝ) * (x + 1) :=
        mul_le_mul_of_nonneg_left hLp hdegreeR
      _ ≤ (F.delta i * regime.N i / regime.A i) * (x + 1) :=
        mul_le_mul_of_nonneg_right (F.degree i p hpP) hxp
      _ < _ := by simpa only [one_mul, x] using hdominates_i
  exact (not_lt_of_ge hlower) hcontradiction
theorem separated_profile_forces_narrow_final_curve {F : ConeCoverageSequence regime}
    (T : SelectedProfileSequence F) (S : LimitingSeparatedProfile regime)
    (hsource : ∀ i, T.sources i = {S.sequence.source i})
    (htarget : ∀ i, T.targets i = {S.sequence.target i}) :
    Tendsto (fun i => (S.sequence.source i).width / (S.sequence.target i).width)
      atTop (𝓝 0) ∧
    S.b ⟨(d - 1) - 1, by have := regime.dimension_ge_three; omega⟩ <
      S.b ⟨d - 1, by have := regime.dimension_ge_three; omega⟩ := by
  classical
  letI : Fintype (ProfilePlateau S) := by
    unfold ProfilePlateau
    infer_instance
  obtain ⟨c, ε, kind, hc, hε, hallowed, hmargin⟩ := separated_direction_rank_margin S
  obtain ⟨H⟩ := selected_profile_depth_batch T S hsource htarget
    (id : ProfilePlateau S → ProfilePlateau S) kind (fun _ => ε)
    (fun _ => hε) hallowed
  obtain ⟨u, hu⟩ := exists_final_open_plateau S
  have hnot : ¬ StrictPlateauEligible S u := by
    intro heligible
    obtain ⟨τ, hleft, hright, hgap⟩ := exists_final_testing_time S u hu c hc
    have hrank := hmargin (ProfilePlateau S) id (fun v => ⟨v, rfl⟩) H u
      heligible τ ⟨hleft, hright⟩
    apply strict_separated_endpoint_contradiction T S hsource htarget H c τ hc
      (by simpa only [hu] using hright) hgap hrank
  have hwide : ¬ Tendsto (fun i => (S.sequence.target i).width /
      (S.sequence.source i).width) atTop (𝓝 0) := fun h => hnot (Or.inr h)
  have hnarrow := S.sequence.separated.resolve_right hwide
  have hindex : u.val.val = d - 1 := by
    have hnonfinal : ¬ u.val.val + 1 < d := fun h => hnot (Or.inl h)
    have := u.val.isLt
    omega
  have hfin : u.val = (⟨d - 1, by have := regime.dimension_ge_three; omega⟩ : Fin d) :=
    Fin.ext hindex
  refine ⟨hnarrow, ?_⟩
  simpa only [hfin] using u.property.2
end
end DistinctDistances.SparseCones
end

-- DistinctDistances.TrackE.CoveringEnvelopeInputs
noncomputable section
namespace DistinctDistances.SparseCones
open Filter
open scoped Topology BigOperators Classical
noncomputable section
variable {d : ℕ} {regime : Regime d}
def coveringDirectionEnvelope (C : ProjectiveFamily.Family d) (L : ℕ) :
    ProjectiveVariety d :=
  (Bridges.projective_envelope d (ProjectiveFamily.locus C).points L).choose
structure CoveringEnvelopeComponents (C : ProjectiveFamily.Family d) (L : ℕ) where
  components : ProjectiveFamily.Family d
  spec : ∀ V ∈ components,
    V.IsIrreducible ∧ V.IsComponentOf (coveringDirectionEnvelope C L) ∧ V.dimension ≤ d
  locus : ProjectiveFamily.locus components = coveringDirectionEnvelope C L
  defined : ProjectiveFamily.ComponentsDefinedInDegree components L
def coveringEnvelopeLargeLabels {C : ProjectiveFamily.Family d} {L : ℕ}
    (G : CoveringEnvelopeComponents C L) (p : Point d) (Q : Finset (RPoint d)) :
    Finset (RPoint d) :=
  Q.filter fun q => ∃ h : TrackD.toC q ≠ p, ∃ V ∈ G.components,
    2 ≤ V.dimension ∧ radialProjection p (TrackD.toC q) h ∈ V.points
theorem covering_direction_envelope_rank (C : ProjectiveFamily.Family d) (L : ℕ) :
    (coveringDirectionEnvelope C L).hilbert L = ProjectiveFamily.hilbert C L := by
  classical
  let T := (ProjectiveFamily.locus C).points
  let E := Bridges.homogeneousEquations T L
  let V := coveringDirectionEnvelope C L
  let W := ProjectiveFamily.locus C
  have hspec := (Bridges.projective_envelope d T L).choose_spec
  have hVpoints : V.points = {z | ∀ f ∈ E, MvPolynomial.eval z.rep f = 0} := hspec.1
  have hTsub : T ⊆ V.points := by
    intro p hp
    rw [hVpoints]
    intro f hf
    have hrep : p.rep ∈ ProjectiveVariety.nonzeroRepresentatives T := by
      refine ⟨p.rep_nonzero, ?_⟩
      simpa [Projectivization.mk_rep] using hp
    have hvan := hf.2 p.rep hrep
    simpa [Projectivization.mk_rep] using hvan
  have hrep_sub : ProjectiveVariety.nonzeroRepresentatives T ⊆
      ProjectiveVariety.nonzeroRepresentatives V.points := by
    intro v hv
    obtain ⟨hv0, hp⟩ := hv
    exact ⟨hv0, hTsub hp⟩
  have hIdeal_le : V.ideal ≤ W.ideal := by
    have hVeq2 : V.ideal = ProjectiveVariety.vanishingIdeal V.points :=
      (ProjectiveVariety.vanishingIdeal_points V).symm
    have hWeq : W.ideal = ProjectiveVariety.vanishingIdeal T :=
      (ProjectiveVariety.vanishingIdeal_points W).symm
    rw [hVeq2, hWeq]
    exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrep_sub
  have hmem : ∀ f : Poly d, f.IsHomogeneous L → (f ∈ W.ideal ↔ f ∈ V.ideal) := by
    intro f hf
    constructor
    · intro hfW
      have hvan : ∀ v ∈ ProjectiveVariety.nonzeroRepresentatives T,
          MvPolynomial.eval v f = 0 := by
        have hmem2 : f ∈ ProjectiveVariety.vanishingIdeal T := by
          have hWeq2 : W.ideal = ProjectiveVariety.vanishingIdeal T :=
            (ProjectiveVariety.vanishingIdeal_points W).symm
          rw [hWeq2] at hfW
          exact hfW
        intro v hv
        have hae := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem2) v hv
        simpa [MvPolynomial.aeval_eq_eval] using hae
      exact (hspec.2.1 f hf).mpr hvan
    · intro hfV
      exact hIdeal_le hfV
  have hfin := TrackA.quotientSection_finrank_eq_of_homogeneous_agreement
    V.ideal W.ideal hIdeal_le L hmem
  have hfam : ProjectiveFamily.hilbert C L = W.hilbert L := rfl
  rw [hfam]
  show V.hilbert L = W.hilbert L
  simpa [ProjectiveVariety.hilbert, ProjectiveVariety.restrictionSpace] using hfin
theorem exists_covering_envelope_components (hd : 3 ≤ d)
    (C : ProjectiveFamily.Family d) (L : ℕ) :
    Nonempty (CoveringEnvelopeComponents C L) := by
  classical
  let E := Bridges.homogeneousEquations (ProjectiveFamily.locus C).points L
  let V := coveringDirectionEnvelope C L
  have hspec := (Bridges.projective_envelope d (ProjectiveFamily.locus C).points L).choose_spec
  have hpoints : V.points = {z | ∀ f ∈ E, MvPolynomial.eval z.rep f = 0} := hspec.1
  obtain ⟨F, hF, hlocus⟩ := Bridges.homogeneous_envelope_carriers d hd L E
    (fun f hf => hf.1) V hpoints
  have hdefined : ProjectiveFamily.ComponentsDefinedInDegree F L := by
    refine ⟨E, ?_, ?_⟩
    · intro f hf
      exact ⟨L, le_rfl, hf.1⟩
    · intro W hW
      exact hspec.2.2 W (hF W hW).2.1
  exact ⟨⟨F, hF, hlocus, hdefined⟩⟩
theorem covering_large_labels_dimension_group (hd : 2 ≤ d)
    {C : ProjectiveFamily.Family d} {L : ℕ} (G : CoveringEnvelopeComponents C L)
    (p : Point d) (Q : Finset (RPoint d)) :
    ∃ h : ℕ, 2 ≤ h ∧ h ≤ d ∧ ∃ Q' : Finset (RPoint d),
      Q' ⊆ coveringEnvelopeLargeLabels G p Q ∧
      ((coveringEnvelopeLargeLabels G p Q).card : ℝ) ≤ (d + 1 : ℝ) * Q'.card ∧
      rowDirections p Q' ⊆ (ProjectiveFamily.locus (envelopeDimensionPart G.components h)).points := by
  classical
  let Large := coveringEnvelopeLargeLabels G p Q
  have hmem_large : ∀ q ∈ Large, ∃ V ∈ G.components,
      2 ≤ V.dimension ∧ V.dimension ≤ d ∧
      ∃ h : TrackD.toC q ≠ p, radialProjection p (TrackD.toC q) h ∈ V.points := by
    intro q hq
    obtain ⟨_, h, V, hV, hdim, hpt⟩ := Finset.mem_filter.mp hq
    exact ⟨V, hV, hdim, (G.spec V hV).2.2, h, hpt⟩
  have hex : ∀ q : {q // q ∈ Large}, ∃ V ∈ G.components,
      2 ≤ V.dimension ∧ V.dimension ≤ d ∧
      ∃ h : TrackD.toC q.val ≠ p, radialProjection p (TrackD.toC q.val) h ∈ V.points := by
    intro q
    exact hmem_large q.val q.property
  choose V hVmem hdim_ge hdim_le hpt using hex
  let f : RPoint d → ℕ := fun q =>
    if h : q ∈ Large then (V ⟨q, h⟩).dimension else 2
  have hf : ∀ q ∈ Large, 2 ≤ f q ∧ f q ≤ d := by
    intro q hq
    have heq : f q = (V ⟨q, hq⟩).dimension := dif_pos hq
    rw [heq]
    exact ⟨hdim_ge ⟨q, hq⟩, hdim_le ⟨q, hq⟩⟩
  obtain ⟨h, hlh, hhd, hcard⟩ := finite_dimension_row_pigeonhole Large f 2 hd hf
  let Q' := Large.filter (fun q => f q = h)
  refine ⟨h, hlh, hhd, Q', Finset.filter_subset _ _, hcard, ?_⟩
  intro z hz
  obtain ⟨q, hq, hneq, rfl⟩ := hz
  have hqLarge : q ∈ Large := (Finset.mem_filter.mp hq).1
  have hfh : f q = h := (Finset.mem_filter.mp hq).2
  have hVhV : V ⟨q, hqLarge⟩ ∈ G.components := hVmem ⟨q, hqLarge⟩
  have hdim_eq : (V ⟨q, hqLarge⟩).dimension = h := by
    have heq : f q = (V ⟨q, hqLarge⟩).dimension := dif_pos hqLarge
    rw [heq] at hfh
    exact hfh
  have hVpart : V ⟨q, hqLarge⟩ ∈ envelopeDimensionPart G.components h := by
    rw [envelopeDimensionPart, Finset.mem_filter]
    exact ⟨hVhV, hdim_eq⟩
  obtain ⟨hnep, hmem⟩ := (hpt ⟨q, hqLarge⟩)
  have hsame : radialProjection p (TrackD.toC q) hneq =
      radialProjection p (TrackD.toC q) hnep := rfl
  have hzV : radialProjection p (TrackD.toC q) hneq ∈ (V ⟨q, hqLarge⟩).points := by
    rw [hsame]
    exact hmem
  have hlocus := ProjectiveFamily.points_locus (envelopeDimensionPart G.components h)
  rw [hlocus]
  exact Set.mem_iUnion.mpr ⟨V ⟨q, hqLarge⟩,
    Set.mem_iUnion.mpr ⟨hVpart, hzV⟩⟩
end
end DistinctDistances.SparseCones
end
