import Mathlib
import Conjectures.Erdos.P1083.Part092
import Conjectures.Erdos.P1083.Part093

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackD.Profiles.PartitionConstruction
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
theorem partition_construct_small (d : ℕ) (hd : 0 < d) (θ ξ K s₀ : ℝ)
    (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 2) (hξ : 0 < ξ) (hK : 1 ≤ K) :
    ∃ η > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ P : Finset (Pt d), N₀ ≤ P.card → cfgM P ≤ η * cfgA P →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ η → ∃ Q : Partition d, Q.Good P δ θ ξ K s₀ := by
  classical
  obtain ⟨G, hG, grid, s₁, hs₁, hgrid, hfirst, hlast, hupper, hmesh, hparameters⟩ :=
    partition_uniform_window_parameters d θ ξ K hθ hξ
  let C : ℝ := (G * d : ℕ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  obtain ⟨u₀, hu₀, hloss⟩ := partition_fixed_grid_loss C θ hC hθ
  let t : ℝ := max 1 (max s₀ (max s₁ u₀))
  have htone : 1 ≤ t := le_max_left _ _
  have ht : 0 < t := zero_lt_one.trans_le htone
  have hs₀t : s₀ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have hs₁t : s₁ ≤ t := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hu₀t : u₀ ≤ t := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let η : ℝ := min (1 / 3) (θ * Real.exp (-6 * t))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₀, hN₀, hsample⟩ := partition_sample_width d hd t ht
  choose weights hcontrols hgap hmult using hparameters
  refine ⟨η, hη, N₀, hN₀, ?_⟩
  intro P hP hM δ hδ hδη
  obtain ⟨hN, hB, hb⟩ := hsample P hP
  have hBpos : 0 < cfgB P := by linarith
  have hAnonneg : 0 ≤ cfgA P := by unfold cfgA; positivity
  have hMsmall : cfgM P ≤ (1 / 3) * cfgA P :=
    hM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hAnonneg)
  let b : ℝ := Real.log (cfgB P)
  have hbt : t ≤ b := by dsimp [b]; linarith
  have hbthreshold : s₁ ≤ b := hs₁t.trans hbt
  let π : CutPath d := ⟨fun _ => 0, fun _ => 0⟩
  have hentry := partition_initial_entry P π θ ξ K hθ hK hB hMsmall
    (hcontrols b hbthreshold).multiplier
  obtain ⟨n, hterminalLow, hterminalHigh, hprevious⟩ := partition_dyadic_stop b t ht hbt
  let s : ℕ → ℝ := fun i => b / 2 ^ i
  let error : ℕ → ℝ := fun i =>
    C * Real.exp (-(s i) ^ ((1 : ℝ) / 10) / 2) +
      Real.exp (-(s i) ^ ((1 : ℝ) / 3))
  let state : ℕ → Finset (Pt d) → Prop := fun i U =>
    Nonempty (PartitionWindowEntry P U θ ξ K (s i) π)
  let good : ℕ → Piece d → Prop := fun i X => PieceGood P θ ξ K X ∧ X.width = s i
  have hsnext : ∀ i : ℕ, s (i + 1) = s i / 2 := by
    intro i
    simp only [s, pow_succ, div_div]
  have hstartState : state 0 P := by simpa [state, s] using hentry
  have hstep : ∀ i < n, ∀ U : Finset (Pt d), state i U →
      ∃ (V : Finset (Pt d)) (pl : Finset (Piece d)), state (i + 1) V ∧ V ⊆ U ∧
        (∀ X ∈ pl, good i X ∧ X.pts ⊆ U) ∧
        (pl : Set (Piece d)).PairwiseDisjoint Piece.pts ∧
        (∀ X ∈ pl, Disjoint X.pts V) ∧
        (U.card : ℝ) - V.card - (∑ X ∈ pl, (X.pts.card : ℝ)) ≤ cfgN P * error i := by
    intro i hi U hU
    obtain ⟨entry⟩ := hU
    have hwide : s₁ ≤ s i := hs₁t.trans (by have h := hprevious i hi; dsimp [s]; linarith)
    have hspos : 0 ≤ s i := (show (0 : ℝ) ≤ 1 by norm_num).trans
      (hs₁.trans hwide)
    let ε : ℝ := C * Real.exp (-(s i) ^ ((1 : ℝ) / 10) / 2)
    have hε : 0 ≤ ε := mul_nonneg hC (Real.exp_nonneg _)
    have herror : partitionEventTail
        (fun k => Real.exp (-weights (s i) hwide k / 2)) 0 ≤ ε :=
      partition_event_error_bound (weights (s i) hwide) ((s i) ^ ((1 : ℝ) / 10))
        (hcontrols (s i) hwide).weights
    have hL : 1 ≤ ⌊testDeg (cfgB P) (s i) (1 / 2)⌋₊ := by
      apply (Nat.le_floor_iff (mul_nonneg hBpos.le (Real.exp_nonneg _))).mpr
      have hexp : 1 ≤ Real.exp ((1 / 2 : ℝ) * s i) := Real.one_le_exp_iff.mpr (by positivity)
      norm_num only [Nat.cast_one]
      calc
        (1 : ℝ) ≤ cfgB P := hB.le
        _ ≤ cfgB P * Real.exp ((1 / 2 : ℝ) * s i) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hBpos.le
    obtain ⟨V, pl, hentryV, hVU, hgood, hdisj, hnext, hdiscard⟩ :=
      partition_window_advance P U θ ξ K (s i) ε π entry hd hθ hθsmall hξ hK hN
        ⟨i, rfl⟩ hG grid hgrid hfirst hlast hupper hmesh (weights (s i) hwide)
        (hcontrols (s i) hwide) herror hL (hgap (s i) hwide) (hmult (s i) hwide)
    refine ⟨V, pl, ?_, hVU, ?_, hdisj, hnext, ?_⟩
    · dsimp only [state]
      rw [hsnext]
      exact hentryV
    · intro X hX
      exact ⟨⟨(hgood X hX).1, (hgood X hX).2.1⟩, (hgood X hX).2.2⟩
    · have hUcard : (U.card : ℝ) ≤ cfgN P := by
        unfold cfgN
        exact_mod_cast Finset.card_le_card entry.subset
      apply hdiscard.trans
      calc
        _ ≤ ε * cfgN P + cfgN P * Real.exp (-(s i) ^ ((1 : ℝ) / 3)) :=
          (add_le_add) (mul_le_mul_of_nonneg_left hUcard hε) le_rfl
        _ = cfgN P * error i := by dsimp [error, ε]; ring
  obtain ⟨remaining, pieces, hstart, hfinal, hstates, hsteps⟩ :=
    partition_iterate_window_steps n P state Piece.pts good
      (fun i => cfgN P * error i) hstartState hstep
  obtain ⟨entry⟩ := hfinal
  let u : ℝ := s n
  let L : ℕ := ⌊testDeg (cfgB P) u (1 + θ / 2)⌋₊
  have hu : 0 ≤ u := ht.le.trans hterminalLow
  have htest : 0 ≤ testDeg (cfgB P) u (1 + θ / 2) := mul_nonneg hBpos.le (Real.exp_nonneg _)
  have hcore : CoreIsolated (remaining n) L := by
    apply partition_exact_isolation_core (remaining n) entry.equations L _ entry.isolate
    intro f hf
    exact (Nat.le_floor_iff htest).mpr (entry.degree f hf)
  have hLbound : (L : ℝ) ≤ cfgB P * Real.exp (3 * t) :=
    partition_final_core_degree (cfgB P) u t θ L hBpos.le hu ht.le
      hterminalHigh.le hθsmall (Nat.floor_le htest)
  have hsmall : δ * Real.exp (6 * t) ≤ θ := by
    have hδbound : δ ≤ θ * Real.exp (-6 * t) := hδη.trans (min_le_right _ _)
    calc
      _ ≤ (θ * Real.exp (-6 * t)) * Real.exp (6 * t) :=
        mul_le_mul_of_nonneg_right hδbound (Real.exp_nonneg _)
      _ = θ := by rw [mul_assoc, ← Real.exp_add]; simp
  have hdegree : δ * cfgN P / cfgA P * (L : ℝ) ^ 2 ≤ θ * cfgN P := by
    rw [partition_cfgA_eq_sq P]
    exact partition_core_energy (cfgN P) (cfgB P) δ L t θ hN.le hBpos hδ
      (Nat.cast_nonneg L) hLbound hsmall
  have herror : (∑ i ∈ Finset.range n, error i) ≤ θ := by
    simpa only [error, s] using hloss b n (hu₀t.trans hterminalLow)
  apply partition_chain_partition P n L remaining pieces error δ θ ξ K s₀ hN hstart
    (fun i hi => (hsteps i hi).1) _ (fun i hi => (hsteps i hi).2.2.1)
    (fun i hi => (hsteps i hi).2.2.2.1) hcore hdegree
    (fun i hi => (hsteps i hi).2.2.2.2) herror
  intro i hi X hX
  have hgoodX := (hsteps i hi).2.1 X hX
  refine ⟨hgoodX.1.1, ?_, hgoodX.2⟩
  rw [hgoodX.1.2]
  have h := hprevious i hi
  dsimp [s]
  linarith
theorem partition_construct_all (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∀ K ≥ 1, ∀ s₀ : ℝ, ∃ η > 0, ∃ N₀ : ℕ,
      ∀ P : Finset (Pt d), N₀ ≤ P.card → cfgM P ≤ η * cfgA P →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ η → ∃ Q : Partition d, Q.Good P δ θ ξ K s₀ := by
  intro θ hθ ξ hξ K hK s₀
  let θ₁ : ℝ := min θ (1 / 4)
  have hθ₁ : 0 < θ₁ := by dsimp [θ₁]; positivity
  have hθ₁small : θ₁ ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hθ₁θ : θ₁ ≤ θ := min_le_left _ _
  obtain ⟨η, hη, N₀, hN₀, hconstruct⟩ := partition_construct_small d (by omega)
    θ₁ ξ K s₀ hθ₁ hθ₁small hξ hK
  refine ⟨η, hη, N₀, ?_⟩
  intro P hP hM δ hδ hδη
  obtain ⟨Q, hQ⟩ := hconstruct P hP hM δ hδ hδη
  have hN : 0 ≤ cfgN P := by unfold cfgN; positivity
  have hB : 1 ≤ cfgB P := by
    unfold cfgB
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ P.card from (by omega))
    · positivity
  refine ⟨Q, hQ.core_subset, hQ.core_isolated, ?_, ?_, hQ.pieces_disjoint,
    hQ.core_disjoint, ?_⟩
  · exact hQ.core_degree.trans (mul_le_mul_of_nonneg_right hθ₁θ hN)
  · intro X hX
    obtain ⟨hgood, hwidth⟩ := hQ.pieces_good X hX
    have hs : 0 ≤ X.width := by
      obtain ⟨a, ha⟩ := hgood.width_dyadic
      rw [ha]
      exact div_nonneg (Real.log_nonneg hB) (by positivity)
    exact ⟨dprofiles2_pieceGood_mono P X hθ₁θ hs hgood, hwidth⟩
  · exact hQ.discard.trans (mul_le_mul_of_nonneg_right hθ₁θ hN)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.Partition
noncomputable section
namespace DistinctDistances
namespace TrackD
open scoped BigOperators
open scoped Classical
noncomputable section
private theorem affineDimension_whole (d : ℕ) : (AffineVariety.whole : AffineVariety d).dimension = d := by
  change OAI.QuarticPowerFree.affineDimension
    ((⊥ : Ideal (Poly d)).radical) = d
  have hrad : Ideal.radical (⊥ : Ideal (Poly d)) = ⊥ :=
    Ideal.radical_bot_of_isReduced
  rw [hrad]
  have htr : Algebra.trdeg ℂ (Poly d ⧸ (⊥ : Ideal (Poly d))) = d := by
    rw [AlgEquiv.trdeg_eq (AlgEquiv.quotientBot ℂ (Poly d))]
    simp
  have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg
    (⊥ : Ideal (Poly d)) (OAI.QuarticPowerFree.coordinateHilbert (⊥ : Ideal (Poly d)))
    (OAI.QuarticPowerFree.coordinateHilbert_eventually (⊥ : Ideal (Poly d)))
  change (OAI.QuarticPowerFree.affineDimension (⊥ : Ideal (Poly d)) : Cardinal) =
    (Algebra.trdeg ℂ (Poly d ⧸ (⊥ : Ideal (Poly d))) : Cardinal) at hdim
  rw [htr] at hdim
  exact_mod_cast hdim
private theorem CutPath.system_succ {d : ℕ} (π : CutPath d) (j : ℕ) (hj : j < d) :
    π.system (j + 1) = π.system j ⊔ Ideal.span {π.cut ⟨j, hj⟩} := by
  classical
  let p := π.cut ⟨j, hj⟩
  have hset :
      {f | ∃ i : Fin d, i.val < j + 1 ∧ π.cut i = f} =
        {f | ∃ i : Fin d, i.val < j ∧ π.cut i = f} ∪ {p} := by
    ext f
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hij, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact Or.inl ⟨i, h, rfl⟩
      · right
        have hi : i = ⟨j, hj⟩ := Fin.ext h
        simpa [p, hi]
    · rintro (⟨i, hij, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hij, rfl⟩
      · exact ⟨⟨j, hj⟩, Nat.lt_succ_self j, rfl⟩
  change Ideal.span {f | ∃ i : Fin d, i.val < j + 1 ∧ π.cut i = f} = _
  rw [hset, Ideal.span_union]
  rfl
theorem prof_partition_pure {d : ℕ} (X : Piece d) (x : Pt d) (hx : x ∈ X.pts)
    (hvan : ∀ i, MvPolynomial.eval (toC x) (X.path.cut i) = 0)
    (hprop : X.path.ProperAt (toC x)) (j : ℕ) (hj : j ≤ d) :
    ∀ Z ∈ X.path.localCarriers j (toC x), Z.IsIrreducible ∧ Z.dimension = d - j := by
  classical
  have hmain : ∀ k, k ≤ d → ∀ Z ∈ X.path.localCarriers k (toC x),
      Z.IsIrreducible ∧ Z.dimension = d - k := by
    intro k
    induction k with
    | zero =>
        intro hk
        intro Z hZ
        have hsys : X.path.system 0 = ⊥ := by simp [CutPath.system]
        have hZmin : Z.ideal ∈ (X.path.system 0).minimalPrimes := hZ.1
        rw [hsys] at hZmin
        have hZeq : Z.ideal = ⊥ := by
          rw [Ideal.minimalPrimes_eq_subsingleton_self] at hZmin
          simpa using hZmin
        refine ⟨?_, ?_⟩
        · change Z.ideal.IsPrime
          rw [hZeq]
          infer_instance
        · change OAI.QuarticPowerFree.affineDimension Z.ideal = d
          rw [hZeq]
          have h := affineDimension_whole d
          change OAI.QuarticPowerFree.affineDimension
            ((⊥ : Ideal (Poly d)).radical) = d at h
          rw [Ideal.radical_bot_of_isReduced] at h
          exact h
    | succ k ih =>
        intro hk
        intro Z hZ
        have hkd : k < d := by omega
        let i : Fin d := ⟨k, hkd⟩
        have hZmin : Z.ideal ∈ (X.path.system (k + 1)).minimalPrimes := hZ.1
        letI : Z.ideal.IsPrime := hZmin.isPrime
        have hprev : X.path.system k ≤ Z.ideal := by
          calc
            X.path.system k ≤ X.path.system k ⊔ Ideal.span {X.path.cut i} := le_sup_left
            _ = X.path.system (k + 1) := (CutPath.system_succ X.path k hkd).symm
            _ ≤ Z.ideal := hZmin.le
        obtain ⟨Q, hQ, hQZ⟩ := Ideal.exists_minimalPrimes_le hprev
        let Y : AffineVariety d := ⟨Q, hQ.isPrime.isRadical⟩
        have hxZ : toC x ∈ Z := hZ.2
        have hxY : toC x ∈ Y := by
          change toC x ∈ MvPolynomial.zeroLocus ℂ Q
          apply MvPolynomial.zeroLocus_anti_mono hQZ
          exact hxZ
        have hYlocal : Y ∈ X.path.localCarriers k (toC x) := by
          constructor
          · change Q ∈ (X.path.system k).minimalPrimes
            exact hQ
          · exact hxY
        have hdimY : Y.dimension = d - k := ih (by omega) Y hYlocal |>.2
        have hproper : X.path.cut i ∉ Q := by
          exact hprop i Y hYlocal
        have hZcut : Z.ideal ∈
            (Q ⊔ Ideal.span {X.path.cut i}).minimalPrimes := by
          change Minimal (fun J : Ideal (Poly d) => J.IsPrime ∧
            Q ⊔ Ideal.span {X.path.cut i} ≤ J) Z.ideal
          refine ⟨⟨hZmin.isPrime, ?_⟩, ?_⟩
          · apply sup_le hQZ
            apply Ideal.span_le.mpr
            intro f hf
            have hfeq : f = X.path.cut i := by
              simpa only [Set.mem_singleton_iff] using hf
            have hcutmem : X.path.cut i ∈ X.path.system (k + 1) := by
              rw [CutPath.system_succ X.path k hkd]
              exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            rw [hfeq]
            exact hZmin.le hcutmem
          · intro J hJ hJZ
            have hsystemJ : X.path.system (k + 1) ≤ J := by
              rw [CutPath.system_succ X.path k hkd]
              exact sup_le (hQ.le.trans (le_sup_left.trans hJ.2)) (Ideal.span_le.mpr (by
                intro f hf
                have hfeq : f = X.path.cut i := by
                  simpa only [Set.mem_singleton_iff] using hf
                rw [hfeq]
                exact hJ.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))
            exact hZmin.2 ⟨hJ.1, hsystemJ⟩ hJZ
        letI : Q.IsPrime := hQ.isPrime
        have hdimcut := OAI.QuarticPowerFree.proper_cut_component_dimension
          Q Z.ideal (X.path.cut i) hproper hZcut (by
            have hdimY' : OAI.QuarticPowerFree.affineDimension Q = (d - (k + 1)) + 1 := by
              change Y.dimension = (d - (k + 1)) + 1
              rw [hdimY]
              omega
            exact hdimY')
        refine ⟨hZmin.isPrime, ?_⟩
        change OAI.QuarticPowerFree.affineDimension Z.ideal = d - (k + 1)
        exact hdimcut
  intro Z hZ
  exact hmain j hj Z hZ
theorem prof_partition (d : ℕ) (hd : 3 ≤ d) :
    ∀ θ > 0, ∀ ξ > 0, ∀ K ≥ 1, ∀ s₀ : ℝ, ∃ η > 0, ∃ N₀ : ℕ,
      ∀ P : Finset (Pt d), N₀ ≤ P.card → cfgM P ≤ η * cfgA P →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ η → ∃ Q : Partition d, Q.Good P δ θ ξ K s₀ := by
  exact partition_construct_all d hd
end
end TrackD
end DistinctDistances
end

-- DistinctDistances.TrackD.Profiles.EnvelopeCapture
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem bounded_common_equation (T : Set (Point d)) (D : ℕ)
    (Zs : Finset (AffineVariety d))
    (hchoose : ∀ Z ∈ Zs, ∃ f : Poly d,
      f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D ∧ f ∉ Z.ideal) :
    ∃ g : Poly d, g ∈ MvPolynomial.vanishingIdeal ℂ T ∧ g.totalDegree ≤ D ∧
      ∀ Z ∈ Zs, g ∉ Z.ideal := by
  have hfor (i : Zs) : ∃ f : Poly d,
      f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D ∧ f ∉ i.val.ideal :=
    hchoose i.val i.property
  choose f hvan hdeg hnot using hfor
  have hpoints (i : Zs) : ∃ p ∈ i.val, MvPolynomial.eval p (f i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot i ((mem_ideal_iff_eval_zero i.val (f i)).mpr h)
  choose p hp hfp using hpoints
  let L (i : Zs) : MvPolynomial Zs ℂ :=
    ∑ j : Zs, MvPolynomial.C (MvPolynomial.eval (p i) (f j)) * MvPolynomial.X j
  have hL (i : Zs) : L i ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (Pi.single i (1 : ℂ))) h
    have hval : MvPolynomial.eval (Pi.single i (1 : ℂ)) (L i) =
        MvPolynomial.eval (p i) (f i) := by
      simp [L, Pi.single_apply]
    rw [hval, map_zero] at he
    exact hfp i he
  have hprod : (∏ i : Zs, L i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hL i)
  have hex : ∃ c : Zs → ℂ, MvPolynomial.eval c (∏ i : Zs, L i) ≠ 0 := by
    by_contra h
    push Not at h
    apply hprod
    apply MvPolynomial.funext
    intro c
    simpa using h c
  obtain ⟨c, hc⟩ := hex
  let g : Poly d := ∑ i : Zs, MvPolynomial.C (c i) * f i
  have hgvan : g ∈ MvPolynomial.vanishingIdeal ℂ T := by
    apply Submodule.sum_mem
    intro i _
    exact (MvPolynomial.vanishingIdeal ℂ T).mul_mem_left _ (hvan i)
  have hgdeg : g.totalDegree ≤ D := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hdeg i)
  refine ⟨g, hgvan, hgdeg, ?_⟩
  intro Z hZ hgZ
  let i : Zs := ⟨Z, hZ⟩
  have hci : MvPolynomial.eval c (L i) ≠ 0 := by
    rw [map_prod, Finset.prod_ne_zero_iff] at hc
    exact hc i (Finset.mem_univ i)
  have heval : MvPolynomial.eval (p i) g = MvPolynomial.eval c (L i) := by
    simp [g, L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]
  have hz : MvPolynomial.eval (p i) g = 0 := hp i g hgZ
  exact hci (heval.symm.trans hz)
theorem irreducible_subset_finite_union (V : AffineVariety d) (hV : V.IsIrreducible)
    (F : AffineFamily.Family d) (hVF : V.points ⊆ (AffineFamily.locus F).points) :
    ∃ W ∈ F, V.Subvariety W := by
  by_contra h
  have hex (W : F) : ∃ f : Poly d, f ∈ W.val.ideal ∧ f ∉ V.ideal := by
    by_contra hf
    apply h
    refine ⟨W.val, W.property, ?_⟩
    intro f hfW
    by_contra hfV
    exact hf ⟨f, hfW, hfV⟩
  choose f hfW hfV using hex
  have hprod : (∏ W : F, f W) ∈ V.ideal := (mem_ideal_iff_eval_zero V _).mpr (by
    intro x hx
    have hxF := hVF hx
    rw [AffineFamily.points_locus] at hxF
    obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp hxF
    let i : F := ⟨W, hW⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hxW (f i) (hfW i))
  rcases hV.prod_mem_iff.mp hprod with ⟨W, _, hW⟩
  exact hfV W hW
def pathComponents (π : CutPath d) (j : ℕ) : AffineFamily.Family d :=
  let V := AffineVariety.ofIdeal (π.system j)
  Finset.univ.image (fun W : V.Component => W.variety)
theorem mem_pathComponents_iff (π : CutPath d) (j : ℕ) (Z : AffineVariety d) :
    Z ∈ pathComponents π j ↔ π.IsCarrier j Z := by
  constructor
  · intro hZ
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hZ
    change W.val ∈ (π.system j).minimalPrimes
    simpa only [AffineVariety.ofIdeal, Ideal.radical_minimalPrimes] using W.property
  · intro hZ
    change Z.ideal ∈ (π.system j).minimalPrimes at hZ
    let V := AffineVariety.ofIdeal (π.system j)
    let W : V.Component := ⟨Z.ideal, by
      simpa only [V, AffineVariety.ofIdeal, Ideal.radical_minimalPrimes] using hZ⟩
    have heq : W.variety = Z := AffineVariety.ext rfl
    exact Finset.mem_image.mpr ⟨W, Finset.mem_univ W, heq⟩
theorem exists_envelope_equation_proper (T : Set (Point d)) (D : ℕ)
    (Z : AffineVariety d) (hZ : ¬ Z.points ⊆ (envelope T D).points) :
    ∃ f : Poly d, f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D ∧ f ∉ Z.ideal := by
  by_contra h
  apply hZ
  apply (AffineVariety.subvariety_iff_points_subset Z (envelope T D)).mp
  have hspan : Ideal.span {f : Poly d | f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D} ≤
      Z.ideal := by
    apply Ideal.span_le.mpr
    intro f hf
    by_contra hfZ
    exact h ⟨f, hf.1, hf.2, hfZ⟩
  change (Ideal.span {f : Poly d | f ∈ MvPolynomial.vanishingIdeal ℂ T ∧ f.totalDegree ≤ D}).radical ≤ Z.ideal
  have hr := Ideal.radical_mono hspan
  rwa [Z.isRadical.radical] at hr
def lowEnvelopePoints (X : Piece d) (S : Finset (Pt d)) (j D : ℕ) : Finset (Pt d) :=
  S.filter (fun x => ∀ V ∈ envelopeComponents (toC '' (S : Set (Pt d))) D,
    d - j ≤ V.dimension → toC x ∉ V)
theorem low_envelope_points_bound (P : Finset (Pt d)) (X : Piece d)
    (θ ξ K : ℝ) (hK : 1 ≤ K) (hX : PieceGood P θ ξ K X)
    (j : ℕ) (hj : j < d) (b : ℝ) (hb : OnPlateau X.path.time j ξ b)
    (hT : 1 ≤ testDeg (cfgB P) X.width b)
    (S : Finset (Pt d)) (hS : S ⊆ X.pts) :
    ((lowEnvelopePoints X S j ⌊testDeg (cfgB P) X.width b⌋₊).card : ℝ) ≤ θ * X.pts.card := by
  let D := ⌊testDeg (cfgB P) X.width b⌋₊
  let T := toC '' (S : Set (Pt d))
  let E := envelope T D
  let Zs := (pathComponents X.path j).filter (fun Z => ¬ Z.points ⊆ E.points)
  obtain ⟨g, hgvan, hgdeg, hgproper⟩ := bounded_common_equation T D Zs (by
    intro Z hZ
    exact exists_envelope_equation_proper T D Z (Finset.mem_filter.mp hZ).2)
  have hdegree : (g.totalDegree : ℝ) ≤ K * testDeg (cfgB P) X.width b := by
    have hfloor : (D : ℝ) ≤ testDeg (cfgB P) X.width b := Nat.floor_le (by linarith)
    have hdegR : (g.totalDegree : ℝ) ≤ D := by exact_mod_cast hgdeg
    exact hdegR.trans (hfloor.trans (le_mul_of_one_le_left (by linarith) hK))
  have hcaptured := hX.noCapture j hj b hb hT g hdegree
  have hsubset : lowEnvelopePoints X S j D ⊆ X.path.captured j X.pts g := by
    intro x hx
    obtain ⟨hxS, hxlow⟩ := Finset.mem_filter.mp hx
    have hxX := hS hxS
    apply Finset.mem_filter.mpr
    refine ⟨hxX, ?_, ?_⟩
    · exact hgvan (toC x) ⟨x, hxS, rfl⟩
    · intro Z hZ
      obtain ⟨hZi, hZd⟩ := prof_partition_pure X x hxX (hX.vanish x hxX)
        (hX.proper x hxX) j hj.le Z hZ
      have hnot : ¬ Z.points ⊆ E.points := by
        intro hZE
        have hEnv : AffineFamily.locus (envelopeComponents T D) = E := component_family_locus E
        obtain ⟨V, hV, hZV⟩ := irreducible_subset_finite_union Z hZi
          (envelopeComponents T D) (by simpa only [hEnv] using hZE)
        have hdim : d - j ≤ V.dimension := by
          rw [← hZd]
          obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
          exact irreducible_dimension_mono Z W.variety hZi W.irreducible hZV
        have hxV : toC x ∈ V := (AffineVariety.subvariety_iff_points_subset Z V).mp hZV hZ.2
        exact hxlow V hV hdim hxV
      exact hgproper Z (Finset.mem_filter.mpr ⟨(mem_pathComponents_iff X.path j Z).mpr hZ.1, hnot⟩)
  have hcard := Finset.card_le_card hsubset
  have hcardR : ((lowEnvelopePoints X S j D).card : ℝ) ≤ ((X.path.captured j X.pts g).card : ℝ) :=
    by exact_mod_cast hcard
  exact hcardR.trans hcaptured
theorem dense_envelope_group (X : Piece d) (S : Finset (Pt d)) (j D : ℕ)
    (hj : j ≤ d) (θ : ℝ)
    (hlow : ((lowEnvelopePoints X S j D).card : ℝ) ≤ θ * X.pts.card)
    (hpos : θ * X.pts.card < (S.card : ℝ)) :
    ∃ (h : ℕ) (F : AffineFamily.Family d) (S' : Finset (Pt d)),
      d - j ≤ h ∧ h ≤ d ∧ F ⊆ envelopeComponents (toC '' (S : Set (Pt d))) D ∧
      AffineFamily.IsPure F h ∧ S' ⊆ S ∧
      ((S.card : ℝ) - θ * X.pts.card) / (d + 1 : ℝ) ≤ S'.card ∧
      toC '' (S' : Set (Pt d)) ⊆ (AffineFamily.locus F).points := by
  let E := envelopeComponents (toC '' (S : Set (Pt d))) D
  let low := lowEnvelopePoints X S j D
  let high := S \ low
  let block (h : Fin (d+1)) : Finset (Pt d) :=
    if d - j ≤ h.val then S.filter (fun x => ∃ V ∈ E, V.dimension = h.val ∧ toC x ∈ V) else ∅
  have hE : ∀ V ∈ E, V.IsIrreducible ∧ V.dimension ≤ d := by
    intro V hV
    obtain ⟨W, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨W.irreducible, dimension_le_ambient W.variety W.irreducible⟩
  have hcover : high ⊆ Finset.univ.biUnion block := by
    intro x hx
    obtain ⟨hxS, hxlow⟩ := Finset.mem_sdiff.mp hx
    have hn : ¬ ∀ V ∈ E, d - j ≤ V.dimension → toC x ∉ V := by
      intro h
      exact hxlow (Finset.mem_filter.mpr ⟨hxS, h⟩)
    push Not at hn
    obtain ⟨V, hV, hdim, hxV⟩ := hn
    let h : Fin (d+1) := ⟨V.dimension, by have := (hE V hV).2; omega⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨h, Finset.mem_univ h, ?_⟩
    dsimp only [block]
    rw [if_pos hdim]
    exact Finset.mem_filter.mpr ⟨hxS, V, hV, rfl, hxV⟩
  have hsumN : high.card ≤ ∑ h : Fin (d+1), (block h).card :=
    (Finset.card_le_card hcover).trans (Finset.card_biUnion_le)
  have hsumR : (high.card : ℝ) ≤ ∑ h : Fin (d+1), ((block h).card : ℝ) := by
    exact_mod_cast hsumN
  have hlowS : low ⊆ S := Finset.filter_subset _ _
  have hcard : high.card + low.card = S.card := by
    change (S \ low).card + low.card = S.card
    rw [Finset.card_sdiff_of_subset hlowS]
    exact Nat.sub_add_cancel (Finset.card_le_card hlowS)
  have hcardR : (high.card : ℝ) + low.card = S.card := by exact_mod_cast hcard
  let mass : ℝ := (S.card : ℝ) - θ * X.pts.card
  have hmass : mass ≤ ∑ h : Fin (d+1), ((block h).card : ℝ) := by
    dsimp [mass]
    linarith
  have hden : (0 : ℝ) < d + 1 := by positivity
  have hex : ∃ h : Fin (d+1), mass / (d + 1 : ℝ) ≤ (block h).card := by
    by_contra h
    push Not at h
    have hslt : (∑ i : Fin (d+1), ((block i).card : ℝ)) <
        ∑ _i : Fin (d+1), mass / (d + 1 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact (h i).le
      · exact ⟨0, Finset.mem_univ 0, h 0⟩
    have hconst : (∑ _i : Fin (d+1), mass / (d + 1 : ℝ)) = mass := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    linarith
  obtain ⟨h, havg⟩ := hex
  have hmasspos : 0 < mass := sub_pos.mpr hpos
  have hblockpos : 0 < ((block h).card : ℝ) := (div_pos hmasspos hden).trans_le havg
  have hdim : d - j ≤ h.val := by
    by_contra hn
    have he : block h = ∅ := by dsimp only [block]; rw [if_neg hn]
    simp only [he, Finset.card_empty, Nat.cast_zero] at hblockpos
    linarith
  let F := E.filter (fun V => V.dimension = h.val)
  have hF : AffineFamily.IsPure F h.val := by
    intro V hV
    obtain ⟨hVE, hVd⟩ := Finset.mem_filter.mp hV
    exact ⟨(hE V hVE).1, hVd⟩
  refine ⟨h.val, F, block h, hdim, by omega, Finset.filter_subset _ _, hF, ?_, havg, ?_⟩
  · dsimp only [block]
    rw [if_pos hdim]
    exact Finset.filter_subset _ _
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    dsimp only [block] at hx
    rw [if_pos hdim] at hx
    obtain ⟨hxS, V, hV, hVd, hxV⟩ := Finset.mem_filter.mp hx
    rw [AffineFamily.points_locus]
    exact Set.mem_iUnion₂.mpr ⟨V, Finset.mem_filter.mpr ⟨hV, hVd⟩, hxV⟩
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.EnvelopeRank
noncomputable section
namespace DistinctDistances.TrackD
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem choose_degree_bound (U h : ℕ) : ((U+h).choose h : ℝ) ≤ (U+1 : ℝ)^h := by
  have hb := Nat.choose_le_sub_pow (U+h) h
  have heq : U + h + 1 - h = U + 1 := by omega
  rw [heq] at hb
  exact_mod_cast hb
theorem envelope_rank_comparison (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T T' : Set (Point d)) (D h : ℕ), 1 ≤ D →
      ∀ F : AffineFamily.Family d, F ⊆ envelopeComponents T D → AffineFamily.IsPure F h →
        T' ⊆ (AffineFamily.locus F).points →
        ∀ U : ℕ, (hilbertOfSet T' U : ℝ) * (c * ((D : ℝ) / (U+1 : ℝ))^h) ≤
          (hilbertOfSet T D : ℝ) := by
  obtain ⟨c, hc, hcompare⟩ := envelope_hilbert_comparison d
  refine ⟨c, hc, ?_⟩
  intro T T' D h hD F hsub hpure hT' U
  obtain ⟨hlo, hup⟩ := hcompare T T' D h hD F hsub hpure hT'
  have hdeg : (0 : ℝ) ≤ AffineFamily.degree F := by
    have hQ : (0 : ℚ) ≤ AffineFamily.degree F := by
      apply Finset.sum_nonneg
      intro V hV
      exact le_trans (by norm_num) (V.one_le_degree (hpure V hV).1.ne_top)
    exact_mod_cast hQ
  have hupper : (hilbertOfSet T' U : ℝ) ≤ (AffineFamily.degree F : ℝ) * (U+1 : ℝ)^h :=
    (hup U).trans (mul_le_mul_of_nonneg_left (choose_degree_bound U h) hdeg)
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hUR : (0 : ℝ) < U + 1 := by positivity
  have h := RankCore.eliminate_degree h hc (by norm_num : (0 : ℝ) < 1)
    hDR hUR hlo (by simpa using hupper)
  simpa only [div_one] using h
theorem floor_half {T : ℝ} (hT : 1 ≤ T) : T / 2 ≤ (⌊T⌋₊ : ℝ) := by
  have hfloor : (1 : ℕ) ≤ ⌊T⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hT)
  have hfloorR : (1 : ℝ) ≤ ⌊T⌋₊ := by exact_mod_cast hfloor
  have hlt := Nat.lt_floor_add_one T
  linarith
theorem rounded_rank_ratio {T U : ℝ} (hT : 1 ≤ T) (hU : 1 ≤ U) :
    T / (4*U) ≤ (⌊T⌋₊ : ℝ) / ((⌊U⌋₊ : ℝ) + 1) := by
  have hnum := floor_half hT
  have hden : (⌊U⌋₊ : ℝ) + 1 ≤ 2*U := by
    have hf := Nat.floor_le (by linarith : 0 ≤ U)
    linarith
  calc
    T / (4*U) = (T/2) / (2*U) := by field_simp; ring
    _ ≤ (⌊T⌋₊ : ℝ) / (2*U) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (⌊T⌋₊ : ℝ) / ((⌊U⌋₊ : ℝ)+1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
theorem comparison_after_rounding {T U c R R' : ℝ} (hT : 1 ≤ T) (hU : 1 ≤ U)
    (hc : 0 < c) (hR' : 0 ≤ R') (d h : ℕ) (hh : h ≤ d)
    (hcompare : R' * (c * ((⌊T⌋₊ : ℝ) / ((⌊U⌋₊ : ℝ)+1))^h) ≤ R) :
    R' * ((c / (4 : ℝ)^d) * (T/U)^h) ≤ R := by
  have hT0 : 0 ≤ T := by linarith
  have hU0 : 0 < U := by linarith
  have hp : (4 : ℝ)^h ≤ 4^d := pow_le_pow_right₀ (by norm_num) hh
  have hcoef : (c / (4 : ℝ)^d) * (T/U)^h ≤ c * (T/(4*U))^h := by
    calc
      (c / (4 : ℝ)^d) * (T/U)^h = (c * (T/U)^h) / 4^d := by ring
      _ ≤ (c * (T/U)^h) / 4^h :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hp
      _ = c * (T/(4*U))^h := by simp only [div_pow, mul_pow]; ring
  have hratio : c * (T/(4*U))^h ≤
      c * ((⌊T⌋₊ : ℝ) / ((⌊U⌋₊ : ℝ)+1))^h :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (rounded_rank_ratio hT hU) h) hc.le
  exact (mul_le_mul_of_nonneg_left (hcoef.trans hratio) hR').trans hcompare
theorem low_envelope_points_last (X : Piece d) (S : Finset (Pt d)) (D : ℕ) :
    lowEnvelopePoints X S d D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxS, hxlow⟩ := Finset.mem_filter.mp hx
  have hxenv := subset_envelope (toC '' (S : Set (Pt d))) D ⟨x, hxS, rfl⟩
  rw [AffineVariety.points_components] at hxenv
  obtain ⟨W, hxW⟩ := Set.mem_iUnion.mp hxenv
  have hW : W.variety ∈ envelopeComponents (toC '' (S : Set (Pt d))) D :=
    Finset.mem_image.mpr ⟨W, Finset.mem_univ W, rfl⟩
  exact hxlow W.variety hW (by omega) hxW
theorem piece_rank_comparison (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Finset (Pt d)) (X : Piece d) (θ ξ K : ℝ),
      0 ≤ θ → 1 ≤ K → PieceGood P θ ξ K X →
      ∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
        1 ≤ testDeg (cfgB P) X.width b →
        ∀ S ⊆ X.pts, θ * X.pts.card < (S.card : ℝ) →
          ∃ (h : ℕ) (S' : Finset (Pt d)), d-j ≤ h ∧ h ≤ d ∧ S' ⊆ S ∧
            ((S.card : ℝ) - θ * X.pts.card) / (d+1 : ℝ) ≤ S'.card ∧
            ∀ U : ℝ, 1 ≤ U →
              (hilbertOfSet (toC '' (S' : Set (Pt d))) ⌊U⌋₊ : ℝ) *
                (c * (testDeg (cfgB P) X.width b / U)^h) ≤
                  (hilbertOfSet (toC '' (S : Set (Pt d)))
                    ⌊testDeg (cfgB P) X.width b⌋₊ : ℝ) := by
  obtain ⟨c, hc, hcomparison⟩ := envelope_rank_comparison d
  refine ⟨c / (4 : ℝ)^d, by positivity, ?_⟩
  intro P X θ ξ K hθ hK hX j hj b hb hT S hS hpos
  let D := ⌊testDeg (cfgB P) X.width b⌋₊
  have hD : 1 ≤ D := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hT)
  have hlow : ((lowEnvelopePoints X S j D).card : ℝ) ≤ θ * X.pts.card := by
    by_cases hjlt : j < d
    · exact low_envelope_points_bound P X θ ξ K hK hX j hjlt b hb hT S hS
    · have hjeq : j = d := by omega
      rw [hjeq, low_envelope_points_last, Finset.card_empty, Nat.cast_zero]
      positivity
  obtain ⟨h, F, S', hdim, hamb, hFsub, hFpure, hS'sub, hdensity, hS'pts⟩ :=
    dense_envelope_group X S j D hj θ hlow hpos
  refine ⟨h, S', hdim, hamb, hS'sub, hdensity, ?_⟩
  intro U hU
  have hraw := hcomparison (toC '' (S : Set (Pt d))) (toC '' (S' : Set (Pt d)))
    D h hD F hFsub hFpure hS'pts ⌊U⌋₊
  exact comparison_after_rounding hT hU hc (Nat.cast_nonneg _) d h hamb hraw
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.RankStart
noncomputable section
namespace DistinctDistances.TrackD.RankCore
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem hilbert_positive (T : Set (Point d)) (hT : T.Nonempty) (D : ℕ) :
    1 ≤ hilbertOfSet T D := by
  let V := AffineVariety.closure T
  have hproper : V.ideal ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hT
    intro htop
    have hone : (1 : Poly d) ∈ V.ideal := by rw [htop]; trivial
    have hzero := hone x hx
    simpa using hzero
  let v : V.restrictionSpace D := ⟨Ideal.Quotient.mk V.ideal (1 : Poly d),
    ⟨1, OAI.QuarticPowerFree.mem_totalSpace.mpr (by simp), rfl⟩⟩
  have hv : v ≠ 0 := by
    intro h
    have hzero : Ideal.Quotient.mk V.ideal (1 : Poly d) = 0 := congrArg Subtype.val h
    have hone := Ideal.Quotient.eq_zero_iff_mem.mp hzero
    apply hproper
    apply top_unique
    intro f _
    have hmem := V.ideal.mul_mem_left f hone
    simpa only [mul_one] using hmem
  letI : Nontrivial (V.restrictionSpace D) := nontrivial_of_ne v 0 hv
  exact Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := V.restrictionSpace D))
theorem piece_width_bounds (P : Finset (Pt d)) (X : Piece d) (θ ξ K : ℝ)
    (hd : 0 < d) (hX : PieceGood P θ ξ K X) (hs : 0 < X.width) :
    0 < cfgB P ∧ X.width ≤ Real.log (cfgB P) ∧ 0 < cfgN P ∧ 0 < (X.pts.card : ℝ) := by
  obtain ⟨a, ha⟩ := hX.width_dyadic
  have hpow : (1 : ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have hlog : 0 < Real.log (cfgB P) := by
    rw [ha] at hs
    have hden := pow_pos (by norm_num : (0 : ℝ) < 2) a
    have hprod := mul_pos hs hden
    rw [div_mul_cancel₀ _ hden.ne'] at hprod
    exact hprod
  have hwidth : X.width ≤ Real.log (cfgB P) := by
    rw [ha]
    exact div_le_self hlog.le hpow
  have hN : 0 < cfgN P := by
    by_contra h
    have hz : P.card = 0 := by unfold cfgN at h; norm_cast at h; omega
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hBzero : cfgB P = 0 := by
      unfold cfgB
      rw [hz, Nat.cast_zero, Real.zero_rpow (by positivity : (1 : ℝ) / d ≠ 0)]
    rw [hBzero, Real.log_zero] at hlog
    linarith
  have hB : 0 < cfgB P := Real.rpow_pos_of_pos hN _
  have hn : 0 < (X.pts.card : ℝ) :=
    (mul_pos hN (Real.exp_pos _)).trans_le hX.size
  exact ⟨hB, hwidth, hN, hn⟩
theorem plateau_zero_sigma (B s b : ℝ) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (t : Fin d → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ) (hb : OnPlateau t 0 ξ b) :
    sigma B s t b = (testDeg B s b)^d := by
  have hmin (i : Fin d) : min (testDeg B s b) (cutScale B s t i) = testDeg B s b := by
    apply min_eq_left
    exact testDeg_mono hB hs (by have := (hb i).2 (Nat.zero_le _); linarith)
  simp only [sigma, hmin, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem sigma_one_start (B s : ℝ) (t : Fin d → ℝ) (a : ℝ)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hT : testDeg B s a = 1)
    (ha : ∀ i, a ≤ t i) : sigma B s t a = 1 := by
  have hmin (i : Fin d) : min (testDeg B s a) (cutScale B s t i) = 1 := by
    change min (testDeg B s a) (testDeg B s (t i)) = 1
    rw [min_eq_left (testDeg_mono hB hs (ha i)), hT]
  simp only [sigma, hmin, Finset.prod_const, one_pow]
end
end DistinctDistances.TrackD.RankCore
end

-- DistinctDistances.TrackD.Profiles.RankDensity
noncomputable section
namespace DistinctDistances.TrackD.RankCore
noncomputable section
def density (α : ℝ) (d j : ℕ) : ℝ := α / (2*(d+1 : ℝ))^(d-j)
theorem density_pos {α : ℝ} (hα : 0 < α) (d j : ℕ) : 0 < density α d j := by
  unfold density
  positivity
theorem density_mono {α : ℝ} (hα : 0 ≤ α) (d : ℕ) {r j : ℕ} (hrj : r ≤ j) :
    density α d r ≤ density α d j := by
  apply div_le_div_of_nonneg_left hα (by positivity)
  apply pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) d; nlinarith : (1 : ℝ) ≤ 2*(d+1))
  omega
theorem density_le_initial {α : ℝ} (hα : 0 ≤ α) (d j : ℕ) : density α d j ≤ α := by
  unfold density
  exact div_le_self hα (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) d; nlinarith))
theorem density_preceding {α : ℝ} (hα : 0 ≤ α) (d : ℕ) {r j : ℕ}
    (hrj : r < j) (hj : j ≤ d) :
    density α d r ≤ density α d j / (2*(d+1 : ℝ)) := by
  have hexp : d-j+1 ≤ d-r := by omega
  have hp : (2*(d+1 : ℝ))^(d-j+1) ≤ (2*(d+1))^(d-r) :=
    pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) d; nlinarith) hexp
  calc
    density α d r ≤ α / (2*(d+1 : ℝ))^(d-j+1) :=
      div_le_div_of_nonneg_left hα (by positivity) hp
    _ = density α d j / (2*(d+1 : ℝ)) := by
      unfold density
      rw [pow_succ, div_mul_eq_div_div]
theorem selected_density {α n card card' : ℝ} (hα : 0 < α) (hn : 0 < n)
    (d j r : ℕ) (hj : j ≤ d) (hrj : r < j)
    (hcard : density α d j * n ≤ card)
    (hselected : (card - (density α d 0 / 2)*n)/(d+1 : ℝ) ≤ card') :
    density α d r * n ≤ card' := by
  have hmin := density_mono hα.le d (Nat.zero_le j)
  have hden : (0 : ℝ) < d+1 := by positivity
  have hstep : density α d j / (2*(d+1 : ℝ)) * n ≤
      (card - (density α d 0 / 2)*n)/(d+1 : ℝ) := by
    apply (le_div_iff₀ hden).mpr
    have heq : (density α d j / (2*(d+1 : ℝ)) * n) * (d+1) =
        density α d j * n / 2 := by field_simp
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_right hmin hn.le]
  exact (mul_le_mul_of_nonneg_right (density_preceding hα.le d hrj hj) hn.le).trans
    (hstep.trans hselected)
end
end DistinctDistances.TrackD.RankCore
end

-- DistinctDistances.TrackD.Profiles.RankInduction
noncomputable section
namespace DistinctDistances.TrackD.RankCore
open scoped BigOperators Classical
noncomputable section
variable {d : ℕ}
theorem lower_constant {c μ : ℝ} (hc : 0 < c) (hμ : 0 < μ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, Real.exp (-μ*s) ≤ c := by
  obtain ⟨s₀, hs₀⟩ := absorb_constant (show 0 < c⁻¹ by positivity) hμ
  refine ⟨s₀, ?_⟩
  intro s hs
  have h := hs₀ s hs
  have hinv := one_div_le_one_div_of_le (show 0 < c⁻¹ by positivity) h
  simpa only [one_div, inv_inv, ← Real.exp_neg, neg_mul] using hinv
theorem comparison_exp {B s a b μ c R R' : ℝ} (hB : 0 < B)
    (hc : Real.exp (-μ*s) ≤ c) (hR' : 0 ≤ R') (h : ℕ)
    (hcompare : R' * (c * (testDeg B s b / testDeg B s a)^h) ≤ R) :
    R' * Real.exp (((h : ℝ)*(b-a)-μ)*s) ≤ R := by
  have hratio : testDeg B s b / testDeg B s a = Real.exp ((b-a)*s) := by
    rw [testDeg_shift B s a b]
    exact mul_div_cancel_left₀ _ (testDeg_pos hB s a).ne'
  have hexp : Real.exp (((h : ℝ)*(b-a)-μ)*s) =
      Real.exp (-μ*s) * (Real.exp ((b-a)*s))^h := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity)) hR').trans
  simpa only [hratio] using hcompare
theorem plateau_without_margin (t : Fin d → ℝ) (j : ℕ) (ξ b : ℝ) (hξ : 0 ≤ ξ)
    (hb : OnPlateau t j ξ b) : OnPlateau t j 0 b := by
  intro i
  constructor
  · intro hi
    have h := (hb i).1 hi
    linarith
  · intro hi
    have h := (hb i).2 hi
    linarith
set_option maxHeartbeats 1000000 in
theorem rank_induction (d : ℕ) (hd : 0 < d)
    (P : Finset (Pt d)) (X : Piece d) (α μ ξ K c : ℝ)
    (hα : 0 < α) (hμ : 0 < μ) (hξ : 0 < ξ) (hK : 1 ≤ K)
    (hX : PieceGood P (density α d 0 / 2) ξ K X)
    (hs : 1 ≤ X.width) (hc : Real.exp (-μ*X.width) ≤ c)
    (hcompare : ∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
      1 ≤ testDeg (cfgB P) X.width b →
      ∀ S ⊆ X.pts, (density α d 0 / 2)*X.pts.card < (S.card : ℝ) →
        ∃ (h : ℕ) (S' : Finset (Pt d)), d-j ≤ h ∧ h ≤ d ∧ S' ⊆ S ∧
          ((S.card : ℝ)-(density α d 0 / 2)*X.pts.card)/(d+1 : ℝ) ≤ S'.card ∧
          ∀ U : ℝ, 1 ≤ U →
            (hilbertOfSet (toC '' (S' : Set (Pt d))) ⌊U⌋₊ : ℝ) *
              (c*(testDeg (cfgB P) X.width b / U)^h) ≤
                (hilbertOfSet (toC '' (S : Set (Pt d)))
                  ⌊testDeg (cfgB P) X.width b⌋₊ : ℝ)) :
    ∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
      1 ≤ testDeg (cfgB P) X.width b →
      ∀ S ⊆ X.pts, density α d j * X.pts.card ≤ (S.card : ℝ) →
        sigma (cfgB P) X.width X.path.time b *
          Real.exp (-((j : ℝ)*(2*(d : ℝ)^2*ξ+μ)+μ)*X.width) ≤
            (hilbertOfSet (toC '' (S : Set (Pt d)))
              ⌊testDeg (cfgB P) X.width b⌋₊ : ℝ) := by
  have hspos : 0 < X.width := by linarith
  obtain ⟨hB, hwidth, hN, hn⟩ := piece_width_bounds P X _ ξ K hd hX hspos
  let B := cfgB P
  let s := X.width
  let q := 2*(d : ℝ)^2*ξ+μ
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hHB (S' : Finset (Pt d)) (hS' : 0 < (S'.card : ℝ)) (U : ℕ) :
      (1 : ℝ) ≤ hilbertOfSet (toC '' (S' : Set (Pt d))) U := by
    have hcard : 0 < S'.card := by exact_mod_cast hS'
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
    exact_mod_cast hilbert_positive (toC '' (S' : Set (Pt d))) ⟨toC x, x, hx, rfl⟩ U
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj b hb hT S hS hSdense
    have hmin := density_mono hα.le d (Nat.zero_le j)
    have hjpos := density_pos hα d j
    have hpos : (density α d 0 / 2)*X.pts.card < (S.card : ℝ) := by
      nlinarith [mul_pos hjpos hn, mul_le_mul_of_nonneg_right hmin hn.le]
    obtain ⟨h, S', hdim, hamb, hS'S, hS'dense, hcomparison⟩ :=
      hcompare j hj b hb hT S hS hpos
    have hS'pos : 0 < (S'.card : ℝ) :=
      (div_pos (sub_pos.mpr hpos) (by positivity)).trans_le hS'dense
    have hR' : ∀ U, (0 : ℝ) ≤ hilbertOfSet (toC '' (S' : Set (Pt d))) U := fun _ => Nat.cast_nonneg _
    by_cases hjzero : j = 0
    · subst j
      have hheq : h = d := by omega
      have hcR := hcomparison 1 (by norm_num)
      have hlow := hHB S' hS'pos 1
      have hbase : c*(testDeg B s b)^d ≤
          (hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg B s b⌋₊ : ℝ) := by
        have hnonneg : 0 ≤ c*(testDeg B s b)^d := by
          have hcpos : 0 < c := (Real.exp_pos _).trans_le hc
          positivity
        have hh := mul_le_mul_of_nonneg_right hlow hnonneg
        have hcR' : (hilbertOfSet (toC '' (S' : Set (Pt d))) 1 : ℝ) *
            (c*(testDeg B s b)^d) ≤
              (hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg B s b⌋₊ : ℝ) := by
          simpa only [Nat.floor_one, hheq, div_one, B, s] using hcR
        simpa only [one_mul] using hh.trans hcR'
      rw [plateau_zero_sigma B s b hB.le hspos.le X.path.time ξ hξ.le hb]
      have hexp := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (testDeg B s b)^d)
      simpa [B, s, mul_comm] using hexp.trans (by simpa only [mul_comm] using hbase)
    · have hj1 : 1 ≤ j := by omega
      obtain ⟨r, a, z, hrj, ha, hz, haz, hzb, hgap⟩ :=
        preceding_cluster hd X.path.time hX.mono ξ hξ j hj1 hj b hb
      have hSdenseR : density α d r * X.pts.card ≤ (S'.card : ℝ) :=
        selected_density hα hn d j r hj hrj hSdense hS'dense
      have hS'X := hS'S.trans hS
      have hb0 := plateau_without_margin X.path.time j ξ b hξ.le hb
      let R := (hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg B s b⌋₊ : ℝ)
      by_cases hUa : 1 ≤ testDeg B s a
      · let R' := (hilbertOfSet (toC '' (S' : Set (Pt d))) ⌊testDeg B s a⌋₊ : ℝ)
        have hstart := ih r hrj (by omega) a ha hUa S' hS'X hSdenseR
        have hcmp := comparison_exp hB hc (hR' _) h (hcomparison (testDeg B s a) hUa)
        have hstep := propagate_step hB.le hspos.le haz hzb hgap X.path.time j h hj hdim hz hb0
          hstart hcmp
        have hloss : (r : ℝ)*q+μ+μ+(d : ℝ)*(2*(d : ℝ)*ξ) ≤ (j : ℝ)*q+μ := by
          have hrR : (r : ℝ)+1 ≤ j := by exact_mod_cast (show r+1 ≤ j by omega)
          nlinarith [mul_le_mul_of_nonneg_right hrR hq]
        have he := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hloss) hspos.le)
        exact (mul_le_mul_of_nonneg_left he (sigma_nonneg hB.le _ _ _)).trans hstep
      · let a₀ := -Real.log B / s
        have hT0 : testDeg B s a₀ = 1 := by
          have hsne : s ≠ 0 := hspos.ne'
          have heq : a₀*s = -Real.log B := by dsimp [a₀]; field_simp [hsne]
          unfold testDeg
          rw [heq, Real.exp_neg, Real.exp_log hB]
          exact mul_inv_cancel₀ hB.ne'
        have ha₀ : a₀ ≤ -1 := by
          apply (div_le_iff₀ hspos).mpr
          dsimp [B, s] at hwidth ⊢
          linarith
        have ha0lt : a < a₀ := by
          by_contra hn
          have hm := testDeg_mono hB.le hspos.le (le_of_not_gt hn)
          rw [hT0] at hm
          exact hUa hm
        have ha0z : a₀ ≤ z := by
          let i : Fin d := ⟨0, hd⟩
          have ht0 := (hX.time_range i).1
          have htz := (hz i).1 (by dsimp [i]; omega)
          linarith
        have hgap0 : z-a₀ ≤ 2*(d : ℝ)*ξ := by linarith
        have hσ0 : sigma B s X.path.time a₀ = 1 := sigma_one_start B s X.path.time a₀ hB.le
          hspos.le hT0 (fun i => ha₀.trans (hX.time_range i).1)
        have hstart : sigma B s X.path.time a₀ * Real.exp (-μ*s) ≤
            (hilbertOfSet (toC '' (S' : Set (Pt d))) ⌊testDeg B s a₀⌋₊ : ℝ) := by
          rw [hσ0, one_mul, hT0, Nat.floor_one]
          exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (hHB S' hS'pos 1)
        have hcmp := comparison_exp hB hc (hR' _) h (hcomparison (testDeg B s a₀)
          (by rw [hT0]))
        have hstep := propagate_step hB.le hspos.le ha0z hzb hgap0 X.path.time j h hj hdim hz hb0
          hstart hcmp
        have hloss : μ+μ+(d : ℝ)*(2*(d : ℝ)*ξ) ≤ (j : ℝ)*q+μ := by
          have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          nlinarith [mul_le_mul_of_nonneg_right hjR hq]
        have he := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hloss) hspos.le)
        exact (mul_le_mul_of_nonneg_left he (sigma_nonneg hB.le _ _ _)).trans hstep
end
end DistinctDistances.TrackD.RankCore
end

-- DistinctDistances.TrackD.Profiles.RankResult
noncomputable section
namespace DistinctDistances.TrackD
noncomputable section
set_option maxHeartbeats 1000000 in
theorem budget_rank_real (d : ℕ) (hd : 3 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ θ > 0, ∀ (α₀ : ℝ), 0 < α₀ → ∃ θ₁ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d) (ξ K : ℝ), 0 < ξ → 1 ≤ K →
        PieceGood P θ₁ ξ K X → s₁ ≤ X.width →
        ∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
          1 ≤ testDeg (cfgB P) X.width b →
          ∀ S ⊆ X.pts, α₀ * (X.pts.card : ℝ) ≤ (S.card : ℝ) →
            sigma (cfgB P) X.width X.path.time b * Real.exp (-(Cd*ξ+θ)*X.width) ≤
              hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg (cfgB P) X.width b⌋₊ := by
  obtain ⟨c, hc, hcomparison⟩ := piece_rank_comparison d
  let Cd : ℝ := 2*(d : ℝ)^3+1
  refine ⟨Cd, by dsimp [Cd]; positivity, ?_⟩
  intro θ hθ α hα
  let μ := θ/(d+1 : ℝ)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let θ₁ := RankCore.density α d 0 / 2
  have hθ₁ : 0 < θ₁ := div_pos (RankCore.density_pos hα d 0) (by norm_num)
  obtain ⟨s₀, hs₀⟩ := RankCore.lower_constant hc hμ
  refine ⟨θ₁, hθ₁, max 1 s₀, ?_⟩
  intro P X ξ K hξ hK hX hs j hj b hb hT S hS hSdense
  have hs1 : 1 ≤ X.width := (le_max_left 1 s₀).trans hs
  have hs0 : s₀ ≤ X.width := (le_max_right 1 s₀).trans hs
  have hsmall := hs₀ X.width hs0
  have hcomp := hcomparison P X θ₁ ξ K hθ₁.le hK hX
  have hmain := RankCore.rank_induction d (by omega) P X α μ ξ K c hα hμ hξ hK hX
    hs1 hsmall hcomp j hj b hb hT S hS
  have hn : 0 ≤ (X.pts.card : ℝ) := Nat.cast_nonneg _
  have hSβ : RankCore.density α d j * X.pts.card ≤ (S.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (RankCore.density_le_initial hα.le d j) hn).trans hSdense
  have hbound := hmain hSβ
  have hμsum : (d+1 : ℝ)*μ = θ := by
    dsimp [μ]
    field_simp
  have hq : 0 ≤ 2*(d : ℝ)^2*ξ+μ := by positivity
  have hjR : (j : ℝ) ≤ d := by exact_mod_cast hj
  have hloss : (j : ℝ)*(2*(d : ℝ)^2*ξ+μ)+μ ≤ Cd*ξ+θ := by
    have hstep := mul_le_mul_of_nonneg_right hjR hq
    dsimp [Cd]
    nlinarith
  have hspos : 0 ≤ X.width := by linarith
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hloss) hspos)
  exact (mul_le_mul_of_nonneg_left he (RankCore.sigma_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _ _ _)).trans hbound
theorem budget_rank_proof (d : ℕ) (hd : 3 ≤ d) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ θ > 0, ∀ α₀ > 0, ∃ θ₁ > 0, ∃ s₁ : ℝ,
      ∀ (P : Finset (Pt d)) (X : Piece d) (ξ K : ℝ), 0 < ξ → 1 ≤ K →
        PieceGood P θ₁ ξ K X → s₁ ≤ X.width →
        ∀ j : ℕ, j ≤ d → ∀ b : ℝ, OnPlateau X.path.time j ξ b →
          1 ≤ testDeg (cfgB P) X.width b →
          ∀ S ⊆ X.pts, α₀ * X.pts.card ≤ S.card →
            sigma (cfgB P) X.width X.path.time b * Real.exp (-(Cd*ξ+θ)*X.width) ≤
              hilbertOfSet (toC '' (S : Set (Pt d))) ⌊testDeg (cfgB P) X.width b⌋₊ := by
  obtain ⟨Cd, hCd, hreal⟩ := budget_rank_real d hd
  refine ⟨Cd, hCd, ?_⟩
  intro θ hθ α hα
  obtain ⟨θ₁, hθ₁, s₁, hbound⟩ := hreal θ hθ (α : ℝ) (by exact_mod_cast hα)
  refine ⟨θ₁, hθ₁, s₁, ?_⟩
  intro P X ξ K hξ hK hX hs j hj b hb hT S hS hdensity
  exact hbound P X ξ K hξ hK hX hs j hj b hb hT S hS (by exact_mod_cast hdensity)
end
end DistinctDistances.TrackD
end

-- DistinctDistances.TrackD.Profiles.DProfiles2Aux
noncomputable section
namespace DistinctDistances
namespace TrackD
theorem dprofiles2_pointIdeal_injective {n : ℕ} :
    Function.Injective (pointIdeal (n := n)) := by
  classical
  intro x y hxy
  funext i
  have hxmem : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal x := by
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hz' : z = x := Set.mem_singleton_iff.mp hz
    subst z
    simp
  have hymem : MvPolynomial.X i - MvPolynomial.C (x i) ∈ pointIdeal y := by
    rw [← hxy]
    exact hxmem
  have hyvan : MvPolynomial.X i - MvPolynomial.C (x i) ∈
      MvPolynomial.vanishingIdeal ℂ {y} := by
    simpa [pointIdeal] using hymem
  have heval := MvPolynomial.mem_vanishingIdeal_iff.mp hyvan y (by simp)
  have hcoord : y i - x i = 0 := by simpa using heval
  exact (sub_eq_zero.mp hcoord).symm
noncomputable def dprofiles2ComponentFamily {n : ℕ} (I : Ideal (Poly n)) :
    Finset (AffineVariety n) := by
  classical
  letI : Fintype {Q : Ideal (Poly n) // Q ∈ I.minimalPrimes} :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) I).fintype
  exact Finset.univ.image fun Q : {Q : Ideal (Poly n) // Q ∈ I.minimalPrimes} =>
    (⟨Q.1, Q.2.isPrime.isRadical⟩ : AffineVariety n)
theorem dprofiles2_mem_componentFamily {n : ℕ} (I : Ideal (Poly n))
    (Z : AffineVariety n) :
    Z ∈ dprofiles2ComponentFamily I ↔ Z.ideal ∈ I.minimalPrimes := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨Q, hQ, hZ⟩
    have hideal : Q.1 = Z.ideal := by
      cases hZ
      rfl
    simpa [hideal] using Q.2
  · intro hZ
    letI : Fintype {Q : Ideal (Poly n) // Q ∈ I.minimalPrimes} :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) I).fintype
    refine Finset.mem_image.mpr ⟨⟨Z.ideal, hZ⟩, Finset.mem_univ _, ?_⟩
    apply AffineVariety.ext
    rfl
noncomputable def dprofiles2ComponentsMeeting {n : ℕ} (I : Ideal (Poly n))
    (S : Finset (Pt n)) : Finset (AffineVariety n) := by
  classical
  exact (dprofiles2ComponentFamily I).filter (fun Z => ∃ x ∈ S, toC x ∈ Z)
theorem dprofiles2_minimal_of_intermediate {n : ℕ} (I J : Ideal (Poly n))
    (P : Ideal (Poly n)) (hIJ : I ≤ J) (hJP : J ≤ P)
    (hP : P ∈ I.minimalPrimes) : P ∈ J.minimalPrimes := by
  change Minimal (fun Q : Ideal (Poly n) => Q.IsPrime ∧ J ≤ Q) P
  refine ⟨⟨hP.isPrime, hJP⟩, ?_⟩
  intro Q hQ hQP
  exact hP.2 ⟨hQ.1, hIJ.trans hQ.2⟩ hQP
private theorem dprofiles2_range_fin_succ {α : Type*} {n : ℕ}
    (f : Fin (n + 1) → α) :
    Set.range f = {f 0} ∪ Set.range (fun i : Fin n => f i.succ) := by
  ext z
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩
private theorem dprofiles2_cut_ideal_split {n m : ℕ} (V : AffineVariety n)
    (f : Fin (m + 1) → Poly n) :
    V.ideal ⊔ Ideal.span (Set.range f) =
      (V.ideal ⊔ Ideal.span {f 0}) ⊔ Ideal.span (Set.range (fun i : Fin m => f i.succ)) := by
  rw [dprofiles2_range_fin_succ f, Ideal.span_union]
  exact (sup_assoc _ _ _).symm
def dprofiles2PrefixCut {d j : ℕ} (π : CutPath d) (hj : j ≤ d)
    (i : Fin j) : Poly d :=
  π.cut ⟨i.val, i.isLt.trans_le hj⟩
private def dprofiles2FinPrefixEquiv {d j : ℕ} (hj : j ≤ d) :
    Fin j ≃ {i : Fin d // i.val < j} where
  toFun i := ⟨⟨i.val, i.isLt.trans_le hj⟩, i.isLt⟩
  invFun i := ⟨i.1.val, i.2⟩
  left_inv i := by apply Fin.ext; rfl
  right_inv i := by apply Subtype.ext; apply Fin.ext; rfl
private theorem dprofiles2_prod_prefix {d j : ℕ} (hj : j ≤ d)
    (g : Fin d → ℝ) :
    (∏ i : Fin j, g ⟨i.val, i.isLt.trans_le hj⟩) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), g i := by
  let e := dprofiles2FinPrefixEquiv hj
  calc
    (∏ i : Fin j, g ⟨i.val, i.isLt.trans_le hj⟩) =
        ∏ i : Fin j, g (e i).1 := by rfl
    _ = ∏ i : {i : Fin d // i.val < j}, g i.1 := Equiv.prod_comp e (fun i => g i.1)
    _ = ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < j), g i := by
      symm
      exact Finset.prod_subtype (Finset.univ.filter (fun i : Fin d => i.val < j))
        (by intro i; simp) g
private def dprofiles2FinTailEquiv {d j : ℕ} (hj : j ≤ d) :
    Fin (d - j) ≃ {i : Fin d // j ≤ i.val} where
  toFun i := by
    have hsum : j + (d - j) = d := Nat.add_sub_of_le hj
    refine ⟨⟨j + i.val, ?_⟩, ?_⟩
    · exact (Nat.add_lt_add_left i.isLt j).trans_le (le_of_eq hsum)
    · exact Nat.le_add_right _ _
  invFun i := ⟨i.1.val - j, by omega⟩
  left_inv i := by apply Fin.ext; dsimp; omega
  right_inv i := by apply Subtype.ext; apply Fin.ext; dsimp; omega
private theorem dprofiles2_prod_tail {d j : ℕ} (hj : j ≤ d)
    (g : Fin d → ℝ) :
    (∏ i : Fin (d - j), g ⟨j + i.val, by omega⟩) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val), g i := by
  let e := dprofiles2FinTailEquiv hj
  calc
    (∏ i : Fin (d - j), g ⟨j + i.val, by omega⟩) =
        ∏ i : Fin (d - j), g (e i).1 := by rfl
    _ = ∏ i : {i : Fin d // j ≤ i.val}, g i.1 := Equiv.prod_comp e (fun i => g i.1)
    _ = ∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ i.val), g i := by
      symm
      exact Finset.prod_subtype (Finset.univ.filter (fun i : Fin d => j ≤ i.val))
        (by intro i; simp) g
theorem dprofiles2_system_eq_prefix {d j : ℕ} (π : CutPath d) (hj : j ≤ d) :
    π.system j = Ideal.span (Set.range (dprofiles2PrefixCut π hj)) := by
  have hset :
      {p | ∃ i : Fin d, i.val < j ∧ π.cut i = p} =
        Set.range (dprofiles2PrefixCut π hj) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i.val, hi⟩, ?_⟩
      simp [dprofiles2PrefixCut]
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.val, i.isLt.trans_le hj⟩, i.isLt, ?_⟩
      simpa [dprofiles2PrefixCut] using hi
  change Ideal.span {p | ∃ i : Fin d, i.val < j ∧ π.cut i = p} = _
  exact congrArg Ideal.span hset
theorem dprofiles2_cut_degree_pos {d : ℕ} (P : Finset (Pt d)) (X : Piece d)
    (θ ξ K : ℝ) (hX : PieceGood P θ ξ K X) (hpts : X.pts.Nonempty) (i : Fin d) :
    1 ≤ (X.path.cut i).totalDegree := by
  classical
  obtain ⟨x, hx⟩ := hpts
  have hsysPoint : X.path.system i.val ≤ pointIdeal (toC x) := by
    apply Ideal.span_le.mpr
    rintro p ⟨k, hk, rfl⟩
    change X.path.cut k ∈ MvPolynomial.vanishingIdeal ℂ {toC x}
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hyx : y = toC x := Set.mem_singleton_iff.mp hy
    subst y
    exact hX.vanish x hx k
  letI : (pointIdeal (toC x)).IsPrime := (pointIdeal_isMaximal (toC x)).isPrime
  obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le hsysPoint
  let Y : AffineVariety d := ⟨q, hq.isPrime.isRadical⟩
  have hYlocal : Y ∈ X.path.localCarriers i.val (toC x) := by
    constructor
    · change q ∈ (X.path.system i.val).minimalPrimes
      exact hq
    · intro p hp
      have hp' : p ∈ pointIdeal (toC x) := hqle hp
      change p ∈ MvPolynomial.vanishingIdeal ℂ {toC x} at hp'
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hp' (toC x) (by simp)
  have hproper : X.path.cut i ∉ q := hX.proper x hx i Y hYlocal
  by_contra hdeg
  have hdeg0 : (X.path.cut i).totalDegree = 0 := by omega
  have hconst := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdeg0
  have hcoef : (X.path.cut i).coeff 0 = 0 := by
    have hEval := hX.vanish x hx i
    rw [hconst, MvPolynomial.eval_C] at hEval
    exact hEval
  have hcut0 : X.path.cut i = 0 := by
    rw [hconst, hcoef]
    exact MvPolynomial.C_0
  exact hproper (hcut0 ▸ Ideal.zero_mem q)
theorem dprofiles2_prefix_degree_product {d : ℕ} (P : Finset (Pt d)) (X : Piece d)
    (θ : ℝ)
    (hdeg : ∀ i, ((X.path.cut i).totalDegree : ℝ) ≤
      testDeg (cfgB P) X.width (X.path.time i + θ))
    (j : ℕ) (hj : j ≤ d) :
    (∏ i : Fin j, ((X.path.cut ⟨i.val, i.isLt.trans_le hj⟩).totalDegree : ℝ)) ≤
      eScale (cfgB P) X.width X.path.time j * Real.exp ((j : ℝ) * θ * X.width) := by
  classical
  have hterm (i : Fin d) :
      ((X.path.cut i).totalDegree : ℝ) ≤
        cutScale (cfgB P) X.width X.path.time i * Real.exp (θ * X.width) := by
    calc
      ((X.path.cut i).totalDegree : ℝ) ≤
          testDeg (cfgB P) X.width (X.path.time i + θ) := hdeg i
      _ = cutScale (cfgB P) X.width X.path.time i * Real.exp (θ * X.width) := by
        simp only [testDeg, cutScale]
        rw [show (X.path.time i + θ) * X.width =
          X.path.time i * X.width + θ * X.width by ring, Real.exp_add]
        ring
  have hprod :
      (∏ i : Fin j, ((X.path.cut ⟨i.val, i.isLt.trans_le hj⟩).totalDegree : ℝ)) ≤
        ∏ i : Fin j,
          (cutScale (cfgB P) X.width X.path.time ⟨i.val, i.isLt.trans_le hj⟩ *
            Real.exp (θ * X.width)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact Nat.cast_nonneg _
    · intro i hi
      exact hterm ⟨i.val, i.isLt.trans_le hj⟩
  calc
    _ ≤ ∏ i : Fin j,
        (cutScale (cfgB P) X.width X.path.time ⟨i.val, i.isLt.trans_le hj⟩ *
          Real.exp (θ * X.width)) := hprod
    _ = (∏ i : Fin j, cutScale (cfgB P) X.width X.path.time
          ⟨i.val, i.isLt.trans_le hj⟩) * Real.exp ((j : ℝ) * θ * X.width) := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const, Finset.card_fin, Real.exp_nat_mul, mul_assoc]
    _ = eScale (cfgB P) X.width X.path.time j *
          Real.exp ((j : ℝ) * θ * X.width) := by
        rw [dprofiles2_prod_prefix hj]
        rfl
theorem dprofiles2_tail_degree_product {d : ℕ} (P : Finset (Pt d)) (X : Piece d)
    (θ : ℝ)
    (hdeg : ∀ i, ((X.path.cut i).totalDegree : ℝ) ≤
      testDeg (cfgB P) X.width (X.path.time i + θ))
    (j : ℕ) (hj : j ≤ d) :
    (∏ i : Fin (d - j),
      ((X.path.cut ⟨j + i.val, by omega⟩).totalDegree : ℝ)) ≤
      tailScale (cfgB P) X.width X.path.time j * Real.exp (((d - j : ℕ) : ℝ) * θ * X.width) := by
  classical
  have hterm (i : Fin d) :
      ((X.path.cut i).totalDegree : ℝ) ≤
        cutScale (cfgB P) X.width X.path.time i * Real.exp (θ * X.width) := by
    calc
      ((X.path.cut i).totalDegree : ℝ) ≤
          testDeg (cfgB P) X.width (X.path.time i + θ) := hdeg i
      _ = cutScale (cfgB P) X.width X.path.time i * Real.exp (θ * X.width) := by
        simp only [testDeg, cutScale]
        rw [show (X.path.time i + θ) * X.width =
          X.path.time i * X.width + θ * X.width by ring, Real.exp_add]
        ring
  have hprod :
      (∏ i : Fin (d - j), ((X.path.cut ⟨j + i.val, by omega⟩).totalDegree : ℝ)) ≤
        ∏ i : Fin (d - j),
          (cutScale (cfgB P) X.width X.path.time ⟨j + i.val, by omega⟩ *
            Real.exp (θ * X.width)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact Nat.cast_nonneg _
    · intro i hi
      exact hterm ⟨j + i.val, by omega⟩
  calc
    _ ≤ ∏ i : Fin (d - j),
        (cutScale (cfgB P) X.width X.path.time ⟨j + i.val, by omega⟩ *
          Real.exp (θ * X.width)) := hprod
    _ = (∏ i : Fin (d - j), cutScale (cfgB P) X.width X.path.time
          ⟨j + i.val, by omega⟩) *
          Real.exp (((d - j : ℕ) : ℝ) * θ * X.width) := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_const, Finset.card_fin, Real.exp_nat_mul, mul_assoc]
    _ = tailScale (cfgB P) X.width X.path.time j *
          Real.exp (((d - j : ℕ) : ℝ) * θ * X.width) := by
        rw [dprofiles2_prod_tail hj]
        rfl
def dprofiles2TailCut {d j : ℕ} (π : CutPath d) (hj : j ≤ d)
    (i : Fin (d - j)) : Poly d :=
  π.cut ⟨j + i.val, by omega⟩
theorem dprofiles2_final_point_minimal {d : ℕ} (P : Finset (Pt d)) (X : Piece d)
    (θ ξ K : ℝ) (hX : PieceGood P θ ξ K X) (x : Pt d) (hx : x ∈ X.pts)
    (j : ℕ) (hj : j ≤ d) (Z : AffineVariety d)
    (hZ : Z ∈ X.path.localCarriers j (toC x)) :
    pointIdeal (toC x) ∈
      (Z.ideal ⊔ Ideal.span (Set.range (dprofiles2TailCut X.path hj))).minimalPrimes := by
  classical
  let Ktail : Ideal (Poly d) :=
    Z.ideal ⊔ Ideal.span (Set.range (dprofiles2TailCut X.path hj))
  have hZmin : Z.ideal ∈ (X.path.system j).minimalPrimes := hZ.1
  have hZle : X.path.system j ≤ Z.ideal := hZmin.le
  have htailPoint : Ideal.span (Set.range (dprofiles2TailCut X.path hj)) ≤
      pointIdeal (toC x) := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    have heval : MvPolynomial.eval (toC x) (dprofiles2TailCut X.path hj i) = 0 :=
      hX.vanish x hx ⟨j + i.val, by omega⟩
    change dprofiles2TailCut X.path hj i ∈ MvPolynomial.vanishingIdeal ℂ {toC x}
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hyx : y = toC x := Set.mem_singleton_iff.mp hy
    subst y
    exact heval
  have hKtailPoint : Ktail ≤ pointIdeal (toC x) := sup_le (by
    intro p hp
    have hxZ : MvPolynomial.eval (toC x) p = 0 := hZ.2 p hp
    change p ∈ pointIdeal (toC x)
    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have hyx : y = toC x := Set.mem_singleton_iff.mp hy
    subst y
    exact hxZ) htailPoint
  have hsystemFinal : X.path.system d ≤ Ktail := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, hi, rfl⟩
    by_cases hij : i.val < j
    · have hp : X.path.cut i ∈ X.path.system j := by
        change X.path.cut i ∈ Ideal.span {q | ∃ k : Fin d, k.val < j ∧ X.path.cut k = q}
        exact Ideal.subset_span ⟨i, hij, rfl⟩
      exact Ideal.mem_sup_left (hZle hp)
    · have hjle : j ≤ i.val := by omega
      let k : Fin (d - j) := ⟨i.val - j, by omega⟩
      have heq : X.path.cut i = dprofiles2TailCut X.path hj k := by
        unfold dprofiles2TailCut
        congr 1
        apply Fin.ext
        dsimp [k]
        omega
      rw [heq]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range.mpr ⟨k, rfl⟩))
  have hpointMax : (pointIdeal (toC x)).IsMaximal := pointIdeal_isMaximal _
  letI : (pointIdeal (toC x)).IsPrime := hpointMax.isPrime
  have hminimal : Ideal.IsMinimalPrime Ktail (pointIdeal (toC x)) := by
    change Minimal (fun J : Ideal (Poly d) => J.IsPrime ∧ Ktail ≤ J)
      (pointIdeal (toC x))
    refine ⟨⟨hpointMax.isPrime, hKtailPoint⟩, ?_⟩
    intro J hJ hJP
    have hsystemJ : X.path.system d ≤ J := hsystemFinal.trans hJ.2
    letI : J.IsPrime := hJ.1
    obtain ⟨q, hq, hqJ⟩ := Ideal.exists_minimalPrimes_le hsystemJ
    let W : AffineVariety d := ⟨q, hq.isPrime.isRadical⟩
    have hxW : toC x ∈ W := by
      intro p hp
      have hqpoint : q ≤ pointIdeal (toC x) := hqJ.trans hJP
      have hp' : p ∈ pointIdeal (toC x) := hqpoint hp
      change p ∈ MvPolynomial.vanishingIdeal ℂ {toC x} at hp'
      exact MvPolynomial.mem_vanishingIdeal_iff.mp hp' (toC x) (by simp)
    have hWlocal : W ∈ X.path.localCarriers d (toC x) := by
      constructor
      · change q ∈ (X.path.system d).minimalPrimes
        exact hq
      · exact hxW
    have hWdim := prof_partition_pure X x hx (hX.vanish x hx) (hX.proper x hx)
      d (by omega) W hWlocal
    letI : W.ideal.IsPrime := hWdim.1
    have hWdim0 : W.dimension = 0 := by simpa using hWdim.2
    have hWmax := OAI.QuarticPowerFree.zeroDim_isMaximal W.ideal hWdim0
    have hWpoint : W.ideal ≤ pointIdeal (toC x) := hqJ.trans hJP
    have hWeq : W.ideal = pointIdeal (toC x) :=
      hWmax.eq_of_le hpointMax.ne_top hWpoint
    have hpointJ : pointIdeal (toC x) ≤ J := by
      rw [← hWeq]
      exact hqJ
    exact hpointJ
  exact hminimal
set_option maxHeartbeats 500000 in
theorem dprofiles2_isolated_cut_product_bound {n m : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (f : Fin m → Poly n) (S : Finset (Pt n))
    (hvan : ∀ x ∈ S, ∀ i, MvPolynomial.eval (toC x) (f i) = 0)
    (hdeg : ∀ i, 1 ≤ (f i).totalDegree)
    (hiso : ∀ x ∈ S, pointIdeal (toC x) ∈
      (V.ideal ⊔ Ideal.span (Set.range f)).minimalPrimes) :
    (S.card : ℚ) ≤ V.degree * ∏ i, (f i).totalDegree := by
  classical
  revert V hV f S hvan hdeg hiso
  induction m with
  | zero =>
      intro V hV f S hvan hdeg hiso
      letI : V.ideal.IsPrime := hV
      have hVdeg : (1 : ℚ) ≤ V.degree := by
        change (1 : ℚ) ≤ OAI.QuarticPowerFree.affineDegree V.ideal
        exact OAI.QuarticPowerFree.one_le_affineDegree V.ideal hV.ne_top
      have hpointEq (x : Pt n) (hx : x ∈ S) : pointIdeal (toC x) = V.ideal := by
        have hxiso := hiso x hx
        have hempty : Set.range f = ∅ := by simp
        simpa [hempty, Ideal.minimalPrimes_eq_subsingleton_self] using hxiso
      have hScard : S.card ≤ 1 := Finset.card_le_one.mpr (by
        intro x hx y hy
        have hIdeals : pointIdeal (toC x) = pointIdeal (toC y) :=
          (hpointEq x hx).trans (hpointEq y hy).symm
        have hxyC : toC x = toC y := dprofiles2_pointIdeal_injective hIdeals
        ext i
        exact Complex.ofReal_injective (congrFun hxyC i))
      have hcardQ : (S.card : ℚ) ≤ 1 := by exact_mod_cast hScard
      simpa using hcardQ.trans hVdeg
  | succ m ih =>
      intro V hV f S hvan hdeg hiso
      have hVdeg : (1 : ℚ) ≤ V.degree := by
        change (1 : ℚ) ≤ OAI.QuarticPowerFree.affineDegree V.ideal
        exact OAI.QuarticPowerFree.one_le_affineDegree V.ideal hV.ne_top
      let f₀ : Poly n := f 0
      let ft : Fin m → Poly n := fun i => f i.succ
      let Iall : Ideal (Poly n) := V.ideal ⊔ Ideal.span (Set.range f)
      let I₁ : Ideal (Poly n) := V.ideal ⊔ Ideal.span {f₀}
      have hsplit : Iall = I₁ ⊔ Ideal.span (Set.range ft) := by
        dsimp [Iall, I₁, f₀, ft]
        exact dprofiles2_cut_ideal_split V f
      have hdeg₀ : 1 ≤ f₀.totalDegree := hdeg 0
      have hdegTail : ∀ i, 1 ≤ (ft i).totalDegree := fun i => hdeg i.succ
      have hvanTail : ∀ x ∈ S, ∀ i, MvPolynomial.eval (toC x) (ft i) = 0 := by
        intro x hx i
        exact hvan x hx i.succ
      by_cases hf₀ : f₀ ∈ V.ideal
      · have hI₁ : I₁ = V.ideal := by
          dsimp [I₁]
          rw [sup_eq_left.mpr (Ideal.span_le.mpr (by
            intro p hp
            simpa only [Set.mem_singleton_iff] using hp ▸ hf₀))]
        have hIall : Iall = V.ideal ⊔ Ideal.span (Set.range ft) := by
          rw [hsplit, hI₁]
        have hisoTail : ∀ x ∈ S, pointIdeal (toC x) ∈
            (V.ideal ⊔ Ideal.span (Set.range ft)).minimalPrimes := by
          intro x hx
          simpa [← hIall] using hiso x hx
        have hcard := ih V hV ft S hvanTail hdegTail hisoTail
        have hcardCast : (S.card : ℚ) ≤
            V.degree * ∏ i : Fin m, ((ft i).totalDegree : ℚ) := by
          simpa only [Nat.cast_prod] using hcard
        have hVnonneg : 0 ≤ V.degree := le_trans (by norm_num) hVdeg
        have htailNonneg : 0 ≤ ∏ i : Fin m, ((ft i).totalDegree : ℚ) := by positivity
        have hprod :
            (∏ i : Fin (m + 1), (f i).totalDegree) =
              f₀.totalDegree * ∏ i : Fin m, (ft i).totalDegree := by
          simp [f₀, ft, Fin.prod_univ_succ]
        calc
            (S.card : ℚ) ≤ V.degree * ∏ i : Fin m, ((ft i).totalDegree : ℚ) := hcardCast
          _ ≤ V.degree * ((f₀.totalDegree : ℚ) * ∏ i : Fin m, ((ft i).totalDegree : ℚ)) := by
            apply mul_le_mul_of_nonneg_left _ hVnonneg
            have hdeg₀Q : (1 : ℚ) ≤ (f₀.totalDegree : ℚ) := by exact_mod_cast hdeg₀
            simpa using mul_le_mul_of_nonneg_right hdeg₀Q htailNonneg
          _ = V.degree * (↑(∏ i : Fin (m + 1), (f i).totalDegree) : ℚ) := by
            rw [hprod]
            simp only [Nat.cast_mul, Nat.cast_prod]
      · by_cases hSempty : S = ∅
        · subst S
          simp
          positivity
        · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
          obtain ⟨x, hx⟩ := hSne
          have hIallPoint : Iall ≤ pointIdeal (toC x) := (hiso x hx).le
          have hVle : V.ideal ≤ pointIdeal (toC x) := le_trans le_sup_left hIallPoint
          have hVdimpos : 0 < V.dimension := by
            by_contra hn
            have hdim0 : V.dimension = 0 := by omega
            letI : V.ideal.IsPrime := hV
            have hVmax := OAI.QuarticPowerFree.zeroDim_isMaximal V.ideal hdim0
            have hptmax := pointIdeal_isMaximal (toC x)
            have hEq : V.ideal = pointIdeal (toC x) := hVmax.eq_of_le hptmax.ne_top hVle
            have hf₀Point : f₀ ∈ pointIdeal (toC x) := by
              have hspan : f₀ ∈ Iall := by
                dsimp [Iall]
                exact Ideal.mem_sup_right
                  (Ideal.subset_span (Set.mem_range.mpr ⟨0, rfl⟩))
              exact hIallPoint hspan
            exact hf₀ (hEq.symm ▸ hf₀Point)
          let k : ℕ := V.dimension - 1
          have hdimV : V.dimension = k + 1 := by dsimp [k]; omega
          let F₁ := dprofiles2ComponentsMeeting I₁ S
          have hF₁ : ∀ Q ∈ F₁, Q.IsComponentOf I₁ := by
            intro Q hQ
            dsimp [F₁, dprofiles2ComponentsMeeting] at hQ
            exact dprofiles2_mem_componentFamily I₁ Q |>.mp (Finset.mem_filter.mp hQ).1
          have hbez₁ := TrackA.fa_bezout_proper_degree V hV f₀ hf₀ F₁ hF₁ k hdimV
          let S_Q (Q : AffineVariety n) : Finset (Pt n) :=
            S.filter (fun x => toC x ∈ Q)
          have hScover : S ⊆ F₁.biUnion S_Q := by
            intro y hy
            have hIy : I₁ ≤ pointIdeal (toC y) := by
              calc
                I₁ ≤ I₁ ⊔ Ideal.span (Set.range ft) := le_sup_left
                _ = Iall := hsplit.symm
                _ ≤ pointIdeal (toC y) := (hiso y hy).le
            letI : (pointIdeal (toC y)).IsPrime := (pointIdeal_isMaximal (toC y)).isPrime
            obtain ⟨q, hq, hqle⟩ := Ideal.exists_minimalPrimes_le hIy
            let Q : AffineVariety n := ⟨q, hq.isPrime.isRadical⟩
            have hQfam : Q ∈ F₁ := by
              change Q ∈ (dprofiles2ComponentFamily I₁).filter
                (fun Z => ∃ x ∈ S, toC x ∈ Z)
              apply Finset.mem_filter.mpr
              refine ⟨dprofiles2_mem_componentFamily I₁ Q |>.mpr hq, ?_⟩
              exact ⟨y, hy, by
                intro p hp
                have hp' : p ∈ pointIdeal (toC y) := hqle hp
                exact MvPolynomial.mem_vanishingIdeal_iff.mp hp' (toC y) (by simp)⟩
            exact Finset.mem_biUnion.mpr ⟨Q, hQfam, Finset.mem_filter.mpr ⟨hy, by
              intro p hp
              have hp' : p ∈ pointIdeal (toC y) := hqle hp
              exact MvPolynomial.mem_vanishingIdeal_iff.mp hp' (toC y) (by simp)⟩⟩
          have hcardCover :
              (S.card : ℚ) ≤ ∑ Q ∈ F₁, ((S_Q Q).card : ℚ) := by
            calc
              (S.card : ℚ) ≤ ((F₁.biUnion S_Q).card : ℚ) := by
                exact_mod_cast Finset.card_le_card hScover
              _ ≤ ∑ Q ∈ F₁, ((S_Q Q).card : ℚ) := by exact_mod_cast Finset.card_biUnion_le
          have hsumIh :
              (∑ Q ∈ F₁, ((S_Q Q).card : ℚ)) ≤
                (∏ i : Fin m, ((ft i).totalDegree : ℚ)) * ∑ Q ∈ F₁, Q.degree := by
            calc
              _ ≤ ∑ Q ∈ F₁, Q.degree * ∏ i : Fin m, ((ft i).totalDegree : ℚ) := by
                apply Finset.sum_le_sum
                intro Q hQ
                have hQfilter : Q ∈ (dprofiles2ComponentFamily I₁).filter
                    (fun Z => ∃ x ∈ S, toC x ∈ Z) := by
                  dsimp [F₁, dprofiles2ComponentsMeeting] at hQ
                  exact hQ
                have hQprime : Q.IsIrreducible := (dprofiles2_mem_componentFamily I₁ Q |>.mp
                  (Finset.mem_filter.mp hQfilter).1).isPrime
                have hKQ :
                    Iall ≤ Q.ideal ⊔ Ideal.span (Set.range ft) := by
                  rw [hsplit]
                  exact sup_le ((dprofiles2_mem_componentFamily I₁ Q |>.mp
                    (Finset.mem_filter.mp hQfilter).1).le.trans le_sup_left) le_sup_right
                have hIsoQ : ∀ x ∈ S_Q Q, pointIdeal (toC x) ∈
                    (Q.ideal ⊔ Ideal.span (Set.range ft)).minimalPrimes := by
                  intro x hxQ
                  have hQvar : toC x ∈ Q := (Finset.mem_filter.mp hxQ).2
                  have hQle : Q.ideal ≤ pointIdeal (toC x) := by
                    intro p hp
                    rw [pointIdeal, MvPolynomial.mem_vanishingIdeal_iff]
                    intro y hy
                    have hyx : y = toC x := Set.mem_singleton_iff.mp hy
                    subst y
                    exact hQvar p hp
                  have htaille : Ideal.span (Set.range ft) ≤ pointIdeal (toC x) := by
                    apply Ideal.span_le.mpr
                    rintro p ⟨i, rfl⟩
                    change ft i ∈ MvPolynomial.vanishingIdeal ℂ {toC x}
                    rw [MvPolynomial.mem_vanishingIdeal_iff]
                    intro y hy
                    have hyx : y = toC x := Set.mem_singleton_iff.mp hy
                    subst y
                    exact hvan x (Finset.mem_filter.mp hxQ).1 i.succ
                  exact dprofiles2_minimal_of_intermediate Iall
                    (Q.ideal ⊔ Ideal.span (Set.range ft)) (pointIdeal (toC x))
                    hKQ (sup_le hQle htaille) (hiso x (Finset.mem_filter.mp hxQ).1)
                have hvanQ : ∀ x ∈ S_Q Q, ∀ i, MvPolynomial.eval (toC x) (ft i) = 0 := by
                  intro x hxQ i
                  exact hvan x (Finset.mem_filter.mp hxQ).1 i.succ
                have hdegQ : ∀ i, 1 ≤ (ft i).totalDegree := hdegTail
                have hIH := ih Q hQprime ft (S_Q Q) hvanQ hdegQ hIsoQ
                simpa only [Nat.cast_prod] using hIH
              _ = _ := by rw [← Finset.sum_mul]; ring
          have hsumdegree : (∑ Q ∈ F₁, Q.degree) ≤ f₀.totalDegree * V.degree := hbez₁
          have hprodTailNonneg : 0 ≤ ∏ i : Fin m, ((ft i).totalDegree : ℚ) := by positivity
          have hprod :
              (∏ i : Fin (m + 1), (f i).totalDegree) =
                f₀.totalDegree * ∏ i : Fin m, (ft i).totalDegree := by
            simp [f₀, ft, Fin.prod_univ_succ]
          calc
            (S.card : ℚ) ≤ _ := hcardCover.trans hsumIh
            _ ≤ (∏ i : Fin m, ((ft i).totalDegree : ℚ)) *
                (f₀.totalDegree * V.degree) :=
                  mul_le_mul_of_nonneg_left hsumdegree hprodTailNonneg
            _ = V.degree * (↑(∏ i : Fin (m + 1), (f i).totalDegree) : ℚ) := by
                  rw [hprod]
                  simp only [Nat.cast_mul, Nat.cast_prod]
                  ring
theorem dprofiles2_hilbertOfSet_image_le_card {α : Type*} {n : ℕ} (f : α → Point n)
    (S : Finset α) (D : ℕ) :
    hilbertOfSet (f '' (S : Set α)) D ≤ S.card := by
  classical
  let U := {x : α // x ∈ S}
  let T : Set (Point n) := f '' (S : Set α)
  let V : AffineVariety n := AffineVariety.closure T
  let I : Submodule ℂ (Poly n) := V.ideal.restrictScalars ℂ
  let ev : Poly n →ₐ[ℂ] (U → ℂ) :=
    AlgHom.pi fun x => MvPolynomial.aeval (fun i => f x.1 i)
  have hev (p : Poly n) (x : U) : ev p x = MvPolynomial.eval (f x.1) p := by
    simp [ev]
  have hevIdeal : I ≤ LinearMap.ker ev.toLinearMap := by
    intro p hp
    rw [LinearMap.mem_ker]
    have hpV : p ∈ V.ideal := by simpa [I] using hp
    change p ∈ MvPolynomial.vanishingIdeal ℂ T at hpV
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hpV
    ext x
    change ev p x = 0
    rw [hev]
    exact hpV (f x.1) ⟨x.1, x.2, rfl⟩
  let evQ₀ : Poly n ⧸ I →ₗ[ℂ] (U → ℂ) := I.liftQ ev.toLinearMap hevIdeal
  have hevQ₀inj : Function.Injective evQ₀ := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro q hq
      change q = 0
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective I q
      rw [LinearMap.mem_ker] at hq
      rw [Submodule.liftQ_apply] at hq
      rw [Submodule.Quotient.mk_eq_zero]
      change p ∈ MvPolynomial.vanishingIdeal ℂ T
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have h := congrFun hq ⟨x, hx⟩
      change ev p ⟨x, hx⟩ = 0 at h
      rw [hev] at h
      exact h
    · exact bot_le
  let qEquiv : (Poly n ⧸ I) ≃ₗ[ℂ] (Poly n ⧸ V.ideal) :=
    Submodule.Quotient.restrictScalarsEquiv ℂ V.ideal
  let evQ : Poly n ⧸ V.ideal →ₗ[ℂ] (U → ℂ) := evQ₀.comp qEquiv.symm.toLinearMap
  have hevQinj : Function.Injective evQ := hevQ₀inj.comp qEquiv.symm.injective
  let evLin : V.restrictionSpace D →ₗ[ℂ] (U → ℂ) :=
    evQ.comp (Submodule.subtype (V.restrictionSpace D))
  have hevLinInj : Function.Injective evLin := by
    intro a b hab
    apply Subtype.ext
    exact hevQinj hab
  have hdim := LinearMap.finrank_le_finrank_of_injective hevLinInj
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  simpa [hilbertOfSet, V, T, U, AffineVariety.hilbert] using hdim
end TrackD
end DistinctDistances
end
