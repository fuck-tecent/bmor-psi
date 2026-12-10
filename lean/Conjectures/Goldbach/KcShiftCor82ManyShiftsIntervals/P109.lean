import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P101
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P080
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P044
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Final.
Source SHA256 069b4f9747b146145ab36011e278d36b9efa935cbe4acfd9807cb285aba8ebaa; Git blob ad00ae06aa2e6e54e59fbcf1d358b7f9c60779ae.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! H-C1, MinContrShift, assembly: Proposition 5.5 at the shift (`MinContrShiftStmt`).
Forked from KcTargetThm26BilinearV2/Minor/Contr.lean (`KcThm26.minContr`): the model moment
`MR` is identified with the moment of the forked operator (`SMP.moment`), whose position set
is the shifted box of radius `Wbox` (only primitivity and `1 ≤ s τ ≤ 16` are used), and the
numerical hypotheses of `moment_stepS` are checked for an admissible family with the marks
exponent `B = 10 (2k + 3A₀ + 1 + t + 2)`; the saving per step is `L^(-E₀)` because `t > E₀`. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

/-- The position set of the shifted model (Definition 5.3, frozen interface v3). -/
def wsetS (N : ℤ) (D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : Finset Point :=
  (Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)

/-- The parameters of the forked operator attached to the shifted model. -/
def mkP (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) : SMP where
  lam := lam
  Jn := KcShiftTII.Jpar x ι
  Rn := KcShiftTII.Rpar x ϱ
  A := A₀
  k := k
  η := η
  ψ := ψ
  H := Hx x N
  Jp := Finset.range k
  M := M₁
  N₀ := M₂
  Y := Y
  D := D
  s := s
  t := t₀
  r := r
  Lv := Real.log x
  hw := h
  wbox := wsetS N D Y M₁ M₂ Wbox s t₀ r
  wprim := fun _ hm => (Finset.mem_filter.mp hm).2.1
  wtau := fun _ hm => ⟨(Finset.mem_filter.mp hm).2.2.1, (Finset.mem_filter.mp hm).2.2.2.1⟩

set_option maxHeartbeats 4000000 in
theorem moment_eqS {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ)
    (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j)) :
    KcShiftTII.MR x N k lam η ψ A₀ h (KcShiftTII.Jpar x ι) (KcShiftTII.Rpar x ϱ) D Y M₁ M₂
        Wbox s t₀ r =
      (mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h).moment
        (2 * KcShiftTII.Rpar x ϱ) := by
  set P := mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hP
  have hAY : KcShiftTII.AY x N k lam Y = P.active := AY_eqS hg hdisj Y
  have hVV : KcShiftTII.Vmass x N k lam = VV lam (Hx x N) (Finset.range k) := (VV_eqS hg).symm
  have hκ : KcShiftTII.kappaJ x N k lam (KcShiftTII.Jpar x ι) = P.κ := by
    simp only [KcShiftTII.kappaJ, SMP.κ]
    rw [hVV]
    rfl
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (KcShiftTII.isProdOn x N k lam U) =
        P.productsOn (U.map Fin.valEmbedding) := fun U => productsOn_eqS hg U
  have hgood : ∀ cc ρ, KcShiftTII.goodState x N k lam D Y cc ρ ↔ P.good cc ρ := by
    intro cc ρ
    simp only [KcShiftTII.goodState, SMP.good]
    rw [hAY]
    refine and_congr Iff.rfl ?_
    refine Iff.trans ?_ (forall_fin_subsetsS _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_valS I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = P.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : P.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_mapS I).symm
    have hVo : VV P.lam P.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, ∑ p ∈ KcShiftTII.markSet x N k lam i, (1 : ℝ) / (p : ℝ) :=
      VV_mapS hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_mapS I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [SMP.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hC : (Finset.Icc 1 (8 * D * Y)).filter
      (KcShiftTII.isProdCard x N k lam (KcShiftTII.Jpar x ι + 1)) = P.cset := by
    ext cc
    simp only [SMP.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iffS hg _ cc)
  have hstates : KcShiftTII.relStates x N k lam (KcShiftTII.Jpar x ι) D Y M₁ M₂ Wbox s t₀ r =
      P.states := by
    unfold KcShiftTII.relStates SMP.states
    rw [hC]
    exact Finset.filter_congr (fun u _ => hgood u.2 _)
  unfold KcShiftTII.MR SMP.moment
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, hstates]
    refine and_congr_right (fun _ => ?_)
    simp only [KcShiftTII.validLoop, SMP.allowed, hAY]
    have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * KcShiftTII.Rpar x ϱ + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hzero]
    exact Iff.rfl
  intro γ _
  rw [hκ]
  apply congrArg (fun a : ℂ => (P.κ : ℂ) *
    (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [SMP.edge, hVV]
  rfl

set_option maxHeartbeats 4000000 in
theorem minContrShift_aux : KcShiftTII.MinContrShiftStmt := by
  intro θ₂ ζ ι ϱ hMP E₀ t A₀ k hE₀ hE₀t htA hk1 hιk η ψ hη hψ δ _hδ _hδ' N _hN
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, _hι, hιϱ, hϱ⟩ := hMP
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA0 : 0 ≤ A₀ := by linarith
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  set Bm : ℝ := 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) with hBm
  have hBpos : 0 < Bm := by rw [hBm]; linarith
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1
    with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 8 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ (1 - ϱ) ∧ 5 ≤ L ^ (1 - θ₂) ∧ 40 ≤ Bm * Real.log L :=
    (Filter.eventually_ge_atTop 8).and (((tendsto_rpow_atTop hg0).eventually_ge_atTop K1).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5).and
      ((Real.tendsto_log_atTop.const_mul_atTop hBpos).eventually_ge_atTop 40))))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 8)), le_max_left _ _, ?_⟩
  intro x hx lam hF M₁ M₂ Y D hMR h hh Wbox _hW0 _hWup s hs t₀ ht₀ r hr
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hxe : Real.exp (max L0 8) ≤ x := (le_max_right _ _).trans hx
  set L := Real.log x with hLdef
  have hLge : max L0 8 ≤ L := by
    rw [hLdef, ← Real.log_exp (max L0 8)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨hL8, hK1, hc3, hc4, hc5⟩ := hL0 L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hx1 : 1 ≤ x := by
    rw [← hxL]; exact Real.one_le_exp (by linarith)
  -- the family
  have h40 : 40 ≤ lam 1 := hc5.trans hF.1
  obtain ⟨hmono, hseven, hsum⟩ := fam_facts hk1 h40 hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hLθ : 5 * L ^ θ₂ ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg hLpos.le θ₂)
    rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
  have hfl : 5 * x - 1 ≤ (Nat.floor (5 * x) : ℝ) := by
    have := Nat.lt_floor_add_one (5 * x); linarith
  have hMx4 : 4 * x ≤ (Mx x N : ℝ) := by
    unfold Mx; push_cast
    have := (Nat.cast_nonneg (α := ℝ) N.natAbs)
    linarith
  have hgs : GoodScaleS x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · unfold sc
      rw [if_pos]
      intro i hi
      have h7 := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hp := hmono (i + 1) (by omega) (by omega)
      linarith
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j) := by
    have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p,
        p ∈ KcShiftTII.markSet x N k lam i → p ∉ KcShiftTII.markSet x N k lam j := by
      intro i j hlt p hi hj
      rw [mem_markSetS] at hi hj
      have h7 := hseven ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
      have hp := hmono ((i : ℕ) + 1) (by omega) (by omega)
      have : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hi.2.2.2, hj.2.2.1]
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt p hi hj
    · exact key j i hgt p hj hi
  -- the scale `Y`
  obtain ⟨_, _, _, _, hY1, hAYne, hD1, _, _⟩ := hMR
  obtain ⟨a, ha⟩ := hAYne
  unfold KcShiftTII.AY at ha
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (inA_iff_prodS hdisj a).mp haY.2
  have hfm := fun i => mem_markSetS.mp (hf i)
  have ha_up : (a : ℝ) ≤ Real.exp (L - 1) := by
    have hle : (a : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]; push_cast
      calc ∏ i, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfm i).2.2.2)
        _ = _ := (Real.exp_sum _ _).symm
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
    exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
  have haY4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log Y + 1 ≤ L := by
    have := Real.log_le_log hYpos (hYa.trans ha_up)
    rw [Real.log_exp] at this
    linarith
  have hYx : (Y : ℝ) ≤ x := by
    calc (Y : ℝ) ≤ Real.exp (L - 1) := hYa.trans ha_up
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = x := hxL
  have hYH : 4 * Y ≤ Hx x N := by
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_Hx x N)
  have hYlo : L ^ (Bm - 1) ≤ Y := by
    have hk0' : 0 < k := by omega
    have hdvd : f ⟨0, hk0'⟩ ∣ a := by
      rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hapos : 0 < a := by
      rw [hfa]; exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
    have hle : (f ⟨0, hk0'⟩ : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f ⟨0, hk0'⟩ : ℝ) := by simpa using (hfm ⟨0, hk0'⟩).2.2.1
    have hexp : L ^ Bm ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      linarith
    have hsplit : L ^ Bm = L ^ (Bm - 1) * L := by
      rw [← Real.rpow_add_one hLpos.ne']; ring_nf
    have hp := Real.rpow_nonneg hLpos.le (Bm - 1)
    nlinarith
  -- the parameters of the operator
  set P := mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hPdef
  have hH4 : 4 ≤ P.H := by
    show 4 ≤ Hx x N
    omega
  have hsc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hT : 40 ≤ lam (j + 1) := le_trans h40 (hmono (j + 1) (by omega) (by omega))
    have hfull := VJ_sum_inv_primes_exp_interval_ge hT
    have hsub : (Finset.Icc 1 ⌊Real.exp (2 * lam (j + 1))⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lam (j + 1)) < (p : ℝ)) ⊆ Pj lam (Hx x N) j := by
      intro p hp
      obtain ⟨hpI, hpr, hlo⟩ := Finset.mem_filter.mp hp
      have hple : (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (Real.exp_pos _).le)
      have hpM : (p : ℝ) ≤ Mx x N := hple.trans (exp_two_le hgs hjk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, ?_⟩,
        hpr, not_dvd_Hx hgs hjk hpr hlo, ?_, ?_⟩
      · exact (show p ≤ Mx x N by exact_mod_cast hpM).trans (Mx_le_Hx x N)
      · rw [hgs.1 j hjk]; exact hlo
      · rw [hgs.1 j hjk]; exact hple
    calc (1 : ℝ) / 30 ≤ 1 / 24 := by norm_num
      _ ≤ _ := hfull
      _ ≤ Vj lam (Hx x N) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : P.Jp.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold SMP.firstScale
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hgs.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : Bm * Real.log L ≤ P.firstScale := hF.1.trans hfs
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  -- the unlinked step
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have := Real.rpow_nonneg hLpos.le A₀
    nlinarith
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (Hx x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith
    exact absorb_unlS (by linarith) hCu htA hA0 hY10 hlogY (by linarith)
  -- the raw and major savings
  have hR : (P.R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hm : (((P.k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * k * L ^ ϱ := by
    push_cast
    show (k : ℝ) * (2 * (P.R : ℝ)) ≤ _
    nlinarith
  have hm1 : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hLpos.le ϱ)
    rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
    nlinarith
  have hsl : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    show L ^ (ι * k) ≤ (((KcShiftTII.Jpar x ι + 1) ^ k : ℕ) : ℝ)
    have hJ : L ^ ι ≤ (KcShiftTII.Jpar x ι : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ k
  have hraw := raw_numS (k := k) (t := t) hL1 hm (Nat.cast_nonneg _) hm1 hsl (by linarith) hfsB
    (by rw [hBm]; linarith)
  have hraw' : P.rawSaving (P.k * (2 * P.R)) ≤ (2 * k + 100) * L ^ (-2 * t) := hraw
  have hraw0 : 0 ≤ P.rawSaving (P.k * (2 * P.R)) := by unfold SMP.rawSaving; positivity
  have hK1a : 1 ≤ K1 := by
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    have : 0 ≤ 108 * K2 ^ 2 := by positivity
    rw [hK1def]; linarith
  have hgt : t - E₀ ≤ 2 * t := by linarith
  have hL2t : K1 ≤ L ^ (2 * t) := hK1.trans (Real.rpow_le_rpow_of_exponent_le hL1 hgt)
  have hraw1 : P.rawSaving (P.k * (2 * P.R)) ≤ 1 := by
    refine hraw'.trans ?_
    have hkk : 2 * (k : ℝ) + 100 ≤ L ^ (2 * t) := by
      refine le_trans ?_ hL2t
      have : 0 ≤ ((180 : ℝ) ^ k) ^ 2 := by positivity
      have h1 : 1 ≤ ((180 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; nlinarith
    have e : L ^ (2 * t) * L ^ (-2 * t) = 1 := by
      rw [← Real.rpow_add hLpos]; simp
    have := Real.rpow_pos_of_pos hLpos (-2 * t)
    nlinarith
  have hrawRC : ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
      ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R)))) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    have hc : (0 : ℝ) ≤ (180 : ℝ) ^ k := by positivity
    have hrl := Real.rpow_pos_of_pos hLpos (-2 * t)
    calc ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
          ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R))))
        ≤ ((180 : ℝ) ^ k * ((2 * k + 100) * L ^ (-2 * t))) * ((180 : ℝ) ^ k * 34) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hraw' hc)
            (mul_le_mul_of_nonneg_left (by linarith) hc) (by positivity) (by positivity)
      _ = (36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100)) / 36 * L ^ (-2 * t) := by ring
      _ ≤ K1 / 36 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hrl.le
          have : 0 ≤ 108 * K2 ^ 2 := by positivity
          rw [hK1def]; linarith
  have hmaj := maj_numS (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
    (fs := P.firstScale) hL1 (by positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
    (by rw [hBm]; linarith) (by rw [hBm]; linarith)
  have hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    refine hmaj.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    rw [hK1def]; linarith
  have hbound := moment_stepS P (E := E₀) hH4 hsc hv hηb hψe hψb hh hψ0 hL6 hP1 hYH h40' hun
    hrawRC hmajRC
  rw [moment_eqS η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf

/- The original model calculation has no shift-dependent constant or threshold. -/
set_option maxHeartbeats 4000000 in
theorem minContrShift_allN : (∀ (θ₂ ζ ι ϱ : ℝ), KcShiftTII.MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 1 ≤ k → ι * (k : ℝ) > 2 * t + ϱ →
  ∀ η ψ : ℝ → ℝ, KcShiftTII.IsBump η → KcShiftTII.IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ lam : ℕ → ℝ, KcShiftTII.Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, KcShiftTII.MinorRanges x δ N k lam (KcShiftTII.Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ KcShiftTII.Wpar (KcShiftTII.Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖KcShiftTII.MR x N k lam η ψ A₀ h (KcShiftTII.Jpar x ι) (KcShiftTII.Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (KcShiftTII.Rpar x ϱ : ℝ)) * E₀)) := by
  intro θ₂ ζ ι ϱ hMP E₀ t A₀ k hE₀ hE₀t htA hk1 hιk η ψ hη hψ δ _hδ _hδ'
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, _hι, hιϱ, hϱ⟩ := hMP
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA0 : 0 ≤ A₀ := by linarith
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  set Bm : ℝ := 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) with hBm
  have hBpos : 0 < Bm := by rw [hBm]; linarith
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1
    with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 8 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ (1 - ϱ) ∧ 5 ≤ L ^ (1 - θ₂) ∧ 40 ≤ Bm * Real.log L :=
    (Filter.eventually_ge_atTop 8).and (((tendsto_rpow_atTop hg0).eventually_ge_atTop K1).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5).and
      ((Real.tendsto_log_atTop.const_mul_atTop hBpos).eventually_ge_atTop 40))))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 8)), le_max_left _ _, ?_⟩
  intro x hx N _hN lam hF M₁ M₂ Y D hMR h hh Wbox _hW0 _hWup s hs t₀ ht₀ r hr
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hxe : Real.exp (max L0 8) ≤ x := (le_max_right _ _).trans hx
  set L := Real.log x with hLdef
  have hLge : max L0 8 ≤ L := by
    rw [hLdef, ← Real.log_exp (max L0 8)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨hL8, hK1, hc3, hc4, hc5⟩ := hL0 L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hx1 : 1 ≤ x := by
    rw [← hxL]; exact Real.one_le_exp (by linarith)
  -- the family
  have h40 : 40 ≤ lam 1 := hc5.trans hF.1
  obtain ⟨hmono, hseven, hsum⟩ := fam_facts hk1 h40 hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hLθ : 5 * L ^ θ₂ ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg hLpos.le θ₂)
    rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
  have hfl : 5 * x - 1 ≤ (Nat.floor (5 * x) : ℝ) := by
    have := Nat.lt_floor_add_one (5 * x); linarith
  have hMx4 : 4 * x ≤ (Mx x N : ℝ) := by
    unfold Mx; push_cast
    have := (Nat.cast_nonneg (α := ℝ) N.natAbs)
    linarith
  have hgs : GoodScaleS x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · unfold sc
      rw [if_pos]
      intro i hi
      have h7 := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hp := hmono (i + 1) (by omega) (by omega)
      linarith
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j) := by
    have key : ∀ i j : Fin k, (i : ℕ) < j → ∀ p,
        p ∈ KcShiftTII.markSet x N k lam i → p ∉ KcShiftTII.markSet x N k lam j := by
      intro i j hlt p hi hj
      rw [mem_markSetS] at hi hj
      have h7 := hseven ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by omega) (by omega)
      have hp := hmono ((i : ℕ) + 1) (by omega) (by omega)
      have : Real.exp (2 * lam ((i : ℕ) + 1)) ≤ Real.exp (lam ((j : ℕ) + 1)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [hi.2.2.2, hj.2.2.1]
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact key i j hlt p hi hj
    · exact key j i hgt p hj hi
  -- the scale `Y`
  obtain ⟨_, _, _, _, hY1, hAYne, hD1, _, _⟩ := hMR
  obtain ⟨a, ha⟩ := hAYne
  unfold KcShiftTII.AY at ha
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (inA_iff_prodS hdisj a).mp haY.2
  have hfm := fun i => mem_markSetS.mp (hf i)
  have ha_up : (a : ℝ) ≤ Real.exp (L - 1) := by
    have hle : (a : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]; push_cast
      calc ∏ i, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfm i).2.2.2)
        _ = _ := (Real.exp_sum _ _).symm
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
    exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
  have haY4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log Y + 1 ≤ L := by
    have := Real.log_le_log hYpos (hYa.trans ha_up)
    rw [Real.log_exp] at this
    linarith
  have hYx : (Y : ℝ) ≤ x := by
    calc (Y : ℝ) ≤ Real.exp (L - 1) := hYa.trans ha_up
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = x := hxL
  have hYH : 4 * Y ≤ Hx x N := by
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_Hx x N)
  have hYlo : L ^ (Bm - 1) ≤ Y := by
    have hk0' : 0 < k := by omega
    have hdvd : f ⟨0, hk0'⟩ ∣ a := by
      rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hapos : 0 < a := by
      rw [hfa]; exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
    have hle : (f ⟨0, hk0'⟩ : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f ⟨0, hk0'⟩ : ℝ) := by simpa using (hfm ⟨0, hk0'⟩).2.2.1
    have hexp : L ^ Bm ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      linarith
    have hsplit : L ^ Bm = L ^ (Bm - 1) * L := by
      rw [← Real.rpow_add_one hLpos.ne']; ring_nf
    have hp := Real.rpow_nonneg hLpos.le (Bm - 1)
    nlinarith
  -- the parameters of the operator
  set P := mkP x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hPdef
  have hH4 : 4 ≤ P.H := by
    show 4 ≤ Hx x N
    omega
  have hsc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hT : 40 ≤ lam (j + 1) := le_trans h40 (hmono (j + 1) (by omega) (by omega))
    have hfull := VJ_sum_inv_primes_exp_interval_ge hT
    have hsub : (Finset.Icc 1 ⌊Real.exp (2 * lam (j + 1))⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lam (j + 1)) < (p : ℝ)) ⊆ Pj lam (Hx x N) j := by
      intro p hp
      obtain ⟨hpI, hpr, hlo⟩ := Finset.mem_filter.mp hp
      have hple : (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (Real.exp_pos _).le)
      have hpM : (p : ℝ) ≤ Mx x N := hple.trans (exp_two_le hgs hjk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, ?_⟩,
        hpr, not_dvd_Hx hgs hjk hpr hlo, ?_, ?_⟩
      · exact (show p ≤ Mx x N by exact_mod_cast hpM).trans (Mx_le_Hx x N)
      · rw [hgs.1 j hjk]; exact hlo
      · rw [hgs.1 j hjk]; exact hple
    calc (1 : ℝ) / 30 ≤ 1 / 24 := by norm_num
      _ ≤ _ := hfull
      _ ≤ Vj lam (Hx x N) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : P.Jp.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    unfold SMP.firstScale
    rw [dif_pos hne]
    apply Finset.le_inf'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hgs.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : Bm * Real.log L ≤ P.firstScale := hF.1.trans hfs
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  -- the unlinked step
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have := Real.rpow_nonneg hLpos.le A₀
    nlinarith
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (Hx x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith
    exact absorb_unlS (by linarith) hCu htA hA0 hY10 hlogY (by linarith)
  -- the raw and major savings
  have hR : (P.R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hm : (((P.k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * k * L ^ ϱ := by
    push_cast
    show (k : ℝ) * (2 * (P.R : ℝ)) ≤ _
    nlinarith
  have hm1 : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hLpos.le ϱ)
    rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
    nlinarith
  have hsl : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    show L ^ (ι * k) ≤ (((KcShiftTII.Jpar x ι + 1) ^ k : ℕ) : ℝ)
    have hJ : L ^ ι ≤ (KcShiftTII.Jpar x ι : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ k
  have hraw := raw_numS (k := k) (t := t) hL1 hm (Nat.cast_nonneg _) hm1 hsl (by linarith) hfsB
    (by rw [hBm]; linarith)
  have hraw' : P.rawSaving (P.k * (2 * P.R)) ≤ (2 * k + 100) * L ^ (-2 * t) := hraw
  have hraw0 : 0 ≤ P.rawSaving (P.k * (2 * P.R)) := by unfold SMP.rawSaving; positivity
  have hK1a : 1 ≤ K1 := by
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    have : 0 ≤ 108 * K2 ^ 2 := by positivity
    rw [hK1def]; linarith
  have hgt : t - E₀ ≤ 2 * t := by linarith
  have hL2t : K1 ≤ L ^ (2 * t) := hK1.trans (Real.rpow_le_rpow_of_exponent_le hL1 hgt)
  have hraw1 : P.rawSaving (P.k * (2 * P.R)) ≤ 1 := by
    refine hraw'.trans ?_
    have hkk : 2 * (k : ℝ) + 100 ≤ L ^ (2 * t) := by
      refine le_trans ?_ hL2t
      have : 0 ≤ ((180 : ℝ) ^ k) ^ 2 := by positivity
      have h1 : 1 ≤ ((180 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; nlinarith
    have e : L ^ (2 * t) * L ^ (-2 * t) = 1 := by
      rw [← Real.rpow_add hLpos]; simp
    have := Real.rpow_pos_of_pos hLpos (-2 * t)
    nlinarith
  have hrawRC : ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
      ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R)))) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    have hc : (0 : ℝ) ≤ (180 : ℝ) ^ k := by positivity
    have hrl := Real.rpow_pos_of_pos hLpos (-2 * t)
    calc ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
          ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R))))
        ≤ ((180 : ℝ) ^ k * ((2 * k + 100) * L ^ (-2 * t))) * ((180 : ℝ) ^ k * 34) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hraw' hc)
            (mul_le_mul_of_nonneg_left (by linarith) hc) (by positivity) (by positivity)
      _ = (36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100)) / 36 * L ^ (-2 * t) := by ring
      _ ≤ K1 / 36 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hrl.le
          have : 0 ≤ 108 * K2 ^ 2 := by positivity
          rw [hK1def]; linarith
  have hmaj := maj_numS (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
    (fs := P.firstScale) hL1 (by positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
    (by rw [hBm]; linarith) (by rw [hBm]; linarith)
  have hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    refine hmaj.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    rw [hK1def]; linarith
  have hbound := moment_stepS P (E := E₀) hH4 hsc hv hηb hψe hψb hh hψ0 hL6 hP1 hYH h40' hun
    hrawRC hmajRC
  rw [moment_eqS η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf

end

end KcThm26.CM.KSC

namespace KcShiftTII.C1

/-- Proposition 5.5 at the shift (model bound), the block MinContrShift of blockII. -/
theorem minContrShift : MinContrShiftStmt := KcThm26.CM.KSC.minContrShift_aux

end KcShiftTII.C1

end SourcePart001

