import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SL69
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.STrans

/-! MinBadShift: the removal of the bad states at a fixed shift (Lemma I.5.4 at the shift,
Section 5.5 of the fixed-shift paper), `KcShiftTII.C2Bad.minBadShift : MinBadShiftStmt`.

Forked from KcTargetThm26BilinearV2/Minor/Bad.lean (origin/main): the abstract-mark version
`KcThm26.BadB.Sh.bad_core` (SL69) with the cell count of SCell (from the proved
FiberEquiShiftStmt), translated to the marks of the Defs by STrans.  The parameters are those
of Theorem 2.3: `A₀ = A0par`, marks `B0par ≥ 12 (2kι + E + 4C + 3A₀ + 3)`.  The constant is
`C' = 1`. -/

namespace KcShiftTII.C2Bad

open KcShiftTII

set_option maxHeartbeats 4000000 in
theorem minBadShift : MinBadShiftStmt := by
  classical
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨hθ₂, hθ₂h, hθζ, hζ1, _hζh, hι, hsum, hϱ, hδ0, hδ1, hC, hE, _hζβ, hF0, hk, hιk⟩ := hP
  have htp : Fpar C E ζ ζβ < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by
      nlinarith
    have h2 : 0 < min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
      lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par; linarith
  have hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hB₀' : 12 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    have hδ3 : δ ^ 3 ≤ 1 / 8 := by
      have := pow_le_pow_left₀ hδ0.le hδ1 3
      norm_num at this; linarith
    have hδ3p : 0 < δ ^ 3 := by positivity
    have hpos : 0 < 4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3 := by
      unfold A2par; nlinarith
    have h3 : 4800 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) ≤
        600 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) / δ ^ 3 := by
      rw [le_div_iff₀ hδ3p]; nlinarith
    have h4 : 600 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) / δ ^ 3 ≤
        B0par δ C E ζ ζβ ι ϱ k := by
      unfold B0par; exact le_max_right _ _
    have hι1 : ι < 1 := by linarith
    have hιk : (k : ℝ) * ι ≤ (k : ℝ) := by nlinarith
    have hA2 : A2par C E ζ ζβ ι ϱ k = (E + 10 * A0par C E ζ ζβ ι ϱ k + 1 +
        A0par C E ζ ζβ ι ϱ k + 4 * C + 4) / 2 := by unfold A2par; ring
    rw [hA2] at h3 h4
    linarith
  have hB₀2 : 2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) * ι := by positivity
    linarith
  obtain ⟨c₀, C_F, hc₀, hC_F, X₇, hcell⟩ :=
    KcThm26.BadB.Sh.cellProp_of_fiber C1.fiberEquiShift hδ0 N hN
  obtain ⟨X₀, _hX₀, hcore⟩ := KcThm26.BadB.Sh.bad_core (ι := ι) (ζ := ζ) (δ := δ) (η := η)
    (ψ := ψ) (E := E + 1) N hN hc₀ hC_F hcell hθ₂ hι hsum (by linarith) hA₀ hk hC (by linarith) hη.2.2 hψ.2.2.1
    hψ.2.2.2.1 hψ.2.2.2.2 hB₀' hδ0 hδ1
  obtain ⟨x₁, hx₁3, hx₁⟩ := HA.x_large (ζ := ζ) (k := k) N hθ₂ (by linarith) hθζ hk
  refine ⟨1, one_pos, max X₀ x₁, le_trans hx₁3 (le_max_right _ _), ?_⟩
  intro x hx A₀ lam hF M₁ M₂ a b c₂ d₂ Y D hMR hMa hb hMc hd α β hα hβ h hh J pairT pairA
  obtain ⟨hxpos, _h20', hNL, hθζL, _hkL⟩ := hx₁ x (le_trans (le_max_right _ _) hx)
  obtain ⟨h20, hθL, hNX, hc⟩ := hcore x (le_trans (le_max_left _ _) hx)
  obtain ⟨hM₁, hM₂, hX34, _hX1, hY1, hAYne, hD1, _hDlo, hDhi⟩ := hMR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  -- the trivial case of an empty interval
  by_cases hab : a ≤ b ∧ c₂ ≤ d₂
  swap
  · have hf0 : ∀ u, fD x ζ a b c₂ d₂ α β u = 0 := by
      intro u
      unfold fD
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hab
      obtain ⟨h1', -⟩ := Finset.mem_filter.1 h1
      obtain ⟨h11, h12⟩ := Finset.mem_Ioc.1 h1'
      obtain ⟨h21, h22⟩ := Finset.mem_Ioc.1 h2
      exact ⟨by omega, by omega⟩
    have hT0 : pairT = 0 := by
      simp only [pairT, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    have hA0 : pairA = 0 := by
      simp only [pairA, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    rw [hT0, hA0, sub_zero, norm_zero]
    have : (0 : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by positivity
    linarith
  obtain ⟨hab', hcd⟩ := hab
  -- the abstract marks
  obtain ⟨hMH, hK⟩ := KcThm26.BadB.Sh.MHs_of_family hF hB₀2 hθ₂h hk h20 hθL
  have hBd : x ≤ ((Nat.floor (5 * x) + N.natAbs : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (5 * x)
    push_cast
    have h2 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have hx3 : 3 ≤ x := le_trans hx₁3 (le_trans (le_max_right _ _) hx)
    linarith
  have hB0 : 0 < B0par δ C E ζ ζβ ι ϱ k := by linarith
  have hlam1 : L ≤ Real.exp (lam 1) := by
    have h1 : B0par δ C E ζ ζβ ι ϱ k * Real.log L ≤ lam 1 := hF.1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h2 : Real.log L ≤ lam 1 := by nlinarith
    calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.2 h2
  have hNl1 : (N.natAbs : ℝ) < Real.exp (lam 1) := by linarith
  have hP' : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ markSet x N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply KcThm26.BadB.Sh.inInt_iff_mark_s hj _ hxpos hN
    · have h1 : lam 1 ≤ lam (j + 1) := HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
      have := Real.exp_le_exp.2 h1
      linarith
    · have h1 := hMH.le_K (Finset.mem_range.2 hj)
      rw [KcThm26.BadB.LamExt_lt hj] at h1
      exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  have hA' := fun a => (KcThm26.BadB.Sh.inA_iff_old_s hdisj hP' a).symm
  have hV := (KcThm26.BadB.Sh.Vmass_eq_s hP').symm
  have hPC := fun m c => (KcThm26.BadB.Sh.prodCard_iff_s (x := x) (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP' j hj p).1 hp
      · intro hp; exact ⟨(HA.mem_markSet.1 hp).1, (hP' j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (KcThm26.BadB.Sh.good_iff_s hP' A Y D c r).symm
  dsimp only at hG
  have hz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h2 : L ≤ (L ^ ζ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (ζ * ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hL1.le (by push_cast; linarith)
    have h0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hLpos.le ζ
    have h3 := Real.quadratic_le_exp_of_nonneg h0
    linarith
  have hIM : (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N.natAbs) =
      (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) := by
    apply Finset.filter_congr
    intro m _
    constructor
    · exact fun h => h.1
    · intro hm
      refine ⟨hm, ?_⟩
      rcases hm with rfl | hm
      · exact Nat.coprime_one_left _
      · rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        by_contra hg
        have hpf := Nat.minFac_dvd (Nat.gcd N.natAbs m)
        have hp := Nat.minFac_prime hg
        have h1 : (Nat.gcd N.natAbs m).minFac ∣ m := hpf.trans (Nat.gcd_dvd_right _ _)
        have h2 : (Nat.gcd N.natAbs m).minFac ∣ N.natAbs := hpf.trans (Nat.gcd_dvd_left _ _)
        have h3 : m.minFac ≤ (Nat.gcd N.natAbs m).minFac := Nat.minFac_le_of_dvd hp.two_le h1
        have h4 : (Nat.gcd N.natAbs m).minFac ≤ N.natAbs :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) h2
        have h5 : (m.minFac : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h3.trans h4
        linarith
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
    have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have hx34 : (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
      have h1 : (N.natAbs : ℝ) + 1 ≤ Real.exp ((N.natAbs : ℝ)) := Real.add_one_le_exp _
      have h2 : Real.exp ((N.natAbs : ℝ)) ≤ x ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hxpos]
        apply Real.exp_le_exp.2
        have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
        try rw [← hLdef]
        linarith
      linarith
    have h0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have h5 : (M₁ : ℝ) * (M₂ : ℝ) ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hY1r h0
      linarith
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := hx34
      _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := hX34
      _ ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := h5
      _ = (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by ring
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
            a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAYne
    refine ⟨a₀, ?_⟩
    unfold AY at ha₀
    rw [Finset.mem_filter] at ha₀ ⊢
    exact ⟨ha₀.1, (hA' a₀).2 ha₀.2⟩
  have key := hc (Nat.floor (5 * x) + N.natAbs) hBd (KcThm26.BadB.LamExt k lam)
    (Finset.range k) (lam 1) _ hMH hF.1 hK M₁ M₂ a b c₂ d₂ Y D hM₁ hM₂ hMa hab' hb hMc hcd hd
    hY1 hNYM hAY' hD1 hDhi α β hα hβ h hh
  dsimp only at key
  simp only [hA', hV, hPC] at key
  rw [hIM] at key
  have hAYeq : AY x N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun y => InA x N k lam y) := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hfin : ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := by
    simp only [pairT, pairA, J, KT, KA, fD, stateSet, kappaJ, Hmin, minorArcs, majorArcs,
      boxD, inFiber, rFib, goodState, isProdCard, isProdOn, distInt, Jpar]
    convert key using 30
    all_goals first
      | exact Iff.rfl
      | exact hAYeq
      | (rw [hAYeq]; exact Iff.symm (hG _ Y D _ _))
      | (simp only [hAYeq]; exact Iff.symm (hG _ Y D _ _))
  calc ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := hfin
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by
        rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]

end KcShiftTII.C2Bad
