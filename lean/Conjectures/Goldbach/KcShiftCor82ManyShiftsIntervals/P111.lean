import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P059
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P104

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.L93.
Source SHA256 97615a810bbda17658c02d690fe9a82e6489f8b5d0cbc9534b76736900fdfec8; Git blob 66c3bfcbdd33ea4ca16da38df897d0c7d8506fc0.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Block 2a of the minor-arc reduction: `KcShiftTII.C2Red.lem93ShiftAbs : Lem93ShiftAbsStmt`,
from `L93.lemma93_dyadic_sum_bound_s` (L93Core) with `Hb = ⌊x⌋`; the marks exceed `|N|`
and lie below `exp(L^ζ)`, so the coprimality to `N` of the rough `m` is automatic. -/

namespace KcShiftTII.C2Red

open KcShiftTII

open Classical in
theorem lem93ShiftAbs : Lem93ShiftAbsStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨hθ₂, hθ₂h, hθζ, hζ1, _hζh, hι, _hsum, _hϱ, hδ0, _hδ1, hC, hE, _hζβ, _hF0, hk,
    _hιk⟩ := hP
  have hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hA₀ : 0 ≤ A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar
    have h1 : 0 < Fpar C E ζ ζβ := _hF0
    have h2 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by nlinarith
    have h3 := lt_min one_pos h2
    linarith
  have hB₀2 : 2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) * ι := by positivity
    linarith
  have hB0 : 0 < B0par δ C E ζ ζβ ι ϱ k := by linarith
  obtain ⟨x₁, hx₁3, hx₁⟩ := HA.x_large (ζ := ζ) (k := k) N hθ₂ (by linarith) hθζ hk
  refine ⟨max x₁ ((2 : ℝ) ^ (1 / δ)), le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 hAYne
  obtain ⟨hxpos, h20, hNL, hθζL, hkL⟩ := hx₁ x (le_trans (le_max_left _ _) hx)
  obtain ⟨hF, hR, _hCo⟩ := hD
  obtain ⟨hM₁, _hM₂, _hX34, hX1, hMa, hb, hMc, hd⟩ := hR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at this; linarith
  have hL4 : (4 : ℝ) ≤ L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hx4 : (4 : ℝ) ≤ x := by
    have : Real.exp 2 ≤ x := by
      rw [← Real.exp_log hxpos]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  -- the marks
  obtain ⟨h40, h2k, _⟩ := KcThm26.BadB.Sh.family_large_s hF hB₀2 hθ₂h h20
  have hlam1 : L ≤ Real.exp (lam 1) := by
    have h1 : B0par δ C E ζ ζβ ι ϱ k * Real.log L ≤ lam 1 := hF.1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h2 : Real.log L ≤ lam 1 := by nlinarith
    calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.2 h2
  have hNm : ∀ i : Fin k, ∀ p ∈ markSet x N k lam i, ¬ p ∣ N.natAbs := by
    intro i p hp hdvd
    have hb' := (HA.mark_bounds hF hB0 hL1 hp).1
    have hle : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hdvd
    have hler : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hle
    linarith
  have hz : ∀ i : Fin k, ∀ p ∈ markSet x N k lam i, (p : ℝ) < Real.exp (Real.log x ^ ζ) := by
    intro i p hp
    have hb' := (HA.mark_bounds hF hB0 hL1 hp).2
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    exact lt_of_le_of_lt hb' (Real.exp_lt_exp.2 (by linarith))
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  have hlam : 0 < lam 1 := HA.lam_one_pos hF hB0 hL1
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.2 h2k
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hVj : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ) := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
    have hTk : T ≤ lam k := HA.lam_mono hF hB0 hL1 _ _ (by omega) (by omega) le_rfl
    have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
    refine le_trans (by norm_num) (le_trans hge
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp5 : (p : ℝ) ≤ 5 * x :=
      le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
    refine HA.mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
    have : p ≤ Nat.floor (5 * x) := Nat.le_floor hp5
    omega
  -- sizes
  have hJ : 1 ≤ Jpar x ι := by
    unfold Jpar
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hHb : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hHx : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hxδ : 2 ≤ x ^ δ := by
    have h2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) h2 hδ0.le
  have hd2 : d₂ ≤ Nat.floor x := by
    apply Nat.le_floor
    have hM1r : (2 : ℝ) ≤ (M₁ : ℝ) := hxδ.trans hM₁
    have hM2r : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg _
    have h1 : (d₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hd
    nlinarith
  have h4Y : 4 * Y ≤ Nat.floor x := by
    apply Nat.le_floor
    obtain ⟨a₀, ha₀⟩ := hAYne
    have hYa := (HA.AY_facts hF hB0 hL1 ha₀).1.1
    have hae := HA.AY_le_exp hF hB0 hL1 ha₀
    have hYr : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    have h4 : (4 : ℝ) ≤ Real.exp 2 := he2
    have h5 : 2 + 2 * (k : ℝ) * L ^ θ₂ ≤ L := by linarith
    push_cast
    calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul h4 (hYr.trans hae) (by positivity) (by positivity)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.2 h5
      _ = x := Real.exp_log hxpos
  -- the core
  have key := L93.lemma93_dyadic_sum_bound_s (x := x) (N := N) (k := k) (J := Jpar x ι)
    (M := M₁) (N₀ := M₂) (M₁ := a) (M₂ := b) (N₁ := c₂) (N₂ := d₂) (Y := Y) (ζ := ζ)
    (A₀ := A0par C E ζ ζβ ι ϱ k) (lam := lam) (Hb := Nat.floor x) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ hNm hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hz hVj h α β hAYne
  have hcop_rough : ∀ m : ℕ, m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ) →
      Nat.Coprime m N.natAbs := by
    intro m hm
    have hzN : (N.natAbs : ℝ) < Real.exp (Real.log x ^ ζ) := by
      have h2 : L ≤ (L ^ ζ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
          _ ≤ L ^ (ζ * ((2 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hL1.le (by push_cast; linarith)
      have h0 : 0 ≤ L ^ ζ := Real.rpow_nonneg hLpos.le ζ
      have h3 := Real.quadratic_le_exp_of_nonneg h0
      linarith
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
  dsimp only at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine congrArg norm (congrArg₂ (· - ·) ?_ ?_)
    · unfold SminPrim
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun r _ => ?_
      · ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough m h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      · ext r; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough r h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · refine Finset.sum_congr (by unfold DyadicR; ext r; simp only [Finset.mem_filter]) fun r _ =>
        congrArg _ ?_
      unfold pairTD kappaJ
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSet boxD inFiber isProdCard
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      · unfold stateSet boxD inFiber isProdCard
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg star ?_) ?_) ?_
      · unfold fD
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, hcop_rough _ h2⟩, h3⟩,
          fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      · unfold KT
        dsimp only
        refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
        unfold Hmin minorArcs
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
      · unfold fD
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, hcop_rough _ h2⟩, h3⟩,
          fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · refine congrArg _ ?_
    unfold SabsPrim
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun r _ => ?_
    · ext m; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough m h2⟩⟩
    · ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough r h2⟩⟩
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    refine ite_congr rfl (fun _ => congrArg norm (congrArg _ ?_)) (fun _ => rfl)
    unfold Hmin minorArcs
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/- Uniform threshold; the two actual roughness/coprimality gates are explicit. -/
open Classical in
theorem lem93ShiftAbs_uniform_geometric : (∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) < Real.exp (Real.log x ^ ζ) →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    (N.natAbs : ℝ) < Real.exp (lam 1) →
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β) := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ
  obtain ⟨hθ₂, hθ₂h, hθζ, hζ1, _hζh, hι, _hsum, _hϱ, hδ0, _hδ1, hC, hE, _hζβ, _hF0, hk,
    _hιk⟩ := hP
  have hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hA₀ : 0 ≤ A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar
    have h1 : 0 < Fpar C E ζ ζβ := _hF0
    have h2 : 0 < (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by nlinarith
    have h3 := lt_min one_pos h2
    linarith
  have hB₀2 : 2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
    have : (0 : ℝ) ≤ 2 * (k : ℝ) * ι := by positivity
    linarith
  have hB0 : 0 < B0par δ C E ζ ζβ ι ϱ k := by linarith
  obtain ⟨x₁, hx₁3, hx₁⟩ := HA.x_large (ζ := ζ) (k := k) (0 : ℤ) hθ₂ (by linarith) hθζ hk
  refine ⟨max x₁ ((2 : ℝ) ^ (1 / δ)), le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx N hN hNz lam M₁ M₂ a b c₂ d₂ α β hNlam hD h hh Y hY1 hAYne
  obtain ⟨hxpos, h20, hNL, hθζL, hkL⟩ := hx₁ x (le_trans (le_max_left _ _) hx)
  obtain ⟨hF, hR, _hCo⟩ := hD
  obtain ⟨hM₁, _hM₂, _hX34, hX1, hMa, hb, hMc, hd⟩ := hR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at this; linarith
  have hL4 : (4 : ℝ) ≤ L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hx4 : (4 : ℝ) ≤ x := by
    have : Real.exp 2 ≤ x := by
      rw [← Real.exp_log hxpos]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  -- the marks
  obtain ⟨h40, h2k, _⟩ := KcThm26.BadB.Sh.family_large_s hF hB₀2 hθ₂h h20
  have hlam1 : L ≤ Real.exp (lam 1) := by
    have h1 : B0par δ C E ζ ζβ ι ϱ k * Real.log L ≤ lam 1 := hF.1
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h2 : Real.log L ≤ lam 1 := by nlinarith
    calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
      _ ≤ Real.exp (lam 1) := Real.exp_le_exp.2 h2
  have hNm : ∀ i : Fin k, ∀ p ∈ markSet x N k lam i, ¬ p ∣ N.natAbs := by
    intro i p hp hdvd
    have hb' := (HA.mark_bounds hF hB0 hL1 hp).1
    have hle : p ≤ N.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hdvd
    have hler : (p : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hle
    linarith
  have hz : ∀ i : Fin k, ∀ p ∈ markSet x N k lam i, (p : ℝ) < Real.exp (Real.log x ^ ζ) := by
    intro i p hp
    have hb' := (HA.mark_bounds hF hB0 hL1 hp).2
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    exact lt_of_le_of_lt hb' (Real.exp_lt_exp.2 (by linarith))
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet x N k lam i) (markSet x N k lam j) :=
    fun i j hij => HA.markSet_disjoint hF hB0 hL1 hij
  have hlam : 0 < lam 1 := HA.lam_one_pos hF hB0 hL1
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.2 h2k
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hVj : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ) := by
    intro i
    set T : ℝ := lam ((i : ℕ) + 1) with hTdef
    have hT1 : lam 1 ≤ T := HA.lam_one_le hF hB0 hL1 _ (by omega) (by omega)
    have hTk : T ≤ lam k := HA.lam_mono hF hB0 hL1 _ _ (by omega) (by omega) le_rfl
    have hge := KcThm26.MinRed.sum_inv_primes_exp_interval_ge (le_trans h40 hT1)
    refine le_trans (by norm_num) (le_trans hge
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)))
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt⟩
    have hp_le_exp : (p : ℝ) ≤ Real.exp (2 * T) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp hI).2) (Nat.floor_le (by positivity))
    have hp5 : (p : ℝ) ≤ 5 * x :=
      le_trans hp_le_exp (le_trans (Real.exp_le_exp.mpr (by linarith)) hk5)
    refine HA.mem_markSet.mpr ⟨⟨(Finset.mem_Icc.mp hI).1, ?_⟩, hpr, hgt, hp_le_exp⟩
    have : p ≤ Nat.floor (5 * x) := Nat.le_floor hp5
    omega
  -- sizes
  have hJ : 1 ≤ Jpar x ι := by
    unfold Jpar
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hHb : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hHx : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hxδ : 2 ≤ x ^ δ := by
    have h2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) h2 hδ0.le
  have hd2 : d₂ ≤ Nat.floor x := by
    apply Nat.le_floor
    have hM1r : (2 : ℝ) ≤ (M₁ : ℝ) := hxδ.trans hM₁
    have hM2r : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg _
    have h1 : (d₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hd
    nlinarith
  have h4Y : 4 * Y ≤ Nat.floor x := by
    apply Nat.le_floor
    obtain ⟨a₀, ha₀⟩ := hAYne
    have hYa := (HA.AY_facts hF hB0 hL1 ha₀).1.1
    have hae := HA.AY_le_exp hF hB0 hL1 ha₀
    have hYr : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    have h4 : (4 : ℝ) ≤ Real.exp 2 := he2
    have h5 : 2 + 2 * (k : ℝ) * L ^ θ₂ ≤ L := by linarith
    push_cast
    calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul h4 (hYr.trans hae) (by positivity) (by positivity)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.2 h5
      _ = x := Real.exp_log hxpos
  -- the core
  have key := L93.lemma93_dyadic_sum_bound_s (x := x) (N := N) (k := k) (J := Jpar x ι)
    (M := M₁) (N₀ := M₂) (M₁ := a) (M₂ := b) (N₁ := c₂) (N₂ := d₂) (Y := Y) (ζ := ζ)
    (A₀ := A0par C E ζ ζβ ι ϱ k) (lam := lam) (Hb := Nat.floor x) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ hNm hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hz hVj h α β hAYne
  have hcop_rough : ∀ m : ℕ, m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ) →
      Nat.Coprime m N.natAbs := by
    intro m hm
    have hzN : (N.natAbs : ℝ) < Real.exp (Real.log x ^ ζ) := hNz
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
  dsimp only at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine congrArg norm (congrArg₂ (· - ·) ?_ ?_)
    · unfold SminPrim
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun r _ => ?_
      · ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough m h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      · ext r; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough r h2⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · refine Finset.sum_congr (by unfold DyadicR; ext r; simp only [Finset.mem_filter]) fun r _ =>
        congrArg _ ?_
      unfold pairTD kappaJ
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSet boxD inFiber isProdCard
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      · unfold stateSet boxD inFiber isProdCard
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg star ?_) ?_) ?_
      · unfold fD
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, hcop_rough _ h2⟩, h3⟩,
          fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      · unfold KT
        dsimp only
        refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
        unfold Hmin minorArcs
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
      · unfold fD
        refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2, hcop_rough _ h2⟩, h3⟩,
          fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  · refine congrArg _ ?_
    unfold SabsPrim
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    refine Finset.sum_congr ?_ fun m _ => Finset.sum_congr ?_ fun r _ => ?_
    · ext m; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough m h2⟩⟩
    · ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcop_rough r h2⟩⟩
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
    refine ite_congr rfl (fun _ => congrArg norm (congrArg _ ?_)) (fun _ => rfl)
    unfold Hmin minorArcs
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end KcShiftTII.C2Red

end SourcePart001

