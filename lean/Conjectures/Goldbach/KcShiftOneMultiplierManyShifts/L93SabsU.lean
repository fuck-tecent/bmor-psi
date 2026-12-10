import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.L93
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.SabsPrim
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Assemble
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.SharpDefs
import Conjectures.Goldbach.KcShiftOneMultiplierManyShifts.UnifDefs

/-!
# Uniform-in-shift Block 2 (`Lem93ShiftUStmt`): Lemma 9.3 dyadic decomposition and `SabsPrim` bound

Proves `Lem93ShiftUStmt` from `UnifDefs.lean` uniformly for `0 < |N| ≤ (log x)^β`.
-/

noncomputable section

namespace KcShiftUnif

open Finset Complex KcShiftTII KcShiftTII.C2Red KcShiftTII.C2Red.SabsP KcShiftSharp

def Lem93ShiftAbsUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖SminPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc -
        ∑ r ∈ DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc

def SabsPrimUStmt : Prop :=
  ∀ (β θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypU β θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ β →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α βc : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α βc →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    SabsPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 9)

set_option maxHeartbeats 800000 in
open Classical in
theorem lem93ShiftAbsU : Lem93ShiftAbsUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ _hη _hψ
  obtain ⟨hP, hβ0, hβ1, _hβζ, _hF32⟩ := hPU
  have hP' := hP
  obtain ⟨hθ₂, hθ₂h, hθζ, _hζ1, hζh, hι, _hsum, _hϱ, hδ0, _hδ1, _hC, _hE, _hζβ, _hF0, hk,
    _h2F, _hFϱ⟩ := hP'
  obtain ⟨_, _, _, _, _hA₀pos, _, _, _hB50, _, _, hB₀2⟩ := paramHypS_facts hP
  have hB0 : 0 < B0parS δ C E ζ ζβ ι ϱ k := by linarith
  obtain ⟨x₁, hx₁3, hx₁⟩ := x_large_unif (k := k) hβ0 hβ1 hθ₂ (by linarith) hθζ hk
  refine ⟨max x₁ ((2 : ℝ) ^ (1 / δ)), le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD h _hh Y hY1 hAYne
  obtain ⟨hxpos, h20, _h2b, hθζL, hkL, hNL_all⟩ := hx₁ x (le_trans (le_max_left _ _) hx)
  have hNL : 2 * ((N.natAbs : ℝ) + 1) ≤ Real.log x := hNL_all N hNβ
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
    have h1 : B0parS δ C E ζ ζβ ι ϱ k * Real.log L ≤ lam 1 := hF.1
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
    nlinarith only [hM1r, hM2r, h1, hX1]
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
    (A₀ := A0parS C E ζ ζβ ι ϱ k) (lam := lam) (Hb := Nat.floor x) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ hNm hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hz hVj h α βc hAYne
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


set_option maxHeartbeats 4000000 in
/-- Uniform-in-`N` Block 2b of the minor-arc reduction: the absolute primitive sum bound. -/
theorem sabsPrimU : SabsPrimUStmt := by
  classical
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  obtain ⟨hP, hβ0, hβ1, _hβζ, _hF32⟩ := hPU
  have hP' := hP
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζh, _hι, _hsum, _hϱ, hδ0, hδ1, hC, _hE, _hζβ, _hF0, hk,
    _h2F, _hFϱ⟩ := hP'
  obtain ⟨_, _, _, _, hA₀_pos, _, _, _, _, _, hB₀_ge2⟩ := paramHypS_facts hP
  set A₀ := A0parS C E ζ ζβ ι ϱ k with hA₀def
  set B₀ := B0parS δ C E ζ ζβ ι ϱ k with hB₀def
  set C' : ℝ := 1024 + 16384 * 11 with hC'def
  have hC'pos : 0 < C' := by positivity
  obtain ⟨L_β, hL_β⟩ := Filter.eventually_atTop.mp
    (ev_mul_rpow_beta_add_one_le (α := 1) (c := 1) hβ0 hβ1 one_pos)
  set L₁ : ℝ := max (max 21 L_β) ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) with hL₁def
  set x₀ : ℝ := max 14 (Real.exp L₁) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := by
    have h1 : (14 : ℝ) ≤ x₀ := le_max_left _ _
    linarith
  refine ⟨C', hC'pos, x₀, hx₀3, ?_⟩
  intro x hx N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY1 _hAYne
  obtain ⟨hFam, hRng, hCoe⟩ := hD
  obtain ⟨hM₁_x, hM₂_x, hX34, hX1, hMa, hb, hMc, hd⟩ := hRng
  obtain ⟨hαb, hβb, _, _⟩ := hCoe
  set L := Real.log x with hLdef
  have hx14 : (14 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := by linarith
  have hxexpL1 : Real.exp L₁ ≤ x := le_trans (le_max_right _ _) hx
  have hL_ge_L1 : L₁ ≤ L := by
    rw [← Real.log_exp L₁]
    exact Real.log_le_log (Real.exp_pos L₁) hxexpL1
  have hL21 : (21 : ℝ) ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_L1)
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hL_ge_Lβ : L_β ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_L1)
  have hL_kδ : (4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂)) ≤ L :=
    le_trans (le_max_right _ _) hL_ge_L1
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hLβ1 : L ^ β + 1 ≤ L := by
    simpa [Real.rpow_one] using hL_β L hL_ge_Lβ
  have hLN : (N.natAbs : ℝ) + 1 ≤ L := by linarith [hNβ, hLβ1]
  have hxN10 : (N.natAbs : ℝ) + 10 ≤ x := by
    have hq := Real.quadratic_le_exp_of_nonneg hLpos.le
    rw [Real.exp_log hxpos] at hq
    nlinarith
  have hxN34 : ((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3) ≤ x := by
    have hL_sq : L ^ 2 ≤ x := by
      have hq := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ L / 2 by linarith)
      have h1 : L ≤ Real.exp (L / 2) := by nlinarith
      calc L ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ hLpos.le h1 2
        _ = Real.exp (L / 2) * Real.exp (L / 2) := sq _
        _ = Real.exp (L / 2 + L / 2) := (Real.exp_add _ _).symm
        _ = Real.exp L := by congr 1; ring
        _ = x := Real.exp_log hxpos
    calc ((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3)
        ≤ L ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hLN (by norm_num)
      _ ≤ L ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L ^ 2 := Real.rpow_two L
      _ ≤ x := hL_sq
  have hV0 : 0 ≤ Vmass x N k lam := by
    unfold Vmass
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hrhs_nn : 0 ≤ C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
      L ^ (4 * C + 3 * A₀ + 9) := by positivity
  by_cases hab : a ≤ b
  swap
  · have hemp : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc = 0 := by
      simp [SabsPrim, hemp]
    rw [hzero]; exact hrhs_nn
  by_cases hcd : c₂ ≤ d₂
  swap
  · have hemp : Finset.Ioc c₂ d₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    have hzero : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc = 0 := by
      simp [SabsPrim, hemp]
    rw [hzero]; exact hrhs_nn
  -- Basic inequalities for M₁, M₂, Adm, AY
  have hxδ1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hM₁_pos : 1 ≤ M₁ := by
    have : (1 : ℝ) ≤ (M₁ : ℝ) := hxδ1.trans hM₁_x
    exact_mod_cast this
  have hM₂_pos : 1 ≤ M₂ := by
    have : (1 : ℝ) ≤ (M₂ : ℝ) := hxδ1.trans hM₂_x
    exact_mod_cast this
  have hMN_gt : (N.natAbs : ℤ) < (M₁ : ℤ) * (M₂ : ℤ) := by
    have h1 : (N.natAbs : ℝ) + 1 ≤ x ^ (3 / 4 : ℝ) := by
      calc (N.natAbs : ℝ) + 1
          = (((N.natAbs : ℝ) + 1) ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ x ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hxN34 (by norm_num)
    have h2 : (N.natAbs : ℝ) < (M₁ : ℝ) * (M₂ : ℝ) := by linarith
    exact_mod_cast h2
  have hAdm : KcShiftTII.F.Adm k lam := by
    refine ⟨?_, hFam.2.2⟩
    have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
    have : B₀ * Real.log L ≤ lam 1 := hFam.1
    nlinarith
  have h4k_le : 4 * (k : ℝ) * L ^ θ₂ ≤ δ * L := by
    have h1θ : 0 < 1 - θ₂ := by linarith
    have hpow : 4 * (k : ℝ) / δ ≤ L ^ (1 - θ₂) := by
      calc 4 * (k : ℝ) / δ
          = ((4 * (k : ℝ) / δ) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_kδ h1θ.le
    have hLθ_pos : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos θ₂
    have h1 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) ≤ L ^ (1 - θ₂) * (δ * L ^ θ₂) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    have h2 : (4 * (k : ℝ) / δ) * (δ * L ^ θ₂) = 4 * (k : ℝ) * L ^ θ₂ := by
      field_simp [hδ0.ne']
    have h3 : L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * L := by
      rw [show L ^ (1 - θ₂) * (δ * L ^ θ₂) = δ * (L ^ (1 - θ₂) * L ^ θ₂) by ring,
        ← Real.rpow_add hLpos, show (1 - θ₂) + θ₂ = 1 by ring, Real.rpow_one]
    linarith
  have hAY_sq : ∀ d ∈ AY x N k lam Y, d * d ≤ M₁ ∧ (d : ℝ) ≤ x := by
    intro d hd_mem
    have hInA := (Finset.mem_filter.mp hd_mem).2
    have hd_exp : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := KcShiftTII.F.le_exp_top hAdm hInA
    have hlamk : lam k ≤ L ^ θ₂ := hFam.2.1
    have hd_exp2 : (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      hd_exp.trans (Real.exp_le_exp.mpr (by
        have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hlamk hk0))
    have hsq : ((d * d : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      push_cast
      calc (d : ℝ) * (d : ℝ)
          ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
            mul_le_mul hd_exp2 hd_exp2 (Nat.cast_nonneg _) (by positivity)
        _ = Real.exp (4 * (k : ℝ) * L ^ θ₂) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr h4k_le
        _ = x ^ δ := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
        _ ≤ (M₁ : ℝ) := hM₁_x
    have hdx : (d : ℝ) ≤ x := by
      calc (d : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) := hd_exp2
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by
            have hLθ0 : 0 ≤ L ^ θ₂ := Real.rpow_nonneg hLpos.le θ₂
            nlinarith)
        _ = x := Real.exp_log hxpos
    exact ⟨by exact_mod_cast hsq, hdx⟩
  have hAY_copN : ∀ d ∈ AY x N k lam Y, Nat.Coprime d N.natAbs := by
    intro d hd_mem
    have hInA := (Finset.mem_filter.mp hd_mem).2
    apply Nat.coprime_of_dvd
    intro p hp hpd hpN
    have hpf : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hInA.1.ne_zero⟩
    rw [KcShiftTII.F.primeFactors_eq_image hAdm hInA] at hpf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpf
    have hm := KcShiftTII.F.pr_mem_markSet hInA i
    have hgt : Real.exp (lam ((i : ℕ) + 1)) < (KcShiftTII.F.pr x N k lam d i : ℝ) :=
      (Finset.mem_filter.mp hm).2.2.1
    have hlam_ge : lam 1 ≤ lam ((i : ℕ) + 1) := by
      rcases eq_or_lt_of_le (show 1 ≤ (i : ℕ) + 1 by omega) with h1 | h1
      · rw [← h1]
      · have := KcShiftTII.F.lam_mono hAdm 1 ((i : ℕ) + 1) le_rfl h1 (by omega)
        have := hAdm.1
        linarith
    have hexp_ge : L ≤ Real.exp (lam 1) := by
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    have hple : (KcShiftTII.F.pr x N k lam d i : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)) hpN
    have hexp_mono : Real.exp (lam 1) ≤ Real.exp (lam ((i : ℕ) + 1)) :=
      Real.exp_le_exp.mpr hlam_ge
    linarith
  -- Step 1: Split SabsPrim into diagonal + window using coefficient bounds and hmin_norm_le
  set I₁' := Finset.Ioc a b with hI₁'def
  set I₁ := I₁'.filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) with hI₁def
  set I₂ := Finset.Ioc c₂ d₂ with hI₂def
  set DiagSum : ℝ :=
    ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
      if Nat.Coprime a' b' then
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
      else 0 with hDdef
  set WinSum : ℝ :=
    ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
      ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
            5 * (N.natAbs : ℝ) * (Y : ℝ)
        then (1 : ℝ) else 0 with hWdef
  have hL4C : L ^ (4 * C) = L ^ C * L ^ C * L ^ C * L ^ C := by
    rw [show 4 * C = C + C + C + C by ring, Real.rpow_add hLpos, Real.rpow_add hLpos,
      Real.rpow_add hLpos]
  have hsplit : SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc ≤
      L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := by
    have hRHS : L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) =
        ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y, L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
          (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
              (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                  5 * (N.natAbs : ℝ) * (Y : ℝ) then (1 : ℝ) else 0)) := by
      rw [hDdef, hWdef]
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [hRHS]
    unfold SabsPrim
    refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
    have hterm_le : ∀ m r n s : ℕ,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * βc n * star (βc s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := by
      intro m r n s
      have hW0 : 0 ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
          (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
              5 * (N.natAbs : ℝ) * (Y : ℝ)
           then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      have hD0 : 0 ≤ (if Nat.Coprime a' b' then
          (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
        else 0) := by
        split_ifs <;> norm_num
      by_cases hcond : Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n
      · rw [if_pos hcond]
        have hcop_ab : Nat.Coprime a' b' := hcond.1
        rw [if_pos hcop_ab]
        have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
        have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
        have hcoeff : ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
            h a' * star (h b') * α m * star (α r) * βc n * star (βc s)‖ ≤ L ^ (4 * C) := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          rw [abs_of_nonneg hηa.1, abs_of_nonneg hηb.1, hL4C]
          have h1 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 := by
            nlinarith only [hηa.1, hηa.2, hηb.1, hηb.2]
          have h2 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ ≤ 1 := by
            have hha := hh a'
            have hha0 := norm_nonneg (h a')
            nlinarith only [h1, hηa.1, hηb.1, hha, hha0]
          have h3 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ ≤ 1 := by
            have hhb := hh b'
            have hhb0 := norm_nonneg (h b')
            have hha0 := norm_nonneg (h a')
            nlinarith only [h2, hηa.1, hηb.1, hha0, hhb, hhb0]
          have h4 : ‖α m‖ * ‖α r‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hαb m) (hαb r) (norm_nonneg _) (by positivity)
          have h5 : ‖βc n‖ * ‖βc s‖ ≤ L ^ C * L ^ C :=
            mul_le_mul (hβb n) (hβb s) (norm_nonneg _) (by positivity)
          have h6 : (‖α m‖ * ‖α r‖) * (‖βc n‖ * ‖βc s‖) ≤ (L ^ C * L ^ C) * (L ^ C * L ^ C) :=
            mul_le_mul h4 h5 (by positivity) (by positivity)
          have h7 : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
              ‖α m‖ * ‖α r‖ * ‖βc n‖ * ‖βc s‖ =
              (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖) *
              ((‖α m‖ * ‖α r‖) * (‖βc n‖ * ‖βc s‖)) := by ring
          rw [h7]
          have h8 : 0 ≤ (‖α m‖ * ‖α r‖) * (‖βc n‖ * ‖βc s‖) := by positivity
          calc _ ≤ 1 * ((L ^ C * L ^ C) * (L ^ C * L ^ C)) :=
                mul_le_mul h3 h6 h8 zero_le_one
            _ = L ^ C * L ^ C * L ^ C * L ^ C := by ring
        have hker := SabsP.hmin_norm_le x N hN ψ hψ A₀ hA₀_pos hL1 Y hY1
          ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        have hker_eq : (if |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
            then 16 * L ^ (3 * A₀) / (Y : ℝ) else 0) =
            (16 * L ^ (3 * A₀) / (Y : ℝ)) *
              (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                  5 * (N.natAbs : ℝ) * (Y : ℝ)
               then (1 : ℝ) else 0) := by
          have hiff : |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ) ↔
              |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                5 * (N.natAbs : ℝ) * (Y : ℝ) := by
            have h1 : ((|(b' : ℤ) * m * n - (a' : ℤ) * r * s| : ℤ) : ℝ) =
                |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| := by
              rw [Int.cast_abs]; push_cast; ring_nf
            have h2 : ((5 * |N| * (Y : ℤ) : ℤ) : ℝ) = 5 * (N.natAbs : ℝ) * (Y : ℝ) := by
              rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring
            rw [← h1, ← h2]
            exact Int.cast_le.symm
          by_cases hcond' : |(b' : ℤ) * m * n - (a' : ℤ) * r * s| ≤ 5 * |N| * (Y : ℤ)
          · have hcond'' := hiff.mp hcond'
            simp only [hcond', hcond'', ↓reduceIte, mul_one]
          · have hcond'' : ¬ |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                5 * (N.natAbs : ℝ) * (Y : ℝ) := fun h => hcond' (hiff.mpr h)
            simp only [hcond', hcond'', ↓reduceIte, mul_zero]
        rw [hker_eq] at hker
        rw [norm_mul]
        exact mul_le_mul hcoeff hker (norm_nonneg _) (by positivity)
      · rw [if_neg hcond]
        exact mul_nonneg (Real.rpow_nonneg hLpos.le _) (add_nonneg hD0 hW0)
    have hsub1 : I₁ ⊆ I₁' := Finset.filter_subset _ _
    have hinner : ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        (if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
            Nat.Coprime r n then
          ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
            α m * star (α r) * βc n * star (βc s) *
            Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
        else 0) ≤
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
        L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := by
      have hnn : ∀ m r n s : ℕ, 0 ≤ L ^ (4 * C) *
          ((if Nat.Coprime a' b' then
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
            else 0) +
           (16 * L ^ (3 * A₀) / (Y : ℝ)) *
             (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                 5 * (N.natAbs : ℝ) * (Y : ℝ)
              then (1 : ℝ) else 0)) := fun _ _ _ _ => by
        refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
      calc _ ≤ ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            L ^ (4 * C) *
              ((if Nat.Coprime a' b' then
                  (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0)
                else 0) +
               (16 * L ^ (3 * A₀) / (Y : ℝ)) *
                 (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
                     5 * (N.natAbs : ℝ) * (Y : ℝ)
                  then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ =>
              Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun s _ => hterm_le m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun m _ _ =>
              Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun n _ =>
                Finset.sum_nonneg fun s _ => hnn m r n s
        _ ≤ ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂, _ :=
            Finset.sum_le_sum fun m _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun r _ _ =>
                Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun s _ => hnn m r n s
    refine hinner.trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    by_cases hcop : Nat.Coprime a' b'
    · simp [hcop]
    · simp [hcop]
  -- Step 2: Bound WinSum
  have hcardAY : ((AY x N k lam Y).card : ℝ) ≤ 4 * (Y : ℝ) * Vmass x N k lam :=
    SabsP.card_AY_le hAdm hY1
  have hWinSum : WinSum ≤
      1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) ^ 2 * L ^ 4 := by
    set X := 4 * M₁ * M₂ with hXdef
    have hI : ∀ m ∈ I₁', ∀ n ∈ I₂, 1 ≤ m * n ∧ m * n ≤ X := by
      intro m hm n hn
      have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hb
      have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hd
      refine ⟨Nat.mul_pos hm1 hn1, ?_⟩
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
        _ = X := by ring
    have htau : ∑ v ∈ Finset.Ioc 0 X, (v.divisors.card : ℝ) ^ 2 ≤
        64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by
      have hIeq : Finset.Ioc 0 X = Finset.Icc 1 X := by
        ext v; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
      rw [hIeq]
      have h1 := KcThm26.MinRed.sum_tau_sq_le X
      have hXle4x : (X : ℝ) ≤ 4 * x := by
        simp only [X]; push_cast; linarith
      have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by
        have : 1 ≤ X := by nlinarith
        exact_mod_cast this
      have hlog4x : Real.log (max (X : ℝ) 1) + 1 ≤ 2 * L := by
        rw [max_eq_left hXge1]
        have hlog4 : Real.log 4 ≤ 2 := by
          have h2 : Real.log 2 < 1 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
        calc Real.log (X : ℝ) + 1 ≤ Real.log (4 * x) + 1 := by
              linarith [Real.log_le_log (by linarith) hXle4x]
          _ = Real.log 4 + L + 1 := by rw [Real.log_mul (by norm_num) hxpos.ne']
          _ ≤ 2 * L := by linarith
      have hpow : (Real.log (max (X : ℝ) 1) + 1) ^ 4 ≤ (2 * L) ^ 4 :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right (X : ℝ) 1); linarith) hlog4x 4
      calc ∑ v ∈ Finset.Icc 1 X, (v.divisors.card : ℝ) ^ 2
          ≤ (X : ℝ) * (Real.log (max (X : ℝ) 1) + 1) ^ 4 := h1
        _ ≤ (X : ℝ) * (2 * L) ^ 4 := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
        _ = 64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4 := by simp only [X]; push_cast; ring
    have hpair_win : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
          (if |(b' : ℝ) * ((m * n : ℕ) : ℝ) - (a' : ℝ) * ((r * s : ℕ) : ℝ)| ≤
              5 * (N.natAbs : ℝ) * (Y : ℝ)
           then (1 : ℝ) else 0) ≤
        (10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) := by
      intro a' ha' b' hb'
      have haY : Y ≤ a' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
      have hbY : Y ≤ b' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
      have ha1 : 1 ≤ a' := le_trans hY1 haY
      have hb1 : 1 ≤ b' := le_trans hY1 hbY
      have hw := SabsP.window_le I₁' I₂ X hI a' b' ha1 hb1 (5 * (N.natAbs : ℝ) * (Y : ℝ))
        (by positivity)
      have hfa : 5 * (N.natAbs : ℝ) * (Y : ℝ) / (a' : ℝ) ≤ 5 * (N.natAbs : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < a')]
        have : (Y : ℝ) ≤ (a' : ℝ) := by exact_mod_cast haY
        nlinarith
      have hfb : 5 * (N.natAbs : ℝ) * (Y : ℝ) / (b' : ℝ) ≤ 5 * (N.natAbs : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hb1 : (0 : ℝ) < b')]
        have : (Y : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hbY
        nlinarith
      refine hw.trans ?_
      exact mul_le_mul (by linarith) htau (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    calc WinSum
        ≤ ∑ _a' ∈ AY x N k lam Y, ∑ _b' ∈ AY x N k lam Y,
            (10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_win a' ha' b' hb'
      _ = ((AY x N k lam Y).card : ℝ) ^ 2 *
            ((10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) := by
          simp [sq, mul_assoc]
      _ ≤ (4 * (Y : ℝ) * Vmass x N k lam) ^ 2 *
            ((10 * (N.natAbs : ℝ) + 1) * (64 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 4)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcardAY 2)
            (by positivity)
      _ = 1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) ^ 2 * L ^ 4 := by ring
  -- Step 3: Bound DiagSum
  have hDiagSum : DiagSum ≤
      1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by
    have hcof : ∀ d ∈ AY x N k lam Y,
        ∑ q ∈ Finset.Icc 1 (4 * M₁ * M₂ + N.natAbs),
          (((I₁' ×ˢ I₂).filter (fun p => ((p.1 * p.2 : ℕ) : ℤ) - N = (d : ℤ) * (q : ℤ))).card : ℝ) ^ 2 ≤
        256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) := by
      intro d hd_mem
      have hdY : Y ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
      have hd1 : 1 ≤ d := le_trans hY1 hdY
      have hdsq := (hAY_sq d hd_mem).1
      have hdx := (hAY_sq d hd_mem).2
      have hcopN := hAY_copN d hd_mem
      have h1 := SabsP.cofactor_sq_sum_shift_le (N := N) hM₁_pos hM₂_pos hMa hab hb hMc hcd hd
        hd1 hcopN hdsq
      set K := 4 * M₁ * M₂ + N.natAbs + 10
      set H := ((K : ℤ) * (d : ℤ) + N).toNat
      have hH_le : 2 * (H : ℝ) ≤ x ^ 3 := by
        have hNle : N ≤ (N.natAbs : ℤ) := le_trans (le_abs_self N) (by rw [Int.abs_eq_natAbs])
        have hHz : (H : ℤ) ≤ (K : ℤ) * (d : ℤ) + (N.natAbs : ℤ) := by
          have h0 : (0 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
            have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
            have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
              have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
            have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
              simp only [K]; push_cast; ring
            linarith
          rw [Int.toNat_of_nonneg h0]; linarith
        have hHr : (H : ℝ) ≤ (K : ℝ) * (d : ℝ) + (N.natAbs : ℝ) := by exact_mod_cast hHz
        have hKr : (K : ℝ) ≤ 5 * x := by
          simp only [K]; push_cast; linarith only [hX1, hxN10]
        have hH6 : (H : ℝ) ≤ 5 * x * x + x := by
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
          nlinarith only [hHr, hKr, hdx, hd0, hxN10, hx14]
        have h2H : 2 * (H : ℝ) ≤ 14 * x ^ 2 := by nlinarith only [hH6, hx14]
        nlinarith only [h2H, hx14, sq_nonneg x]
      have hHpos : (0 : ℝ) < 2 * (H : ℝ) := by
        have h0 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
          have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
          have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
            have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
            nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
          have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
            simp only [K]; push_cast; ring
          linarith
        have : 1 ≤ H := by omega
        exact_mod_cast (show 0 < 2 * H by omega)
      have hlogH : Real.log (2 * (H : ℝ)) + 1 ≤ 4 * L := by
        have hlog1 : Real.log (2 * (H : ℝ)) ≤ Real.log (x ^ 3) := Real.log_le_log hHpos hH_le
        rw [Real.log_pow] at hlog1; push_cast at hlog1; linarith
      have hlogH_nn : 0 ≤ Real.log (2 * (H : ℝ)) + 1 := by
        have h1 : (1 : ℝ) ≤ 2 * (H : ℝ) := by
          have h0 : (1 : ℤ) ≤ (K : ℤ) * (d : ℤ) + N := by
            have hN_ge : -(N.natAbs : ℤ) ≤ N := neg_le_of_abs_le (by rw [Int.abs_eq_natAbs])
            have hKd : (K : ℤ) ≤ (K : ℤ) * (d : ℤ) := by
              have : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd1
              nlinarith [show (0 : ℤ) ≤ (K : ℤ) by positivity]
            have hKeq : (K : ℤ) = 4 * (M₁ : ℤ) * (M₂ : ℤ) + (N.natAbs : ℤ) + 10 := by
              simp only [K]; push_cast; ring
            linarith
          exact_mod_cast (show 1 ≤ 2 * H by omega)
        linarith [Real.log_nonneg h1]
      have hsq : (Real.log (2 * (H : ℝ)) + 1) ^ 2 ≤ (4 * L) ^ 2 :=
        pow_le_pow_left₀ hlogH_nn hlogH 2
      refine h1.trans ?_
      rw [show 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (d : ℝ) =
          16 * (M₁ : ℝ) * (M₂ : ℝ) * (4 * L) ^ 2 / (d : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by positivity)) (Nat.cast_nonneg _)
    have hpair_diag : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
        (if Nat.Coprime a' b' then
          ∑ m ∈ I₁', ∑ r ∈ I₁', ∑ n ∈ I₂, ∑ s ∈ I₂,
            if (b' : ℤ) * m * n - (a' : ℤ) * r * s = N * ((b' : ℤ) - (a' : ℤ)) then (1 : ℝ) else 0
        else 0) ≤
        128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
      intro a' ha' b' hb'
      split_ifs with hcop
      · have ha1 : 1 ≤ a' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1).1
        have hb1 : 1 ≤ b' := le_trans hY1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hb').1).1
        have h1 := SabsP.diag_pair_le hMa hb hMc hd hMN_gt ha1 hb1 hcop
        have h2 := hcof a' ha'
        have h3 := hcof b' hb'
        have e1 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (a' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ))) := by ring
        have e2 : 256 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 / (b' : ℝ) =
            2 * (128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (b' : ℝ))) := by ring
        rw [e1] at h2
        rw [e2] at h3
        nlinarith
      · positivity
    have hsum_inv : ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤ Vmass x N k lam :=
      KcShiftTII.F.sum_inv_le_V hAdm (AY x N k lam Y) (fun a' ha' => (Finset.mem_filter.mp ha').2)
    have hsum_pair : ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
        ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) ≤ 8 * (Y : ℝ) * Vmass x N k lam ^ 2 := by
      have heq : ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
          ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) =
          2 * ((AY x N k lam Y).card : ℝ) * ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [heq]
      have h1 : ((AY x N k lam Y).card : ℝ) * ∑ a' ∈ AY x N k lam Y, (1 : ℝ) / (a' : ℝ) ≤
          (4 * (Y : ℝ) * Vmass x N k lam) * Vmass x N k lam :=
        mul_le_mul hcardAY hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      linarith
    calc DiagSum
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
            128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) :=
          Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => hpair_diag a' ha' b' hb'
      _ = 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 *
            ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
              ((1 : ℝ) / (a' : ℝ) + (1 : ℝ) / (b' : ℝ)) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 128 * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ 2 * (8 * (Y : ℝ) * Vmass x N k lam ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = 1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 := by ring
  -- Step 4: Combine diagonal and window bounds (absorbing 10|N|+1 ≤ 11 L)
  have h10N : 10 * (N.natAbs : ℝ) + 1 ≤ 11 * L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hWinTerm : (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum ≤
      (16384 * 11) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
        (Y : ℝ) * (L ^ (3 * A₀) * L ^ 5) := by
    calc (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum
        ≤ (16 * L ^ (3 * A₀) / (Y : ℝ)) *
            (1024 * (10 * (N.natAbs : ℝ) + 1) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hWinSum (by positivity)
      _ = (10 * (N.natAbs : ℝ) + 1) *
            (16384 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4)) := by field_simp [hYpos.ne']; ring
      _ ≤ (11 * L) *
            (16384 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
              (Y : ℝ) * (L ^ (3 * A₀) * L ^ 4)) :=
          mul_le_mul_of_nonneg_right h10N (by positivity)
      _ = (16384 * 11) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 5) := by ring
  have hL2_le : L ^ (4 * C) * L ^ 2 ≤ L ^ (4 * C + 3 * A₀ + 9) := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  have hL5_le : L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 5) ≤ L ^ (4 * C + 3 * A₀ + 9) := by
    rw [← Real.rpow_natCast L 5, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  calc SabsPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α βc
      ≤ L ^ (4 * C) * (DiagSum + (16 * L ^ (3 * A₀) / (Y : ℝ)) * WinSum) := hsplit
    _ ≤ L ^ (4 * C) * (1024 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ 2 +
          (16384 * 11) * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) *
            (Y : ℝ) * (L ^ (3 * A₀) * L ^ 5)) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiagSum hWinTerm) (by positivity)
    _ = 1024 * (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) * (L ^ (4 * C) * L ^ 2) +
          (16384 * 11) *
            (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            (L ^ (4 * C) * (L ^ (3 * A₀) * L ^ 5)) := by ring
    _ ≤ 1024 * (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 9) +
          (16384 * 11) *
            (Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ)) *
            L ^ (4 * C + 3 * A₀ + 9) :=
        (add_le_add
          (mul_le_mul_of_nonneg_left hL2_le (by positivity))
          (mul_le_mul_of_nonneg_left hL5_le (by positivity)))
    _ = C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (4 * C + 3 * A₀ + 9) := by simp only [hC'def]; ring


theorem lem93ShiftU_of_abs (h93 : Lem93ShiftAbsUStmt) (hsabs : SabsPrimUStmt) :
    Lem93ShiftUStmt := by
  intro β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  have hP := hPU.1
  have hP' := hP
  obtain ⟨hθ0, _hθ2, _hθζ, _hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, _, hk, _, _⟩ := hP'
  obtain ⟨_, _, _, _, hA0, _, _, hB50, _, _, _⟩ := paramHypS_facts hP
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 3) ≤
      B0parS δ C E ζ ζβ ι ϱ k := by
    have : 0 ≤ 2 * (k : ℝ) * ι := by positivity
    linarith [hB50]
  obtain ⟨x₁, hx₁3, h93_app⟩ := h93 β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  obtain ⟨Cs, hCs, x₂, hx₂3, hsabs_app⟩ := hsabs β θ₂ ζ ι ϱ δ C E ζβ k hPU η ψ hη hψ
  refine ⟨450 * (k : ℝ) * Cs, by positivity, max x₁ x₂, le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY hAY
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁3 hx1
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have h1 := h93_app x hx1 N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY hAY
  have h2 := hsabs_app x hx2 N hN hNβ lam M₁ M₂ a b c₂ d₂ α βc hD h hh Y hY hAY
  set J := Jpar x ι with hJdef
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hι1 : ι < 1 := by linarith
  have hJpoly : (J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6) ≤ 15 * L ^ (ι + 1) := by
    have hJ2 : (J : ℝ) ^ 2 ≤ L ^ (ι + 1) := by
      calc (J : ℝ) ^ 2 ≤ (L ^ ι) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJle 2
        _ = L ^ (ι + ι) := by rw [Real.rpow_add hLpos]; ring
        _ ≤ L ^ (ι + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hJL : (J : ℝ) * (8 * L + 6) ≤ L ^ ι * (14 * L) :=
      mul_le_mul hJle (by linarith) (by positivity) (by positivity)
    have e : L ^ ι * (14 * L) = 14 * L ^ (ι + 1) := by
      rw [Real.rpow_add hLpos, Real.rpow_one]; ring
    linarith
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-(B0parS δ C E ζ ζβ ι ϱ k)) :=
    exp_neg_le_rpow_shift hLpos hD.1.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_exp : ι + 1 + (4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 9) + E ≤ B0parS δ C E ζ ζβ ι ϱ k := by
    nlinarith
  have hLpow : L ^ (ι + 1) * L ^ (-(B0parS δ C E ζ ζβ ι ϱ k)) *
      L ^ (4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 9) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hSabs0 : 0 ≤ SabsPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc := by
    unfold SabsPrim
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0parS δ C E ζ ζβ ι ϱ k))) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc ‖SminPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc -
          ∑ r ∈ DyadicR x ι lam Y,
            ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTD x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc (2 ^ r)‖
      ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
          SabsPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α βc := h1
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0parS δ C E ζ ζβ ι ϱ k)))) *
          (Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 9)) :=
        mul_le_mul hpref h2 hSabs0 (by positivity)
    _ = 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-(B0parS δ C E ζ ζβ ι ϱ k)) *
            L ^ (4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 9)) := by ring
    _ ≤ 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)


theorem lem93ShiftU : Lem93ShiftUStmt :=
  lem93ShiftU_of_abs lem93ShiftAbsU sabsPrimU

end KcShiftUnif
