import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.Transfer.Main
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.ContrX
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.L93X

/-!
# Generalized-δ minor-arc transfer, Lemma 9.3, and moment contraction

Proves `minTransferXd`, `lem93AbsXd`, and `minContrXd` for arbitrary `0 < δ ≤ 39 / 100`
by reusing the public core lemmas of `KcShiftProp148WeightedCountSizeX.Minor.{Transfer.Main, ContrX, L93X}`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex Filter

namespace KcShiftCor147

open KcShiftTII KcShiftTII.C2Red KcShiftTII.HA KcShiftP71 KcShift148 KcShift148.Minor

/-! ## Part 1: `minTransferXd` -/

theorem minTransferXd : MinTransferXdStmt := by
  intro θ₂ ζ ι ϱ δ B₀ E k hδ0 hδ39 hPar hB2 hk hE η ψ hη hψ
  obtain ⟨hθ0, hθ1, -, -, hι, hϱι, hϱ1⟩ := hPar
  obtain ⟨Cm, hCm, L₁, hmain⟩ :=
    Tr.main_def θ₂ ι ϱ δ k E hθ0 hθ1 hι hϱι hϱ1 hδ0 hk hE
  set L₂ : ℝ := max L₁ 2 with hL₂
  refine ⟨Cm, hCm, max 3 (Real.exp L₂), le_max_left _ _, ?_⟩
  intro x hx N hN0 A₀ lam hA0 hfam M₁ M₂ Y D hMR h hh J R Wbox Mbound hMb0 hbound
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlogx : L₂ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]; exact (le_max_right _ _).trans hx
  have hL1 : L₁ ≤ Real.log x := (le_max_left _ _).trans hlogx
  have hlog1 : 1 ≤ Real.log x := le_trans (by norm_num : (1 : ℝ) ≤ 2) ((le_max_right _ _).trans hlogx)
  have hll : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hlog1
  have hlam1 : 2 * Real.log (Real.log x) ≤ lam 1 := by
    have := hfam.1
    nlinarith
  obtain ⟨hM1, hM2, -, hXle, hN250, hY1, hAY, hD1, -, hDhi⟩ := hMR
  have hM2_d : x ^ δ ≤ (M₂ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1 hδ39).trans hM2
  have hNMN : (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by
    have : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    linarith
  have hNx : (N.natAbs : ℝ) ≤ x := hNMN.trans hXle
  set P : Tr.Prm := ⟨θ₂, ι, ϱ, δ, A₀, k, η, ψ, x, N, lam, M₁, M₂, Y, D, h⟩ with hPdef
  have hP : Tr.Hyp P :=
    ⟨hθ0, hθ1, hι, hϱι, hϱ1, hδ0, by linarith, hA0, hk,
      hη.2.2, hψ.2.2.2.2, hψ.2.2.1, hh, hx3, hN0, hNx,
      hlam1, hfam.2.1, hfam.2.2, hM1, hM2_d, hNMN, hY1, hAY, hD1, hDhi⟩
  have hT := hmain P rfl rfl rfl rfl rfl hP hL1
  have hMb : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Ico (0 : ℝ) 1,
      ‖Tr.M_R P s t₀ r‖ ≤ Mbound :=
    fun s hs t₀ ht r hr => hbound s t₀ r hs.1 hs.2 ht.1 ht.2 hr.1 hr.2
  have hA := Tr.norm_avgM_le P Mbound hMb0 hMb
  have key : ‖Tr.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ)‖ ≤
      15 * Mbound + Cm * Real.log x ^ (-(2 * (KcShiftTII.Rpar x ϱ : ℝ)) * E) := by
    have h1 := norm_sub_norm_le (Tr.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) *
      (P.N₀ : ℝ)) : ℂ)) (Tr.avgM P)
    have hT' : ‖Tr.T_R P / (((P.D : ℝ) * (P.Y : ℝ) * (P.M : ℝ) * (P.N₀ : ℝ)) : ℂ) -
        Tr.avgM P‖ ≤ Cm * Real.log x ^ (-(2 * (KcShiftTII.Rpar x ϱ : ℝ)) * E) := hT
    linarith
  rw [← Tr.T_R_eq P] at key
  exact key

/-! ## Part 2: `lem93AbsXd` -/

private lemma exp_twenty_ge_d : (1296 : ℝ) ≤ Real.exp 20 := by
  have h5 : (6 : ℝ) ≤ Real.exp 5 := by
    have := Real.add_one_le_exp (5 : ℝ); linarith
  have h20 : Real.exp 20 = Real.exp 5 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  calc (1296 : ℝ) = 6 ^ 4 := by norm_num
    _ ≤ Real.exp 5 ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4

private lemma family_large_d {x : ℝ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 2 ≤ B₀) (hθ2 : θ₂ < 1 / 2) (hL : Real.exp 20 ≤ Real.log x) :
    40 ≤ lam 1 ∧ 2 * lam k ≤ Real.log x ∧ 2 * Real.log x * Real.exp (-(lam 1)) ≤ 1 / 120 := by
  set L := Real.log x with hLdef
  have h1296 := exp_twenty_ge_d
  have hLpos : 0 < L := by linarith
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL
  have hlam1 : B₀ * Real.log L ≤ lam 1 := hF.1
  have h2log : 2 * Real.log L ≤ lam 1 := by nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hk : lam k ≤ L ^ θ₂ := hF.2.1
    have hL1 : 1 ≤ L := by linarith
    have hrp : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hθ2.le
    rw [← Real.sqrt_eq_rpow] at hrp
    have hsq := Real.sq_sqrt hLpos.le
    have hs2 : 2 ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hLpos.le]; linarith
    nlinarith [Real.sqrt_nonneg L]
  · have hexp : Real.exp (-(lam 1)) ≤ Real.exp (-(2 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(2 * Real.log L)) = 1 / (L * L) := by
      rw [Real.exp_neg, show 2 * Real.log L = Real.log (L * L) by
        rw [Real.log_mul hLpos.ne' hLpos.ne']; ring, Real.exp_log (by positivity), one_div]
    rw [hval] at hexp
    calc 2 * L * Real.exp (-(lam 1)) ≤ 2 * L * (1 / (L * L)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith

open Classical in
private lemma lem93_recast_d {x ζ ι A₀ : ℝ} {N : ℤ} {k M₁ M₂ a b c₂ d₂ Y Hb : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h α β : ℕ → ℂ}
    (hN : N ≠ 0) (hHb : 4 ≤ Hb) (hHx : (Hb : ℝ) ≤ x) (hk : 1 ≤ k) (hJ : 1 ≤ Jpar x ι)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hMa : M₁ ≤ a) (hb : b ≤ 2 * M₁) (hMc : M₂ ≤ c₂) (hd : d₂ ≤ 2 * M₂)
    (hd2 : d₂ ≤ Hb) (hY1 : 1 ≤ Y) (h4Y : 4 * Y ≤ Hb)
    (hVj : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ))
    (hAYne : (AYX x N k lam Y).Nonempty)
    (hα_nc : ∀ m, ¬ Nat.Coprime m N.natAbs → α m = 0) :
    ‖SminPrimRoughX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDX x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrimX x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β := by
  have key := L93X.lemma93_dyadic_sum_bound_s (x := x) (N := N) (k := k) (J := Jpar x ι)
    (M := M₁) (N₀ := M₂) (M₁ := a) (M₂ := b) (N₁ := c₂) (N₂ := d₂) (Y := Y) (ζ := ζ)
    (A₀ := A₀) (lam := lam) (Hb := Hb) (η := η) (ψ := ψ)
    hN hHb hHx hk hJ hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hVj h α β hAYne
  dsimp only at key
  set I₀ := (Finset.Ioc a b).filter
    (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) with hI₀def
  set I₁ := (Finset.Ioc a b).filter
    (fun m => (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs) with hI₁def
  have hIsub : I₁ ⊆ I₀ := by
    intro m hm
    simp only [I₁, I₀, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩
  have hIzero : ∀ m ∈ I₀, m ∉ I₁ → α m = 0 := by
    intro m hm hm1
    apply hα_nc
    intro hcop
    apply hm1
    simp only [I₁, I₀, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2, hcop⟩
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · refine congrArg norm (congrArg₂ (· - ·) ?_ ?_)
    · unfold SminPrimRoughX
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [← Finset.sum_subset hIsub (fun m hm hm1 => by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
          Finset.sum_eq_zero fun s _ => ?_
        split_ifs
        · rw [hIzero m hm hm1]; ring
        · rfl)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_subset hIsub (fun r hr hr1 => by
        refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        split_ifs
        · rw [hIzero r hr hr1, star_zero]; ring
        · rfl)]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
        Finset.sum_congr rfl fun s _ => ?_
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · refine Finset.sum_congr (by unfold KcShiftTII.C2Red.DyadicR; ext r; simp only [Finset.mem_filter])
        fun r _ => congrArg _ ?_
      unfold pairTDX kappaJX
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSetX boxD inFiber isProdCardX
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      · unfold stateSetX boxD inFiber isProdCardX
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      have hfD_eq : ∀ u : (ℕ × ℕ) × ℕ,
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u =
          if (u.1.1 / u.2) ∈ I₁ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ then
            star (α (u.1.1 / u.2)) * β u.1.2
          else 0 := by
        intro u
        unfold fD
        by_cases h1 : (u.1.1 / u.2) ∈ I₁ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (show (u.1.1 / u.2) ∈ I₀ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂ from ⟨hIsub h1.1, h1.2⟩)),
            ite_eq_left_of_eq_true _ _ (eq_true h1)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
          by_cases h0 : (u.1.1 / u.2) ∈ I₀ ∧ u.1.2 ∈ Finset.Ioc c₂ d₂
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
            have hnot1 : u.1.1 / u.2 ∉ I₁ := fun hm1 => h1 ⟨hm1, h0.2⟩
            dsimp only
            rw [hIzero _ h0.1 hnot1, star_zero, zero_mul]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg star (hfD_eq u)) ?_) (hfD_eq u')
      unfold KTX
      dsimp only
      refine ite_congr rfl (fun _ => congrArg _ ?_) (fun _ => rfl)
      unfold Hmin minorArcs
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  · refine congrArg _ ?_
    unfold SabsPrimX
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_subset hIsub (fun m hm hm1 => by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
        Finset.sum_eq_zero fun s _ => ?_
      split_ifs <;> simp [hIzero m hm hm1])]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_subset hIsub (fun r hr hr1 => by
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      split_ifs <;> simp [hIzero r hr hr1])]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun s _ => ?_
    refine ite_congr rfl (fun _ => congrArg norm (congrArg _ ?_)) (fun _ => rfl)
    unfold Hmin minorArcs
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

open Classical in
theorem lem93AbsXd : Lem93AbsXdStmt := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 _hδ39 hP η ψ hη hψ
  have hPF := paramHypX_facts hP
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζh, hι, _hsum, _hϱ, _hC, _hE, _hζβ, _hF0, hk, _hιk⟩ := hP
  have hB10 : 10 ≤ B0parX C E ζ ζβ ι ϱ k := by linarith [hPF.2.2.2.2.2.2.2.2.2]
  have hB2 : 2 ≤ B0parX C E ζ ζβ ι ϱ k := by linarith
  have hB0 : 0 < B0parX C E ζ ζβ ι ϱ k := by linarith
  set T4 : ℝ := (32 * (k : ℝ)) ^ (1 / (1 - θ₂)) with hT4def
  set L₀ : ℝ := max (Real.exp 20) (max T4 1) with hL₀def
  set x₀ : ℝ := max (max 3 (Real.exp L₀)) ((2 : ℝ) ^ (1 / δ)) with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨x₀, hx₀3, ?_⟩
  intro x hx N hN lam M₁ M₂ a b c₂ d₂ α β hD h _hh Y hY1 hAYne
  obtain ⟨hF, hR, hCo⟩ := hD
  obtain ⟨hM₁, _hM₂, _hX34, hX1, hNx250, hMa, hb, hMc, hd⟩ := hR
  obtain ⟨_, _, hα0, _⟩ := hCo
  set L := Real.log x with hLdef
  have hx3 : (3 : ℝ) ≤ x := le_trans hx₀3 hx
  have hxpos : 0 < x := by linarith
  have hL_ge_L₀ : L₀ ≤ L := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have h20 : Real.exp 20 ≤ L := le_trans (le_max_left _ _) hL_ge_L₀
  have hT4_le : T4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_L₀)
  have hL1_le : (1 : ℝ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge_L₀)
  have h1296 : (1296 : ℝ) ≤ L := le_trans exp_twenty_ge_d h20
  have hL1 : 1 < L := by linarith
  have hL4 : (4 : ℝ) ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hkL : 32 * (k : ℝ) * L ^ θ₂ ≤ L := by
    have h1 := HA.rpow_gap (a := θ₂) (b := 1) (K := 32 * (k : ℝ)) (by linarith) (by positivity)
      hL1_le hT4_le
    rwa [Real.rpow_one] at h1
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at this; linarith
  have hx4 : (4 : ℝ) ≤ x := by
    have : Real.exp 2 ≤ x := by
      rw [← Real.exp_log hxpos]; exact Real.exp_le_exp.2 (by linarith)
    linarith
  obtain ⟨h40, _h2k, hsmall⟩ := family_large_d hF hB2 hθ₂h h20
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB0 hL1 hij
  have hlam : 0 < lam 1 := lam_one_pos hF hB0 hL1
  have hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1) := fun i =>
    lam_one_le hF hB0 hL1 _ (by omega) (by omega)
  have hVj : ∀ i : Fin k, (1 : ℝ) / 30 ≤ ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ) :=
    fun i => markSetX_inv_sum_ge hF hB10 hL4 hN hNx h40 hsmall i
  have hJ : 1 ≤ Jpar x ι := by
    unfold Jpar
    exact Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hHb : 4 ≤ Nat.floor x := Nat.le_floor (by norm_num; linarith)
  have hHx : ((Nat.floor x : ℕ) : ℝ) ≤ x := Nat.floor_le hxpos.le
  have hxd : (2 : ℝ) ≤ x ^ δ := by
    have h2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one]
      _ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) h2 hδ0.le
  have hd2 : d₂ ≤ Nat.floor x := by
    apply Nat.le_floor
    have hM1r : (2 : ℝ) ≤ (M₁ : ℝ) := hxd.trans hM₁
    have hM2r : (0 : ℝ) ≤ (M₂ : ℝ) := Nat.cast_nonneg _
    have h1 : (d₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hd
    nlinarith only [hM1r, hM2r, h1, hX1]
  have h4Y : 4 * Y ≤ Nat.floor x := by
    apply Nat.le_floor
    obtain ⟨a₀, ha₀⟩ := hAYne
    have hYa : Y ≤ a₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₀).1).1
    have hsum_lam : ∑ i ∈ Finset.Icc 1 k, lam i ≤ (k : ℝ) * L ^ θ₂ := by
      calc ∑ i ∈ Finset.Icc 1 k, lam i
          ≤ ∑ _i ∈ Finset.Icc 1 k, lam k :=
            Finset.sum_le_sum fun i hi =>
              lam_mono hF hB0 hL1 i k (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 le_rfl
        _ = (k : ℝ) * lam k := by
            rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
        _ ≤ (k : ℝ) * L ^ θ₂ := mul_le_mul_of_nonneg_left hF.2.1 (Nat.cast_nonneg k)
    have hae : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      (inAX_bounds hF hB0 hL1 (Finset.mem_filter.mp ha₀).2).2.1.trans
        (Real.exp_le_exp.mpr (by linarith only [hsum_lam]))
    have hYr : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hθp : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    have hkθ : 0 ≤ (k : ℝ) * L ^ θ₂ := mul_nonneg hk0.le hθp.le
    have h5 : 2 + 2 * (k : ℝ) * L ^ θ₂ ≤ L := by linarith only [hkL, h1296, hkθ]
    push_cast
    calc 4 * (Y : ℝ) ≤ Real.exp 2 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul he2 (hYr.trans hae) (by positivity) (by positivity)
      _ = Real.exp (2 + 2 * (k : ℝ) * L ^ θ₂) := (Real.exp_add _ _).symm
      _ ≤ Real.exp L := Real.exp_le_exp.2 h5
      _ = x := Real.exp_log hxpos
  exact lem93_recast_d (A₀ := A0par C E ζ ζβ ι ϱ k) (η := η) (ψ := ψ) (h := h) (α := α) (β := β)
    hN hHb hHx hk hJ hdisj hlam hle hMa hb hMc hd hd2 hY1 h4Y hVj hAYne
    (fun m hnc => hα0 m (fun h => hnc h.2.2.2))

/-! ## Part 3: `minContrXd` -/

section ContrPart

open ChowlaRUON ChowlaRMC KcThm26.CM KcThm26.CM.KSC Classical

private lemma contr_scale_facts {x θ₂ A₀ t : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hk1 : 1 ≤ k) (hN : N ≠ 0) (hA0 : 0 ≤ A₀) (ht0 : 0 ≤ t)
    (hx0 : 0 < x) (hL240 : 240 ≤ Real.log x) (hc4 : 5 ≤ Real.log x ^ (1 - θ₂))
    (hc5 : 40 ≤ 10 * Real.log (Real.log x))
    (hF : Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂)
    (hY1 : 1 ≤ Y) (hAYne : (AYX x N k lam Y).Nonempty) :
    let L := Real.log x
    let Bm := 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)
    40 ≤ lam 1 ∧ 2 * L * Real.exp (-lam 1) ≤ 1 / 120 ∧
      GoodScaleX x N k lam ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j)) ∧
      Real.log Y + 1 ≤ L ∧ 4 * Y ≤ HX x N ∧ L ^ (Bm - 1) ≤ Y ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → lam 1 ≤ lam j) := by
  intro L Bm
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hBm10 : 10 ≤ Bm := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp only [Bm]; linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h40 : 40 ≤ lam 1 := by
    have h10 : 10 * Real.log L ≤ Bm * Real.log L :=
      mul_le_mul_of_nonneg_right hBm10 hlogL0
    exact (hc5.trans h10).trans hF.1
  have hsmall : 2 * L * Real.exp (-lam 1) ≤ 1 / 120 := by
    have h2log : 2 * Real.log L ≤ lam 1 := by
      have : 2 * Real.log L ≤ Bm * Real.log L :=
        mul_le_mul_of_nonneg_right (by linarith) hlogL0
      exact this.trans hF.1
    have hexp_neg : Real.exp (-lam 1) ≤ (L ^ 2)⁻¹ := by
      calc Real.exp (-lam 1) ≤ Real.exp (-(2 * Real.log L)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * Real.log L))⁻¹ := Real.exp_neg _
        _ = (Real.exp ((2 : ℕ) * Real.log L))⁻¹ := by norm_num
        _ = ((Real.exp (Real.log L)) ^ 2)⁻¹ := by rw [Real.exp_nat_mul]
        _ = (L ^ 2)⁻¹ := by rw [Real.exp_log hLpos]
    have h2L : 2 * L * (L ^ 2)⁻¹ = 2 / L := by field_simp
    calc 2 * L * Real.exp (-lam 1) ≤ 2 * L * (L ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_neg (by linarith)
      _ = 2 / L := h2L
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  obtain ⟨hmono, hseven, hsum⟩ := fam_facts hk1 h40 hF.2.2
  have hLθ : 5 * L ^ θ₂ ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg hLpos.le θ₂)
    rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
  have hMx4 : 4 * x ≤ (Mx x N : ℝ) := by
    unfold Mx; push_cast
    have := Nat.lt_floor_add_one (5 * x)
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have hxge1 : 1 ≤ x := by rw [← hxL]; exact Real.one_le_exp (by linarith)
    linarith
  have hgs : GoodScaleX x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7 := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hp := hmono (i + 1) (by omega) (by omega)
        linarith
      unfold sc
      split_ifs with h
      · rfl
      · exact (h hcond).elim
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with heq | hlt
      · rw [heq]
      · have h7 := hseven (j + 1) k (by omega) hlt le_rfl
        have hp := hmono (j + 1) (by omega) (by omega)
        linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith [hF.2.1])
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF (by linarith) (by linarith) hij
  obtain ⟨a, ha⟩ := hAYne
  unfold AYX at ha
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := inAX_prod hdisj haY.2
  have hfm := fun i => mem_markSetX.mp (hf i)
  have ha_up : (a : ℝ) ≤ Real.exp (L - 1) := by
    have hle : (a : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]; push_cast
      calc ∏ i, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfm i).2.2.2.1)
        _ = _ := (Real.exp_sum _ _).symm
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
    exact hle.trans (Real.exp_le_exp.mpr (by linarith [hF.2.1]))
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
  have hYH : 4 * Y ≤ HX x N := by
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_HX hN)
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
  exact ⟨h40, hsmall, hgs, hdisj, hlogY, hYH, hYlo, hmono⟩

private lemma contr_bounds_d (P : SMP) {x ι ϱ A₀ t E₀ Cu K1 K2 : ℝ} {k Y : ℕ}
    (hPk : P.k = k) (hPR : P.R = Rpar x ϱ) (hPLv : P.Lv = Real.log x)
    (hPlevel : P.level = Real.log x ^ A₀) (hPslot : P.slotNumber = (Jpar x ι + 1) ^ k)
    (hPY' : P.Y = Y)
    (hϱ0 : 0 < ϱ) (hE₀ : 0 < E₀) (hE₀t : E₀ < t)
    (hιk : ι * (k : ℝ) > 2 * t + ϱ) (hA0 : 0 ≤ A₀)
    (hCu : 0 < Cu) (hK2 : K2 = 16 * 10 ^ 14 * (180 : ℝ) ^ k)
    (hK1def : K1 = 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1)
    (hL240 : 240 ≤ Real.log x) (hK1 : K1 ≤ Real.log x ^ (t - E₀))
    (hc3 : 2 * (k : ℝ) + 1 ≤ Real.log x ^ (1 - ϱ))
    (hfsB : 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) * Real.log (Real.log x) ≤ P.firstScale)
    (hYlo : Real.log x ^ (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) - 1) ≤ (Y : ℝ)) :
    ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
      ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R)))) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 ∧
    (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
      (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
      (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
      (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
  set L := Real.log x
  set Bm : ℝ := 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) with hBm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hLpos : 0 < L := by linarith only [hL240]
  have hL1 : 1 ≤ L := by linarith only [hL240]
  have hR : (P.R : ℝ) ≤ L ^ ϱ := by rw [hPR]; exact R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hm : (((P.k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * k * L ^ ϱ := by
    rw [hPk]; push_cast
    nlinarith only [hR, hk0]
  have hm1 : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hLpos.le ϱ)
    rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
    linarith only [hm, hLϱ1, h5]
  have hsl : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    rw [hPslot]
    have hJ : L ^ ι ≤ (KcShiftTII.Jpar x ι : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ k
  have hraw : P.rawSaving (P.k * (2 * P.R)) ≤ (2 * k + 100) * L ^ (-2 * t) := by
    have h1 := raw_numS (k := k) (t := t) hL1 hm (Nat.cast_nonneg _) hm1 hsl
      (by linarith only [hιk]) hfsB (by rw [hBm]; linarith only [hk0, hA0, hE₀, hE₀t])
    simpa only [SMP.rawSaving, hPk, hPLv] using h1
  have hraw0 : 0 ≤ P.rawSaving (P.k * (2 * P.R)) := by unfold SMP.rawSaving; positivity
  have h36nn : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
  have h108nn : 0 ≤ 108 * K2 ^ 2 := by positivity
  have hK1a : 1 ≤ K1 := by rw [hK1def]; linarith only [hCu, h36nn, h108nn]
  have hL2t : K1 ≤ L ^ (2 * t) :=
    hK1.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hE₀, hE₀t]))
  have hraw1 : P.rawSaving (P.k * (2 * P.R)) ≤ 1 := by
    refine hraw.trans ?_
    have hkk : 2 * (k : ℝ) + 100 ≤ L ^ (2 * t) := by
      refine le_trans ?_ hL2t
      have h1 : 1 ≤ ((180 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      rw [hK1def]; nlinarith only [h1, h108nn, hCu, hk0]
    have e : L ^ (2 * t) * L ^ (-2 * t) = 1 := by rw [← Real.rpow_add hLpos]; simp
    have hp := Real.rpow_pos_of_pos hLpos (-2 * t)
    nlinarith only [hkk, e, hp]
  refine ⟨?_, ?_⟩
  · rw [hPk, hPLv]
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    rw [← hPk]
    have hc : (0 : ℝ) ≤ (180 : ℝ) ^ k := by positivity
    have hrl := Real.rpow_pos_of_pos hLpos (-2 * t)
    calc ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
          ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R))))
        ≤ ((180 : ℝ) ^ k * ((2 * k + 100) * L ^ (-2 * t))) * ((180 : ℝ) ^ k * 34) := by
          have hpk : (180 : ℝ) ^ P.k = (180 : ℝ) ^ k := by rw [hPk]
          rw [hpk]
          apply mul_le_mul (mul_le_mul_of_nonneg_left hraw hc)
            (mul_le_mul_of_nonneg_left (by linarith only [hraw1]) hc) (by positivity) (by positivity)
      _ = (36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100)) / 36 * L ^ (-2 * t) := by ring
      _ ≤ K1 / 36 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hrl.le
          rw [hK1def]; linarith only [hCu, h108nn]
  · have hmaj := maj_numS (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
      (fs := P.firstScale) hL1 (by rw [hK2]; positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
      (by rw [hBm]; linarith only [hk0, hA0, hE₀, hE₀t])
      (by rw [hBm]; linarith only [hk0, hA0, hE₀, hE₀t])
    rw [hPLv]
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    have hmaj' : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
          (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
          (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
          (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ 3 * K2 ^ 2 * L ^ (-2 * t) := by
      simpa only [SMP.majorSaving, hPk, hPlevel, hPY', hK2] using hmaj
    refine hmaj'.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    rw [hK1def]; linarith only [hCu, h36nn]

private lemma contr_step_d {x θ₂ ι ϱ A₀ t E₀ Cu K1 K2 : ℝ} {N : ℤ} {k M₁ M₂ Y D : ℕ}
    {lam : ℕ → ℝ} {η ψ : ℝ → ℝ} {h : ℕ → ℂ} {s t₀ r : ℝ}
    (hk1 : 1 ≤ k) (hϱ0 : 0 < ϱ) (hE₀ : 0 < E₀) (hE₀t : E₀ < t)
    (hιk : ι * (k : ℝ) > 2 * t + ϱ) (hN : N ≠ 0) (hA0 : 0 ≤ A₀) (htA : t + 1 ≤ A₀)
    (hCu : 0 < Cu) (hK2 : K2 = 16 * 10 ^ 14 * (180 : ℝ) ^ k)
    (hK1def : K1 = 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1)
    (hL240 : 240 ≤ Real.log x) (hK1 : K1 ≤ Real.log x ^ (t - E₀))
    (hc3 : 2 * (k : ℝ) + 1 ≤ Real.log x ^ (1 - ϱ))
    (hηb : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψe : ∀ u, ψ (-u) = ψ u)
    (hψb : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (hh : ∀ a', ‖h a'‖ ≤ 1)
    (hF : Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂)
    (hNx : (N.natAbs : ℝ) ≤ x) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hs : s ∈ Set.Icc (1 : ℝ) 16) (ht₀ : t₀ ∈ Set.Icc (1 : ℝ) 2) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h40 : 40 ≤ lam 1) (hsmall : 2 * Real.log x * Real.exp (-lam 1) ≤ 1 / 120)
    (hgs : GoodScaleX x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (hlogY : Real.log Y + 1 ≤ Real.log x) (hYH : 4 * Y ≤ HX x N)
    (hYlo : Real.log x ^ (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) - 1) ≤ Y)
    (hmono : ∀ j : ℕ, 1 ≤ j → j ≤ k → lam 1 ≤ lam j)
    (hUn : ∀ (lam' : ℕ → ℝ) (H : ℕ), 4 ≤ H → ∀ Jp : Finset ℕ, Jp.card = k →
      (∀ j ∈ Jp, (1 : ℝ) / 30 ≤ Vj lam' H j) →
      ∀ (W : Finset Point) (s' r' : ℝ), PosOK W s' r' → s' ∈ Set.Icc (1 : ℝ) 16 →
      ∀ (Y' D' d : ℕ) (P' : ℝ), 1 ≤ Y' → 1 ≤ P' → 2 * P' ≤ (Y' : ℝ) →
        1 ≤ D' → D' ≤ d → d < 2 * D' → ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        ∀ h' : ℕ → ℂ, (∀ a', ‖h' a'‖ ≤ 1) →
        OpBound (wgS W Y' d r' v ×ˢ Ad lam' H Jp Y' d)
          (ukH lam' H Jp Y' d η ψ P' h')
          (Cu * (1 / P' + (Y' : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y' : ℝ) + 1))) :
    let J := Jpar x ι
    let R := Rpar x ϱ
    let Wbox : ℤ := KcShiftTII.Wpar R D Y
    ‖MRX x N k lam η ψ A₀ h J R D Y M₁ M₂ Wbox s t₀ r‖ ≤
      1 * Real.log x ^ (-(2 * (R : ℝ)) * E₀) := by
  set L := Real.log x
  set Bm : ℝ := 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) with hBm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hBm10 : 10 ≤ Bm := by rw [hBm]; linarith only [hk0, hA0, hE₀, hE₀t]
  have hLpos : 0 < L := by linarith only [hL240]
  have hL1 : 1 ≤ L := by linarith only [hL240]
  set Wbox : ℤ := KcShiftTII.Wpar (KcShiftTII.Rpar x ϱ) D Y
  set P := mkPX x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hPdef
  have hH4 : 4 ≤ P.H := four_le_HX hN
  have hsc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    change (1 : ℝ) / 30 ≤ Vj lam (HX x N) j
    rw [Vj_eqX hN hgs ⟨j, hjk⟩]
    exact markSetX_inv_sum_ge hF hBm10 (by linarith only [hL240]) hN hNx h40 hsmall ⟨j, hjk⟩
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : P.Jp.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    simp only [SMP.firstScale, hne, ↓reduceDIte]
    apply Finset.le_inf'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hgs.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : Bm * Real.log L ≤ P.firstScale := hF.1.trans hfs
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith only [hL240]
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith only [hk0, hA0, hE₀, hE₀t])).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith only [hk0, hA0, hE₀, hE₀t])).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have hLA0 := Real.rpow_nonneg hLpos.le A₀
    nlinarith only [e1, hL240, hLA0]
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (HX x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have h36 : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
      have h108 : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith only [h36, h108]
    exact absorb_unlS (by linarith only [hL240]) hCu htA hA0 hY10 hlogY (by linarith only [h6, hK1])
  obtain ⟨hrawRC, hmajRC⟩ := contr_bounds_d P rfl rfl rfl rfl rfl rfl
    hϱ0 hE₀ hE₀t hιk hA0 hCu hK2 hK1def hL240 hK1 hc3 hfsB hYlo
  have hbound := moment_stepS P (E := E₀) hH4 hsc hv hηb hψe hψb hh hψ0 hL6 hP1 hYH h40' hun
    hrawRC hmajRC
  dsimp only
  rw [moment_eqX η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hN hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf

theorem minContrXd : MinContrXdStmt := by
  intro θ₂ ζ ι ϱ δ t E₀ k _hδ0 _hδ39 hMP hE₀ hE₀t hιk hk1 η ψ hη hψ
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, hι, hιϱ, hϱ⟩ := hMP
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1
    with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 240 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ (1 - ϱ) ∧ 5 ≤ L ^ (1 - θ₂) ∧ 40 ≤ 10 * Real.log L :=
    (Filter.eventually_ge_atTop 240).and (((tendsto_rpow_atTop hg0).eventually_ge_atTop K1).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5).and
      ((Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 10)).eventually_ge_atTop
        40))))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 240)), le_max_left _ _, ?_⟩
  intro x hx N hN A₀ lam hA₀pos htA hF M₁ M₂ Y D hMR h hh s t₀ r hs1 hs16 ht1 ht2 hr0 hr1
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hxe : Real.exp (max L0 240) ≤ x := (le_max_right _ _).trans hx
  have hLge : max L0 240 ≤ Real.log x := by
    rw [← Real.log_exp (max L0 240)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨hL240, hK1, hc3, hc4, hc5⟩ := hL0 (Real.log x) ((le_max_left _ _).trans hLge)
  obtain ⟨_, _, _, hM12le, hNle, hY1, hAYne, hD1, _, _⟩ := hMR
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  obtain ⟨h40, hsmall, hgs, hdisj, hlogY, hYH, hYlo, hmono⟩ :=
    contr_scale_facts hk1 hN hA₀pos.le (by linarith) hx0 hL240 hc4 hc5 hF hY1 hAYne
  exact contr_step_d hk1 hϱ0 hE₀ hE₀t hιk hN hA₀pos.le htA hCu hK2 hK1def hL240 hK1 hc3
    hηb hψ0 hψe hψb hh hF hNx hY1 hD1 ⟨hs1, hs16⟩ ⟨ht1, ht2⟩ ⟨hr0, hr1.le⟩
    h40 hsmall hgs hdisj hlogY hYH hYlo hmono hUn

end ContrPart

end KcShiftCor147
