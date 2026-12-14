import Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum.Parameters

namespace KcShiftTII.C2Red

section

open Finset Classical
open scoped BigOperators

open private KcShiftTII.C2Red.sum6_sub from Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise
open private KcShiftTII.C2Red.norm_sum6_le from Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise
open private KcShiftTII.C2Red.noncop_Qmaj_pair_le from Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise
open private KcShiftTII.C2Red.Hmin_eq_zero_of_noncop_ms_rn from Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise
open private KcShiftTII.C2Red.coprime_PQ_iff from Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Excise

private lemma param_ineqsAllZeta {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHypAllZeta θ₂ ζ ι ϱ δ C E ζβ k) :
    0 < A0par C E ζ ζβ ι ϱ k ∧
    2 ≤ B0par δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 ≤ B0par δ C E ζ ζβ ι ϱ k ∧
    3 * A0par C E ζ ζβ ι ϱ k + 2 ≤ B0par δ C E ζ ζβ ι ϱ k ∧
    E + 4 * C + 3 + 3 * A0par C E ζ ζβ ι ϱ k ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨_, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  exact ⟨hA0, by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1000000 in
private theorem excise_shiftAllZeta : ExciseShiftStmtAllZeta := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨hA₀, hB2, hBE, hBA, hBEA⟩ := param_ineqsAllZeta hP
  set A₀ := A0par C E ζ ζβ ι ϱ k
  set B₀ := B0par δ C E ζ ζβ ι ϱ k
  have hB0pos : 0 < B₀ := by linarith
  obtain ⟨C32, hC32, x32, hx32_3, hlem32⟩ :=
    HA.lem32 θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB2 hBE hk N hN
  obtain ⟨C35, hC35, x35, hx35_3, hlem35⟩ :=
    HA.lem35 θ₂ ζ δ C ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hB2 hk N hN
  obtain ⟨C36, hC36, x36, hx36_3, hlem36⟩ :=
    HA.lem36 θ₂ ζ δ C ζβ B₀ A₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hA₀ hBA hk η ψ hη hψ N hN
  obtain ⟨xL, hxL_3, hxL⟩ := HA.x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  have hζpos : 0 < ζ := lt_trans hθ hθζ
  set L_extra : ℝ := max (((2 * (k : ℝ) + 5) : ℝ) ^ (1 / (ζ - θ₂)))
    (((N.natAbs : ℝ) + 1) ^ (1 / ζ))
  set xN : ℝ := ((N.natAbs : ℝ) + 2) ^ 2
  set x₀ : ℝ := max (max x32 x35) (max (max x36 xL) (max xN (Real.exp L_extra)))
  have hx₀3 : 3 ≤ x₀ :=
    le_trans hx32_3 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k, by positivity, x₀, hx₀3, fun x hx => ?_⟩
  have hx32 : x32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx35 : x35 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx36 : x36 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxL' : xL ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hx
  have hxN' : xN ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hxE' : Real.exp L_extra ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hxL x hxL'
  set L := Real.log x with hLdef
  have hL_extra : L_extra ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hxpos]; exact hxE'
  intro lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hne
  obtain ⟨hL1, _, _, _, _, hmark, _, _, hXle, hM1_1, hM2_1⟩ :=
    HA.data_setup hB2 hδ hxpos hL20 hLN hLk hD
  have hLpos : 0 < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hF := hD.1
  have hR := hD.2.1
  have hCo := hD.2.2
  -- Vmass lower bound: 1 ≤ 576^k * V^2
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have hlogL : 20 ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hLpos]; exact hL20
    have h40 : 40 ≤ lam 1 :=
      calc (40 : ℝ) = 2 * 20 := by norm_num
        _ ≤ B₀ * Real.log L := mul_le_mul hB2 hlogL (by norm_num) hB0pos.le
        _ ≤ lam 1 := hF.1
    have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hLθ : 0 ≤ L ^ θ₂ := by positivity
      have h2k : 2 * L ^ θ₂ ≤ 32 * (k : ℝ) * L ^ θ₂ :=
        mul_le_mul_of_nonneg_right (by linarith) hLθ
      have h2 : 2 * lam k ≤ L := by linarith [hF.2.1, hLk]
      calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
        _ = x := Real.exp_log hxpos
        _ ≤ 5 * x := by linarith
    have hV := HA.Vmass_lower (N := N) hF hB0pos hL1 h40 hk5
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc (1 : ℝ) = (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 := h2.symm
      _ ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Size bounds for N and 5Y vs exp(L^ζ) and x^(3/4)
  have hN_lt_x34 : (N.natAbs : ℝ) < x ^ (3 / 4 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ x := by linarith [le_trans hx₀3 hx]
    have h1 : (N.natAbs : ℝ) + 2 ≤ x ^ (1 / 2 : ℝ) := by
      have hsq : ((N.natAbs : ℝ) + 2) ^ (2 : ℝ) ≤ x := by
        simpa [xN, Real.rpow_two] using hxN'
      have := Real.rpow_le_rpow (by positivity) hsq (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at this
    have h2 : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hN_le_x : (N.natAbs : ℝ) ≤ x := by
    have hN0 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have h1 : (1 : ℝ) ≤ (N.natAbs : ℝ) + 2 := by linarith
    have hN2 : (N.natAbs : ℝ) ≤ ((N.natAbs : ℝ) + 2) ^ 2 :=
      calc (N.natAbs : ℝ) ≤ ((N.natAbs : ℝ) + 2) * 1 := by linarith
        _ ≤ ((N.natAbs : ℝ) + 2) * ((N.natAbs : ℝ) + 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((N.natAbs : ℝ) + 2) ^ 2 := by ring
    exact le_trans hN2 hxN'
  have hNexp : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have h1 : ((N.natAbs : ℝ) + 1) ^ (1 / ζ) ≤ L := le_trans (le_max_right _ _) hL_extra
    have h2 : (N.natAbs : ℝ) + 1 ≤ L ^ ζ := by
      have := Real.rpow_le_rpow (by positivity) h1 hζpos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hζpos.ne', Real.rpow_one] at this
    linarith [Real.add_one_le_exp (L ^ ζ)]
  have h5Yexp : 5 * (Y : ℝ) ≤ Real.exp (L ^ ζ) := by
    obtain ⟨a₀, ha₀⟩ := hne
    have hYa₀ : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast (HA.AY_facts hF hB0pos hL1 ha₀).1.1
    have ha₀_exp : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
      HA.AY_le_exp hF hB0pos hL1 ha₀
    have h5e4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have hgap : (2 * (k : ℝ) + 5) * L ^ θ₂ ≤ L ^ ζ :=
      HA.rpow_gap hθζ (by positivity) hL1.le (le_trans (le_max_left _ _) hL_extra)
    have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1.le hθ.le
    have hexp_le : 2 * (k : ℝ) * L ^ θ₂ + 4 ≤ L ^ ζ := by
      have : 2 * (k : ℝ) * L ^ θ₂ + 5 * L ^ θ₂ = (2 * (k : ℝ) + 5) * L ^ θ₂ := by ring
      linarith
    calc 5 * (Y : ℝ) ≤ 5 * Real.exp (2 * (k : ℝ) * L ^ θ₂) := by linarith
      _ ≤ Real.exp 4 * Real.exp (2 * (k : ℝ) * L ^ θ₂) :=
          mul_le_mul_of_nonneg_right h5e4 (Real.exp_nonneg _)
      _ = Real.exp (2 * (k : ℝ) * L ^ θ₂ + 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr hexp_le
  -- Set up the 6-fold sums
  set A := AY x N k lam Y
  set I₁ := Finset.Ioc a b
  set I₂ := Finset.Ioc c₂ d₂
  let W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun a' b' m r n s =>
    ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
      α m * star (α r) * β n * star (β s)
  let PQ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    ∃ q ∈ Finset.Icc 1 (Nat.floor (5 * x)),
      ((m * n : ℕ) : ℤ) - N = (a' : ℤ) * (q : ℤ) ∧
      ((r * s : ℕ) : ℤ) - N = (b' : ℤ) * (q : ℤ)
  let Pprim : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun a' b' m r n s =>
    Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧ Nat.Coprime r n
  -- Rewrite SminPrim over full I₁
  have hSmin_eq : SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0 := by
    unfold SminPrim
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    set I₁r := I₁.filter (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))
    have hrm_zero : ∀ m ∈ I₁, m ∉ I₁r → α m = 0 := by
      intro m hm hmr
      apply hCo.2.2.1 m
      intro hcond
      apply hmr
      exact Finset.mem_filter.mpr ⟨hm, hcond.2.2⟩
    have hr_sum : ∀ m,
        (∑ r ∈ I₁r, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0) =
        ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0 := by
      intro m
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrr => ?_
      have hαr : α r = 0 := hrm_zero r hr hrr
      refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
      simp [W, hαr]
    calc _ = ∑ m ∈ I₁r, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
              if Pprim a' b' m r n s then
                W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
              else 0 := Finset.sum_congr rfl fun m _ => hr_sum m
      _ = _ := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hmr => ?_
          have hαm : α m = 0 := hrm_zero m hm hmr
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun n _ =>
            Finset.sum_eq_zero fun s _ => ?_
          simp [W, hαm]
  -- Combine QY - QmajY - SminPrim into one 6-fold sum
  have hdiff : ((QY x N k lam η h I₁ I₂ α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h I₁ I₂ α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β =
      ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0)) := by
    rw [QY_expand_shift hY, hSmin_eq]
    unfold QmajY
    rw [KcShiftTII.C2Red.sum6_sub A I₁ I₂, KcShiftTII.C2Red.sum6_sub A I₁ I₂]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [W, PQ]
    split_ifs <;> rfl
  -- Define the three real majorant terms
  let T1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' ∧
        0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
        (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
        (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0
  let T2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if ¬ Nat.Coprime a' b' then
      ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  let T3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun a' b' m r n s =>
    if Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n) then
      η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
    else 0
  have hT1_nonneg : ∀ a' b' m r n s, 0 ≤ T1 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T1]; split_ifs <;> positivity
  have hT2_nonneg : ∀ a' b' m r n s, 0 ≤ T2 a' b' m r n s := fun _ _ _ _ _ _ => by
    dsimp [T2]; split_ifs <;> positivity
  have hT3_nonneg : ∀ a' b' m r n s, 0 ≤ T3 a' b' m r n s := fun a' b' _ _ _ _ => by
    dsimp [T3]
    split_ifs
    · have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
      have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
      positivity
    · exact le_rfl
  -- Helper: norm of W
  have hW_norm_η : ∀ a' b' m r n s,
      ‖W a' b' m r n s‖ ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := (hη.2.2 ((a' : ℝ) / (Y : ℝ))).1
    have hηb := (hη.2.2 ((b' : ℝ) / (Y : ℝ))).1
    have hha := hh a'
    have hhb := hh b'
    simp only [W, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star,
      abs_of_nonneg (mul_nonneg hηa hηb), abs_mul, abs_of_nonneg hηa, abs_of_nonneg hηb]
    have hhh : ‖h a'‖ * ‖h b'‖ ≤ 1 := mul_le_one₀ hha (norm_nonneg _) hhb
    have hrest : 0 ≤ η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
        (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by positivity
    calc η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) * ‖h a'‖ * ‖h b'‖ *
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖
        = (‖h a'‖ * ‖h b'‖) * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := by ring
      _ ≤ 1 * (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖)) := mul_le_mul_of_nonneg_right hhh hrest
      _ = _ := by ring
  have hW_norm : ∀ a' b' m r n s, ‖W a' b' m r n s‖ ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by
    intro a' b' m r n s
    have hηa := hη.2.2 ((a' : ℝ) / (Y : ℝ))
    have hηb := hη.2.2 ((b' : ℝ) / (Y : ℝ))
    have hηη : η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) ≤ 1 :=
      mul_le_one₀ hηa.2 hηb.1 hηb.2
    have h1 := hW_norm_η a' b' m r n s
    have hrest : 0 ≤ ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ := by positivity
    calc ‖W a' b' m r n s‖
        ≤ (η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ))) *
            (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := by linarith
      _ ≤ 1 * (‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖) := mul_le_mul_of_nonneg_right hηη hrest
      _ = _ := one_mul _
  -- Lem36 facts for this x, lam, Y
  obtain ⟨h36_alg, h36_sum⟩ := hlem36 x hx36 lam M₁ M₂ a b c₂ d₂ α β hD Y hY
  -- Pointwise bound on each 6-tuple
  have hpt : ∀ a' ∈ A, ∀ b' ∈ A, ∀ m ∈ I₁, ∀ r ∈ I₁, ∀ n ∈ I₂, ∀ s ∈ I₂,
      ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
        W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
        (if Pprim a' b' m r n s then
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
        else 0)‖ ≤
      T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
    intro a' ha' b' hb' m hm r hr n hn s hs
    have hnonneg : 0 ≤ T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s := by
      linarith [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s, hT3_nonneg a' b' m r n s]
    by_cases hnz : α m ≠ 0 ∧ α r ≠ 0 ∧ β n ≠ 0 ∧ β s ≠ 0
    swap
    · have hW0 : W a' b' m r n s = 0 := by
        simp only [not_and_or, not_not] at hnz
        rcases hnz with h1 | h1 | h1 | h1 <;> simp [W, h1]
      simp [hW0]; exact hnonneg
    obtain ⟨hαm, hαr, hβn, hβs⟩ := hnz
    obtain ⟨⟨ha'Y, ha'4⟩, _, ha'card, _⟩ := HA.AY_facts hF hB0pos hL1 ha'
    obtain ⟨⟨hb'Y, hb'4⟩, _, hb'card, _⟩ := HA.AY_facts hF hB0pos hL1 hb'
    have ha'1 : 1 ≤ a' := le_trans hY ha'Y
    have hb'1 : 1 ≤ b' := le_trans hY hb'Y
    by_cases hcop : Nat.Coprime a' b'
    · -- Coprime case
      have hmn_pos : 0 < ((m * n : ℕ) : ℤ) - N := by
        have hm1 : M₁ < m := lt_of_le_of_lt hR.2.2.2.2.1 (Finset.mem_Ioc.mp hm).1
        have hn1 : M₂ < n := lt_of_le_of_lt hR.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hn).1
        have hmnR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((m * n : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hm1.le) (by exact_mod_cast hn1.le)
            (by positivity) (by positivity)
        have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact le_abs_self _
        have : (N : ℝ) < ((m * n : ℕ) : ℝ) := lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34
          (le_trans hR.2.2.1 hmnR))
        have : (N : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hrs_pos : 0 < ((r * s : ℕ) : ℤ) - N := by
        have hr1 : M₁ < r := lt_of_le_of_lt hR.2.2.2.2.1 (Finset.mem_Ioc.mp hr).1
        have hs1 : M₂ < s := lt_of_le_of_lt hR.2.2.2.2.2.2.1 (Finset.mem_Ioc.mp hs).1
        have hrsR : ((M₁ : ℝ) * (M₂ : ℝ)) ≤ ((r * s : ℕ) : ℝ) := by
          push_cast; exact mul_le_mul (by exact_mod_cast hr1.le) (by exact_mod_cast hs1.le)
            (by positivity) (by positivity)
        have hNR : (N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact le_abs_self _
        have : (N : ℝ) < ((r * s : ℕ) : ℝ) := lt_of_le_of_lt hNR (lt_of_lt_of_le hN_lt_x34
          (le_trans hR.2.2.1 hrsR))
        have : (N : ℤ) < ((r * s : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hmn_le : (((m * n : ℕ) : ℤ) - N : ℝ) ≤ 5 * x := by
        have hm2 : m ≤ 2 * M₁ := le_trans (Finset.mem_Ioc.mp hm).2 hR.2.2.2.2.2.1
        have hn2 : n ≤ 2 * M₂ := le_trans (Finset.mem_Ioc.mp hn).2 hR.2.2.2.2.2.2.2
        have hmn4 : ((m * n : ℕ) : ℝ) ≤ 4 * x := by
          have : m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul hm2 hn2
          have h1 : ((m * n : ℕ) : ℝ) ≤ 4 * ((M₁ : ℝ) * (M₂ : ℝ)) := by
            have : ((m * n : ℕ) : ℝ) ≤ (((2 * M₁) * (2 * M₂) : ℕ) : ℝ) := by exact_mod_cast this
            push_cast at this ⊢; linarith
          linarith [hXle]
        have hNneg : -(N : ℝ) ≤ (N.natAbs : ℝ) := by
          have e : (N.natAbs : ℝ) = |(N : ℝ)| := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [e]; exact neg_le_abs _
        push_cast at hmn4 ⊢; linarith [hN_le_x]
      have hPQ_iff := KcShiftTII.C2Red.coprime_PQ_iff ha'1 hcop hmn_pos hrs_pos hmn_le
      have hab : |(b' : ℤ) - (a' : ℤ)| ≤ 4 * (Y : ℤ) := by
        rw [abs_le]; omega
      have hsplit := arc_split_shift (x := x) (A₀ := A₀) hN hY hψ.2.1
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' hab
      have hsub_eq : (if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
          W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' := by
        have h1 : (if PQ a' b' m r n s then W a' b' m r n s else 0) =
            W a' b' m r n s *
              (if (b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N then 1 else 0) := by
          by_cases hq : PQ a' b' m r n s
          · rw [if_pos hq, if_pos (hPQ_iff.mp hq), mul_one]
          · rw [if_neg hq, if_neg (fun h => hq (hPQ_iff.mpr h)), mul_zero]
        rw [h1, ← hsplit]
        ring
      rw [hsub_eq]
      by_cases hpr : Pprim a' b' m r n s
      · rw [if_pos hpr, sub_self, norm_zero]; exact hnonneg
      · rw [if_neg hpr, sub_zero]
        by_cases hbn : Nat.Coprime b' s ∧ Nat.Coprime a' n
        · -- Subcase 2c: m⊥s ∧ r⊥n fails, so Hmin = 0
          have hnc : ¬ (Nat.Coprime m s ∧ Nat.Coprime r n) :=
            fun h => hpr ⟨hcop, hbn.1, hbn.2, h.1, h.2⟩
          have hm0 : m ≠ 0 := by
            have := (Finset.mem_Ioc.mp hm).1; omega
          have hr0 : r ≠ 0 := by
            have := (Finset.mem_Ioc.mp hr).1; omega
          have hb1 : 1 < b' := by
            by_contra hle1
            have hb_eq1 : b' = 1 := by omega
            rw [hb_eq1, Nat.primeFactors_one, Finset.card_empty] at hb'card
            omega
          have hm_rough : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) := by
            by_contra hc
            exact hαm (hCo.2.2.1 m (fun h => hc h.2.2))
          have hr_rough : r = 1 ∨ Real.exp (L ^ ζ) < (r.minFac : ℝ) := by
            by_contra hc
            exact hαr (hCo.2.2.1 r (fun h => hc h.2.2))
          have hzero : b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n :=
            (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).2
          have hHmin0 := KcShiftTII.C2Red.Hmin_eq_zero_of_noncop_ms_rn (A₀ := A₀) hN hY hψ hm0 hr0 hb1
            hm_rough hr_rough hzero hbn.1 hNexp h5Yexp hnc
          rw [hHmin0, mul_zero, norm_zero]
          exact hnonneg
        · -- Subcase 2b: gcd(b',s) > 1 or gcd(a',n) > 1
          have hgt : 1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n := by
            have hgb0 : 0 < Nat.gcd b' s := Nat.gcd_pos_of_pos_left s (by omega)
            have hga0 : 0 < Nat.gcd a' n := Nat.gcd_pos_of_pos_left n (by omega)
            by_cases h1 : Nat.Coprime b' s
            · right
              have h2 : Nat.gcd a' n ≠ 1 := fun h => hbn ⟨h1, h⟩
              omega
            · left
              have h2 : Nat.gcd b' s ≠ 1 := h1
              omega
          have hne_t : (b' : ℤ) * m * n - (a' : ℤ) * r * s ≠ ((b' : ℤ) - (a' : ℤ)) * N := by
            intro heq
            have h1 := (h36_alg a' ha' b' hb' hcop m hm r hr n hn s hs hαm hαr hβn hβs).1 heq
            rcases hgt with h | h <;> omega
          rw [if_neg hne_t] at hsplit
          have hHmin_eq : Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' =
              - Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' :=
            eq_neg_of_add_eq_zero_right hsplit
          rw [hHmin_eq, norm_mul, norm_neg]
          have hle3 : ‖W a' b' m r n s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤
              T3 a' b' m r n s := by
            dsimp [T3]
            rw [if_pos ⟨hcop, hgt⟩]
            exact mul_le_mul_of_nonneg_right (hW_norm_η a' b' m r n s) (norm_nonneg _)
          linarith [hT1_nonneg a' b' m r n s, hT2_nonneg a' b' m r n s]
    · -- Non-coprime case
      have hpr_false : ¬ Pprim a' b' m r n s := fun h => hcop h.1
      rw [if_neg hpr_false, sub_zero]
      have htri := norm_sub_le (if PQ a' b' m r n s then W a' b' m r n s else 0)
        (W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b')
      have h1 : ‖if PQ a' b' m r n s then W a' b' m r n s else 0‖ ≤ T1 a' b' m r n s := by
        by_cases hq : PQ a' b' m r n s
        · rw [if_pos hq]
          obtain ⟨q, hqI, h1q, h2q⟩ := hq
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
          have ha0Z : (a' : ℤ) ≠ 0 := by exact_mod_cast (by omega : a' ≠ 0)
          have hb0Z : (b' : ℤ) ≠ 0 := by exact_mod_cast (by omega : b' ≠ 0)
          have hpos : 0 < ((m * n : ℕ) : ℤ) - N := by
            rw [h1q]; positivity
          have hda : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := ⟨q, h1q⟩
          have hdb : (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N := ⟨q, h2q⟩
          have hdiv : (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) =
              (((r * s : ℕ) : ℤ) - N) / (b' : ℤ) := by
            rw [h1q, h2q, Int.mul_ediv_cancel_left _ ha0Z, Int.mul_ediv_cancel_left _ hb0Z]
          dsimp [T1]
          rw [if_pos ⟨hcop, hpos, hda, hdb, hdiv⟩]
          exact hW_norm a' b' m r n s
        · rw [if_neg hq, norm_zero]
          exact hT1_nonneg a' b' m r n s
      have h2 : ‖W a' b' m r n s *
          Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ ≤ T2 a' b' m r n s := by
        dsimp [T2]
        rw [if_pos hcop, norm_mul]
        exact mul_le_mul_of_nonneg_right (hW_norm a' b' m r n s) (norm_nonneg _)
      linarith [hT3_nonneg a' b' m r n s]
  -- Bound the three 6-fold sums
  have hS1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T1 a' b' m r n s) ≤
      C32 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T1 a' b' m r n s) =
        ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
          QpairAbs N I₁ I₂ α β a' b' := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      unfold QpairAbs
      by_cases hcop : Nat.Coprime a' b'
      · rw [if_neg (not_not.mpr hcop)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        dsimp [T1]; rw [if_neg (fun h => h.1 hcop)]
      · rw [if_pos hcop]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        dsimp [T1]
        by_cases hc : 0 < ((m * n : ℕ) : ℤ) - N ∧ (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
            (b' : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
            (((m * n : ℕ) : ℤ) - N) / (a' : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b' : ℤ)
        · rw [if_pos ⟨hcop, hc⟩]; push_cast at hc; rw [if_pos hc]
        · rw [if_neg (fun h => hc h.2)]; push_cast at hc; rw [if_neg hc]
    rw [heq]
    exact hlem32 x hx32 lam M₁ M₂ a b c₂ d₂ α β hD Y hY hne
  have hS2 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T2 a' b' m r n s) ≤
      7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        L ^ (-E) := by
    set Mp : ℝ := 224 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀) with hMp
    have hMp0 : 0 ≤ Mp := by positivity
    have h1 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T2 a' b' m r n s) =
        ∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
          ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
            ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
              ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖ := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b' _ => ?_
      by_cases hcop : Nat.Coprime a' b'
      · rw [if_neg (not_not.mpr hcop)]
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r _ =>
          Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun s _ => ?_
        dsimp [T2]; rw [if_neg (not_not.mpr hcop)]
      · rw [if_pos hcop]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
        dsimp [T2]; rw [if_pos hcop]
    rw [h1]
    have h2 : (∑ a' ∈ A, ∑ b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'),
        ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
            ‖Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖) ≤
        Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
      calc _ ≤ ∑ a' ∈ A, ∑ _b' ∈ A.filter (fun b' => ¬ Nat.Coprime a' b'), Mp := by
            refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
            have hb'A : b' ∈ A := (Finset.mem_filter.mp hb').1
            have ha'facts := (HA.AY_facts hF hB0pos hL1 ha').1
            exact KcShiftTII.C2Red.noncop_Qmaj_pair_le hψ hN hY hL1.le hA₀ hC35 (le_trans hY ha'facts.1) ha'facts.2
              (fun t => hlem35 x hx35 lam M₁ M₂ a b c₂ d₂ α β hD Y hY a' ha' b' hb'A t)
        _ = Mp * ∑ a' ∈ A, ((A.filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0pos.le
    have hcount := HA.noncop_pairs_le A Y (L ^ B₀) hQ1
      (fun a' ha' => by
        have := (HA.AY_facts hF hB0pos hL1 ha').1
        exact ⟨le_trans hY this.1, this.2⟩)
      (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
    have hLexp : L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀ ≤ L ^ (-E) := by
      rw [← Real.rpow_sub hLpos]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) :=
          le_trans h2 (mul_le_mul_of_nonneg_left hcount hMp0)
      _ = 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            (L ^ (4 * C + 3 + 3 * A₀) / L ^ B₀) := by
          rw [hMp]; field_simp [hYpos.ne']; ring
      _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ 7168 * C35 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = 7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  have hS3 : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      T3 a' b' m r n s) ≤
      C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have heq : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        T3 a' b' m r n s) =
        QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
          (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) := by
      unfold QmajAbsSel
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ =>
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun s _ => ?_
      dsimp [T3]
      by_cases hc : Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)
      · rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, if_neg hc]
    rw [heq]
    have hLexp : L ^ (4 * C + 3 + 3 * A₀ - B₀) ≤ L ^ (-E) :=
      Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
    calc QmajAbsSel x N k lam η ψ A₀ I₁ I₂ α β Y
          (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n))
        ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (4 * C + 3 + 3 * A₀ - B₀) := h36_sum
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
          mul_le_mul_of_nonneg_left hLexp (by positivity)
      _ ≤ C36 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
          le_mul_of_one_le_right (by positivity) hV2
      _ = C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (-E) := by ring
  -- Final assembly
  rw [hdiff]
  have hsum_add : (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
      (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s)) =
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
      (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) := by
    simp only [Finset.sum_add_distrib]
  calc ‖∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
        ((if PQ a' b' m r n s then W a' b' m r n s else 0) -
          W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
          (if Pprim a' b' m r n s then
            W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
          else 0))‖
      ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          ‖(if PQ a' b' m r n s then W a' b' m r n s else 0) -
            W a' b' m r n s * Hmaj x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b' -
            (if Pprim a' b' m r n s then
              W a' b' m r n s * Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
            else 0)‖ := KcShiftTII.C2Red.norm_sum6_le A I₁ I₂ _
    _ ≤ ∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
          (T1 a' b' m r n s + T2 a' b' m r n s + T3 a' b' m r n s) :=
        Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr =>
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun s hs =>
          hpt a' ha' b' hb' m hm r hr n hn s hs
    _ = (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T1 a' b' m r n s) +
        (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T2 a' b' m r n s) +
        (∑ a' ∈ A, ∑ b' ∈ A, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂, T3 a' b' m r n s) :=
        hsum_add
    _ ≤ C32 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
        7168 * C35 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) +
        C36 * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) := by linarith
    _ = (C32 + (7168 * C35 + C36) * (576 : ℝ) ^ k) * Vmass x N k lam ^ 2 *
          ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring

end

end KcShiftTII.C2Red

namespace KcShiftTII.C2Red

section

open Finset Classical
open scoped BigOperators

private lemma paramHyp_factsAllZeta {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHypAllZeta θ₂ ζ ι ϱ δ C E ζβ k) :
    MinorParamHyp θ₂ ζ ι ϱ ∧
    0 < Fpar C E ζ ζβ ∧
    Fpar C E ζ ζβ < tpar C E ζ ζβ ι ϱ k ∧
    tpar C E ζ ζβ ι ϱ k + 1 ≤ A0par C E ζ ζβ ι ϱ k ∧
    0 < A0par C E ζ ζβ ι ϱ k ∧
    ι * (k : ℝ) > 2 * tpar C E ζ ζβ ι ϱ k + ϱ ∧
    12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k ∧
    10 * (2 * (k : ℝ) + 3 * A0par C E ζ ζβ ι ϱ k + 1 + tpar C E ζ ζβ ι ϱ k + 2) ≤
      B0par δ C E ζ ζβ ι ϱ k ∧
    2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin_pos : 0 < min 1 ((1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by nlinarith)
  have hFt : Fpar C E ζ ζβ < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar; linarith
  have ht_hi : tpar C E ζ ζβ ι ϱ k ≤
      Fpar C E ζ ζβ + (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by
    unfold tpar; linarith [min_le_right (1 : ℝ) ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ))]
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hB1 : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 10 * (2 * (k : ℝ) + 3 * A0par C E ζ ζβ ι ϱ k + 1 + tpar C E ζ ζβ ι ϱ k + 2) ≤
      B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  refine ⟨⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1⟩, hF, hFt, by unfold A0par; exact le_rfl,
    hA0, by linarith, hB1, hB2, by linarith⟩

private theorem lem93Shift_of_absAllZeta (h93 : Lem93ShiftAbsStmtAllZeta) (hsabs : SabsPrimStmtAllZeta) :
    Lem93ShiftStmtAllZeta := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1, _, _, hC, hE, _, _, hk, _⟩ := hP'
  obtain ⟨_, _, _, _, hA0, _, hB1, _, _⟩ := paramHyp_factsAllZeta hP
  obtain ⟨x₁, hx₁3, h93_app⟩ := h93 θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Cs, hCs, x₂, hx₂3, hsabs_app⟩ := hsabs θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  refine ⟨450 * (k : ℝ) * Cs, by positivity, max x₁ x₂, le_trans hx₁3 (le_max_left _ _), ?_⟩
  intro x hx lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₁3 hx1
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLpos : 0 < L := by linarith
  have h1 := h93_app x hx1 lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
  have h2 := hsabs_app x hx2 lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY hAY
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
  have hexp : Real.exp (-(lam 1)) ≤ L ^ (-(B0par δ C E ζ ζβ ι ϱ k)) :=
    exp_neg_le_rpow_shift hLpos hD.1.1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hB_exp : ι + 1 + (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8) + E ≤ B0par δ C E ζ ζβ ι ϱ k := by
    nlinarith
  have hLpow : L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k)) *
      L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8) ≤ L ^ (-E) := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hSabs0 : 0 ≤ SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β := by
    unfold SabsPrim
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hpref : 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) ≤
      450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k))) := by
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hJpoly (by positivity : 0 ≤ 30 * (k : ℝ)))
      hexp (Real.exp_pos _).le (by positivity)
    linarith
  calc ‖SminPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ DyadicR x ι lam Y,
            ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
              pairTD x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
      ≤ 30 * (k : ℝ) * ((J : ℝ) ^ 2 + (J : ℝ) * (8 * L + 6)) * Real.exp (-(lam 1)) *
          SabsPrim x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β := h1
    _ ≤ (450 * (k : ℝ) * (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k)))) *
          (Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
            L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)) :=
        mul_le_mul hpref h2 hSabs0 (by positivity)
    _ = 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          (L ^ (ι + 1) * L ^ (-(B0par δ C E ζ ζβ ι ϱ k)) *
            L ^ (4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 8)) := by ring
    _ ≤ 450 * (k : ℝ) * Cs * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
          L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLpow (by positivity)

set_option maxHeartbeats 2000000 in
private theorem prop34h_of_lem93AllZeta
    (hexc : ExciseShiftStmtAllZeta)
    (h93 : Lem93ShiftStmtAllZeta)
    (hsd : SDSumStmt)
    (hbad : MinBadShiftStmtAllZeta)
    (htr : MinTransferShiftStmtAllZeta)
    (hctr : MinContrShiftStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hStmtAllZeta := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  have hP' := hP
  obtain ⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1, hδ0, hδ2, hC, hE, hζβ, hF0, hk, hιk⟩ := hP'
  obtain ⟨hMP, _, hFt, hA0_le, hA0_pos, hιk_t, _, hB_ctr, hB2⟩ := paramHyp_factsAllZeta hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA0def
  set B₀ := B0par δ C E ζ ζβ ι ϱ k with hB0def
  set F := Fpar C E ζ ζβ with hFdef
  set t := tpar C E ζ ζβ ι ϱ k with htdef
  set E₀ := (F + t) / 2 with hE0def
  have hE0_pos : 0 < E₀ := by linarith
  have hE0_lt : E₀ < t := by linarith
  have hF_le_E0 : F ≤ E₀ := by linarith
  have hB0_pos : 0 < B₀ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hθι1 : θ₂ + ι < 1 := by linarith
  -- Obtain constants and thresholds from each block
  obtain ⟨Cexc, hCexc, x_exc, hx_exc3, hexc_app⟩ :=
    hexc θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨C93, hC93, x_93, hx_933, h93_app⟩ :=
    h93 θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Csd, hCsd, x_sd, hx_sd3, hsd_app⟩ :=
    hsd θ₂ ι ϱ B₀ k hθ0 hθ2 hι hθιϱ hϱ1 hB2 hk N hN
  obtain ⟨Cbad, hCbad, x_bad, hx_bad3, hbad_app⟩ :=
    hbad θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Ctr, hCtr, x_tr, hx_tr3, htr_app⟩ :=
    htr θ₂ ζ ι ϱ δ C E ζβ k hP η ψ hη hψ N hN
  obtain ⟨Cctr, hCctr, x_ctr, hx_ctr3, hctr_app⟩ :=
    hctr θ₂ ζ ι ϱ hMP E₀ t A₀ k hE0_pos hE0_lt hA0_le hk hιk_t η ψ hη hψ δ hδ0 hδ2 N hN
  -- Auxiliary large-L threshold
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      2 ≤ L ∧
      (N.natAbs : ℝ) + 1 ≤ L ∧
      3 * L ^ θ₂ ≤ L ^ ζ ∧
      (26 / δ) * L ^ ζ ≤ L ^ (1 : ℝ) ∧
      2 ≤ L ^ θ₂ ∧
      13 * (k : ℝ) * L ^ (θ₂ + ι) ≤ L ^ (1 : ℝ) ∧
      ((N.natAbs : ℝ) + 1) ≤ L ^ ζ := by
    refine ((((((Filter.eventually_ge_atTop (2 : ℝ)).and
      (Filter.eventually_ge_atTop ((N.natAbs : ℝ) + 1))).and
      (ev_rpow' 3 θ₂ ζ hθζ)).and
      (ev_rpow' (26 / δ) ζ 1 hζ1)).and
      ((tendsto_rpow_atTop hθ0).eventually_ge_atTop 2)).and
      (ev_rpow' (13 * (k : ℝ)) (θ₂ + ι) 1 hθι1)).and
      ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ζ)).eventually_ge_atTop ((N.natAbs : ℝ) + 1))
      |>.mono fun L h => ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        h.1.1.2, h.1.2, h.2⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  set Mtr : ℝ := Ctr * (Cctr + 1) with hMtrdef
  set K4 : ℝ := 9 * (2 ^ 23 * 2 * Real.exp (9 * (k : ℝ)) * (Mtr + 1) * Real.exp (2 / ϱ)) with hK4def
  set Ctot : ℝ := Cexc + C93 + Cbad + K4 * Csd with hCtotdef
  have hCtot_pos : 0 < Ctot := by positivity
  set x₀ : ℝ := max (max (max x_exc x_93) (max x_sd x_bad))
    (max (max x_tr x_ctr) (max 3 (Real.exp L₀))) with hx0def
  have hx0_3 : 3 ≤ x₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨Ctot, hCtot_pos, x₀, hx0_3, fun x hx => ?_⟩
  have hxx_exc : x_exc ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_93 : x_93 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hxx_sd : x_sd ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_bad : x_bad ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hx
  have hxx_tr : x_tr ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hxx_ctr : x_ctr ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans hx0_3 hx
  have hxpos : 0 < x := by linarith
  have hLge : L₀ ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  obtain ⟨hL2, hNL, h3θζ, h26δ, h2θ, h13k, hNζ⟩ := hL₀ _ hLge
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by linarith
  have hLpos : 0 < L := by linarith
  rw [Real.rpow_one] at h26δ h13k
  have h26 : 26 * L ^ ζ ≤ δ * L := by
    have := mul_le_mul_of_nonneg_left h26δ hδ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ0.ne'] at this
  have h2θζ : 2 * L ^ θ₂ < L ^ ζ := by
    have : 0 < L ^ θ₂ := Real.rpow_pos_of_pos hLpos _
    linarith
  have hkL2 : 2 ≤ (k : ℝ) * L ^ θ₂ := by
    have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  intro lam M₁ M₂ a b c₂ d₂ α β hD h hh Y hY1 hAY
  obtain ⟨hFam, hRng, hCo⟩ := hD
  obtain ⟨hM₁lo, hM₂lo, hX34, hX1, hMa, hb, hMc, hd⟩ := id hRng
  obtain ⟨hα, hβ, _, hβsupp⟩ := id hCo
  have hx1 : 1 ≤ x := by linarith
  have hxδ1 : 1 ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast (hxδ1.trans hM₁lo)
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast (hxδ1.trans hM₂lo)
  set V := Vmass x N k lam with hVdef
  set J := Jpar x ι with hJdef
  set R := Rpar x ϱ with hRdef
  set Dy := DyadicR x ι lam Y with hDydef
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hL1.le hι.le)
  have hJle : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le _)
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hκ0 : 0 ≤ kappaJ x N k lam J := by
    unfold kappaJ; exact div_nonneg (by positivity) (pow_nonneg (HA.Vmass_nonneg x N k lam) _)
  -- Dyadic scale bounds
  obtain ⟨hlog4Y, hDy_card, h2R_θι⟩ :=
    dyadic_log_bounds hFam hB0_pos hL1 hθ0 hι hθιϱ hk hY1 hAY hkL2 h13k
  have h2R_ϱ : L ^ ϱ ≤ 2 * (R : ℝ) := two_Rpar_ge x ϱ hϱ0.le hL1.le
  have hDy_MR : ∀ r ∈ Dy, MinorRanges x δ N k lam J M₁ M₂ Y (2 ^ r) := by
    intro r hr
    obtain ⟨hr_rng, hr_lo⟩ := Finset.mem_filter.mp hr
    have hr_le : r ≤ Nat.log 2 ((4 * Y) ^ (2 * J)) :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_rng)
    refine ⟨hM₁lo, hM₂lo, hX34, hX1, hY1, hAY, Nat.one_le_two_pow, hr_lo, ?_⟩
    exact (Nat.pow_le_pow_right (by norm_num) hr_le).trans
      (Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega : 4 * Y ≠ 0)))
  -- Piece 1: Excision
  have hP1 : ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β‖ ≤
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    hexc_app x hxx_exc lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  -- Piece 2: Lemma 9.3
  have hP2 : ‖SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) :=
    h93_app x hxx_93 lam M₁ M₂ a b c₂ d₂ α β ⟨hFam, hRng, hCo⟩ h hh Y hY1 hAY
  -- Piece 3: Bad-state removal
  have hαstar : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have hP3 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ ≤
          Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
      intro r hr
      have hbd := hbad_app x hxx_bad lam hFam M₁ M₂ a b c₂ d₂ Y (2 ^ r) (hDy_MR r hr)
        hMa hb hMc hd (fun m => star (α m)) β hαstar hβ h hh
      have hDpos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
      have hscal : 0 ≤ V ^ 2 / ((2 ^ r : ℕ) : ℝ) := div_nonneg (sq_nonneg V) hDpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscal]
      calc (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              ‖pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
                pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
          ≤ (V ^ 2 / ((2 ^ r : ℕ) : ℝ)) *
              (Cbad * ((2 ^ r : ℕ) : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1))) :=
            mul_le_mul_of_nonneg_left hbd hscal
        _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) := by
            field_simp [hDpos.ne']
    have hLE : L * L ^ (-(E + 1)) = L ^ (-E) := by
      have e : L * L ^ (-(E + 1)) = L ^ (1 : ℝ) * L ^ (-(E + 1)) := by rw [Real.rpow_one]
      rw [e, ← Real.rpow_add hLpos]
      congr 1; ring
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
              pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Dy, Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1)) :=
          Finset.sum_le_sum hper
      _ = (Dy.card : ℝ) * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-(E + 1))) :=
          mul_le_mul_of_nonneg_right hDy_card (by positivity)
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (L * L ^ (-(E + 1))) := by ring
      _ = Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by rw [hLE]
  -- Piece 4: Spectral reduction + Transfer + Contraction + SDSum
  have hFam_ctr : Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hB_ctr (Real.log_nonneg hL1.le)) hFam.1,
      hFam.2.1, hFam.2.2⟩
  have hNlam : (N.natAbs : ℝ) < Real.exp (lam 1) := by
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
    have h1 : Real.log L ≤ lam 1 := by nlinarith [hFam.1]
    have h2 : L ≤ Real.exp (lam 1) := by
      calc L = Real.exp (Real.log L) := (Real.exp_log hLpos).symm
        _ ≤ Real.exp (lam 1) := Real.exp_le_exp.mpr h1
    linarith
  have hNz : (N.natAbs : ℝ) < Real.exp (L ^ ζ) := by
    have := Real.add_one_le_exp (L ^ ζ)
    linarith
  -- Rough counts for Im and In
  have hIm_bd : ((((Finset.Ioc a b).filter
      (fun m => m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ))).card : ℕ) : ℝ) ≤
      3 * (M₁ : ℝ) * L ^ (-ζ) :=
    rough_card_le_three hxpos hL1.le (by linarith) hM₁lo hMa hb h26
  have hIn_bd : ((((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℕ) : ℝ) ≤
      3 * (M₂ : ℝ) * L ^ (-ζβ) := by
    rcases hζβ with h0 | h0
    · rw [h0, neg_zero, Real.rpow_zero, mul_one]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆ Finset.Ioc c₂ d₂ :=
        Finset.filter_subset _ _
      have hc1 : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((Finset.Ioc c₂ d₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hc2 : ((Finset.Ioc c₂ d₂).card : ℝ) ≤ (M₂ : ℝ) := by
        rw [Nat.card_Ioc]
        have : d₂ - c₂ ≤ M₂ := by omega
        exact_mod_cast this
      linarith
    · rw [h0]
      have hsub : (Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0) ⊆
          (Finset.Ioc c₂ d₂).filter (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ)) := by
        intro n hn
        obtain ⟨hnI, hne⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
        by_contra hnr
        apply hne
        apply hβsupp n
        rintro ⟨_, _, _, h1 | h2⟩
        · rw [h0] at h1; linarith
        · exact hnr h2
      have hle : (((Finset.Ioc c₂ d₂).filter (fun n => β n ≠ 0)).card : ℝ) ≤
          ((((Finset.Ioc c₂ d₂).filter
            (fun n => n = 1 ∨ Real.exp (L ^ ζ) < (n.minFac : ℝ))).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hle.trans (rough_card_le_three hxpos hL1.le (by linarith) hM₂lo hMc hd h26)
  have hP4 : ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    have hper : ∀ r ∈ Dy,
        ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
          K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
      intro r hr
      set D : ℕ := 2 ^ r with hDdef
      have hMR := hDy_MR r hr
      have hD1 : 1 ≤ D := Nat.one_le_two_pow
      have hDhi : D ≤ (4 * Y) ^ (2 * J) := hMR.2.2.2.2.2.2.2.2
      -- Apply pairA_le
      set f := fD x ζ a b c₂ d₂ (fun m => star (α m)) β
      have hf_bd : ∀ u, ‖f u‖ ≤ L ^ (2 * C) := by
        intro u
        simp only [f, fD]
        split_ifs
        · rw [norm_mul, norm_star]
          calc ‖α (u.1.1 / u.2)‖ * ‖β u.1.2‖ ≤ L ^ C * L ^ C :=
                mul_le_mul (hα _) (hβ _) (norm_nonneg _) (by positivity)
            _ = L ^ (2 * C) := by rw [← Real.rpow_add hLpos]; congr 1; ring
        · rw [norm_zero]; positivity
      have huniq : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          ∀ u' ∈ stateSet x N k lam J D Y M₁ M₂ g, u'.1 = u.1 → u' = u :=
        fun g u hu hf u' hu' hpos =>
          state_unique_of_fD_ne_zero hFam hB0_pos hL1 h2θζ hu hf hu' hpos
      have hpair := pairA_le (x := x) (N := N) (k := k) (lam := lam) (η := η) (ψ := ψ)
        (A₀ := A₀) (h := h) (J := J) (R := R) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂)
        h51 h52 f (L ^ (2 * C)) hκ0 (by positivity) hf_bd hψ hD1 hY1 hM₁1 hR1 hN huniq
      -- Apply normSq_fD_le
      have hcop : ∀ g, ∀ u ∈ stateSet x N k lam J D Y M₁ M₂ g, f u ≠ 0 →
          Nat.Coprime u.1.1 N.natAbs :=
        fun g u hu hf => coprime_first_of_fD_ne_zero hN hFam hB0_pos hL1 hNlam hNz hu hf
      have hnf := normSq_fD_le (x := x) (ζ := ζ) (N := N) (k := k) (lam := lam)
        (J := J) (D := D) (Y := Y) (M₁ := M₁) (M₂ := M₂) (a := a) (b := b) (c₂ := c₂) (d₂ := d₂)
        (α := fun m => star (α m)) (β := β) (A := L ^ C) (B := L ^ C) hN hαstar hβ hcop
      set sD : ℝ := kappaJ x N k lam J * ((CsetD x N k lam J D Y M₁ b).card : ℝ) /
        ((D : ℝ) * (Y : ℝ)) with hsDdef
      have hsD0 : 0 ≤ sD := by positivity
      have hnorm_le : kappaJ x N k lam J *
            ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2 ≤
          9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
        have hLC4 : (L ^ C) ^ 2 * (L ^ C) ^ 2 = L ^ (4 * C) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, ← Real.rpow_add hLpos]
          congr 1; push_cast; ring
        have hLcomb : L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ) = L ^ (4 * C - ζ - ζβ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; ring_nf
        have hnf2 : ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g,
              ‖f u‖ ^ 2 ≤
            L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
              ((CsetD x N k lam J D Y M₁ b).card : ℝ) := by
          refine hnf.trans ?_
          rw [hLC4]
          have h1 := mul_le_mul_of_nonneg_left hIm_bd (show 0 ≤ L ^ (4 * C) by positivity)
          have h2 := mul_le_mul h1 hIn_bd (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
        have hDYpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
        calc kappaJ x N k lam J *
                ∑ g ∈ Finset.range N.natAbs, ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ‖f u‖ ^ 2
            ≤ kappaJ x N k lam J *
                (L ^ (4 * C) * (3 * (M₁ : ℝ) * L ^ (-ζ)) * (3 * (M₂ : ℝ) * L ^ (-ζβ)) *
                  ((CsetD x N k lam J D Y M₁ b).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hnf2 hκ0
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) *
                (L ^ (4 * C) * L ^ (-ζ) * L ^ (-ζβ)) * sD := by
              rw [hsDdef]; field_simp [hDYpos.ne']; ring
          _ = 9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD := by
              rw [hLcomb]
      have h1θ0 : 0 ≤ 1 - 1 / (2 * (R : ℝ)) := by
        have hR1r : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have : 1 / (2 * (R : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hpair' : ‖pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β D‖ ≤
          (9 * ((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) * L ^ (4 * C - ζ - ζβ) * sD) ^
              (1 - 1 / (2 * (R : ℝ))) *
            (2 ^ 23 * (R : ℝ) * ((D * Y : ℕ) : ℝ) * (L ^ (2 * C)) ^ 2 *
              ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂‖) ^ (1 / (2 * (R : ℝ))) := by
        refine hpair.trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow
          (mul_nonneg hκ0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
          hnorm_le h1θ0
      -- Apply MinContr + MinTransfer
      have hW0 : 0 ≤ Wpar R D Y := by unfold Wpar; positivity
      have hWle : Wpar R D Y ≤ Wpar R D Y + 20 := by linarith
      have hMsup_bd : ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ rv ∈ Set.Icc (0 : ℝ) 1,
          ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * F) := by
        intro s hs t₀ ht₀ rv hrv
        have hc : ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ rv‖ ≤
            Cctr * L ^ (-(2 * (R : ℝ)) * E₀) :=
          hctr_app x hxx_ctr lam hFam_ctr M₁ M₂ Y D hMR h hh (Wpar R D Y) hW0 hWle
            s hs t₀ ht₀ rv hrv
        refine hc.trans (mul_le_mul_of_nonneg_left ?_ hCctr.le)
        apply Real.rpow_le_rpow_of_exponent_le hL1.le
        have h2R0 : (0 : ℝ) ≤ 2 * (R : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left hF_le_E0 h2R0
        linarith
      have hTR_bd := htr_app x hxx_tr lam hFam M₁ M₂ Y D hMR h hh
        (Cctr * L ^ (-(2 * (R : ℝ)) * F)) (by positivity) hMsup_bd
      have hTR_bd' : ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂ /
            (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
          Mtr * L ^ (-(2 * (R : ℝ)) * F) := by
        refine hTR_bd.trans_eq ?_
        rw [hMtrdef]; ring
      exact piece4_scale_le (V := V) (κ := kappaJ x N k lam J) (sD := sD) (Mtr := Mtr)
        hL1 (by linarith) hζ1 hζβ hϱ0 hD1 hY1 hM₁1 hM₂1 hJ1 hR1 hk hκ0 hsD0 (by positivity)
        hDhi hJle hlog4Y h2R_θι h2R_ϱ hpair' hTR_bd'
    have hsd_bd := hsd_app x hxx_sd lam hFam Y M₁ b hY1 hAY hM₁1 hb
    calc ‖∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖
        ≤ ∑ r ∈ Dy, ‖((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Dy, K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) :=
          Finset.sum_le_sum hper
      _ = K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) *
            ∑ r ∈ Dy, (kappaJ x N k lam J * ((CsetD x N k lam J (2 ^ r) Y M₁ b).card : ℝ) /
              (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (R : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ K4 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) * Csd :=
          mul_le_mul_of_nonneg_left hsd_bd (by positivity)
      _ = (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by ring
  -- Final 4-way triangle inequality
  have hdecomp :
      ((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
        (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
          QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
          SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
        (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
          ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) := by
    have hsplit :
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
            pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))) +
        (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) =
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linear_combination -hsplit
  rw [hdecomp]
  have htri1 := norm_add_le
    (((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β)
    (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
      ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have htri2 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
        pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)))
  have htri3 := norm_add_le
    ((((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
      QmajY x N k lam η ψ A₀ h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
      SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β) +
      (SminPrim x N k lam η ψ A₀ ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
          pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)) +
      (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
        (pairTD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r) -
          pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))))
    (∑ r ∈ Dy, ((V ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
      pairAD x N k lam η ψ A₀ ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r))
  have hsum_eq :
      Cexc * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      C93 * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      Cbad * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) +
      (K4 * Csd) * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) =
      Ctot * V ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * L ^ (-E) := by
    rw [hCtotdef]; ring
  linarith

private theorem prop34h_assembleAllZeta
    (hexc : ExciseShiftStmtAllZeta)
    (h93 : Lem93ShiftAbsStmtAllZeta)
    (hsabs : SabsPrimStmtAllZeta)
    (hsd : SDSumStmt)
    (hbad : MinBadShiftStmtAllZeta)
    (htr : MinTransferShiftStmtAllZeta)
    (hctr : MinContrShiftStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hStmtAllZeta :=
  prop34h_of_lem93AllZeta hexc (lem93Shift_of_absAllZeta h93 hsabs) hsd hbad htr hctr h51 h52

private theorem prop34h_of_blocks_redAllZeta
    (hexc : ExciseShiftStmtAllZeta)
    (h93 : Lem93ShiftAbsStmtAllZeta)
    (hsabs : SabsPrimStmtAllZeta)
    (hbad : MinBadShiftStmtAllZeta)
    (htr : MinTransferShiftStmtAllZeta)
    (hctr : MinContrShiftStmt)
    (h51 : Lem51Stmt)
    (h52 : Lem52Stmt) :
    Prop34hStmtAllZeta :=
  prop34h_assembleAllZeta hexc h93 hsabs sdSum hbad htr hctr h51 h52

end

end KcShiftTII.C2Red

namespace KcShiftTII.C2Red

section

theorem prop34h_of_section5AllZeta
    (h93 : Lem93ShiftAbsStmtAllZeta) (hsabs : SabsPrimStmtAllZeta)
    (hbad : MinBadShiftStmtAllZeta) (htr : MinTransferShiftStmtAllZeta)
    (hctr : MinContrShiftStmt) (h51 : Lem51Stmt) (h52 : Lem52Stmt) : Prop34hStmtAllZeta :=
  prop34h_of_blocks_redAllZeta excise_shiftAllZeta h93 hsabs hbad htr hctr h51 h52

end

end KcShiftTII.C2Red

namespace KcShiftTII.HA

section

open KcShiftTII Finset

private lemma B0par_ge_twoAllZeta {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ} (hP : ParamHypAllZeta θ₂ ζ ι ϱ δ C E ζβ k) :
    2 ≤ B0par δ C E ζ ζβ ι ϱ k := by
  obtain ⟨_, _, _, _, hι, _, _, _, _, hC, hE, _, hF, hk, hιk⟩ := hP
  have hmin : 0 < min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ)) :=
    lt_min one_pos (by linarith)
  have hA0 : 0 < A0par C E ζ ζβ ι ϱ k := by
    unfold A0par tpar; linarith
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  have h1 : 2 ≤ 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
    nlinarith
  unfold B0par
  exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))

end

end KcShiftTII.HA

namespace KcShiftTII.HA

section

open KcShiftTII Finset

theorem thm23hSigma_assembleAllZeta (hsq : SquareSigmaStmt) (hmaj : Prop33hStmtAllZeta) (hmin : Prop34hStmtAllZeta) :
    Thm23hSigmaStmtAllZeta := by
  intro θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  have hP' := hP
  obtain ⟨hθ, hθ2, hθζ, hζ1, _, _, _, hδ, hδ2, hC, hE, _, _, hk, _⟩ := hP'
  have hB₀ := B0par_ge_twoAllZeta hP
  obtain ⟨x₁, hx₁, hS⟩ := hsq θ₂ ζ δ C ζβ (B0par δ C E ζ ζβ ι ϱ k) k hθ hθ2 hθζ hζ1 hδ hδ2 hC
    hB₀ hk N hN
  obtain ⟨C3, hC3, x₃, _, h3⟩ := hmaj θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0 N hN
  obtain ⟨C4, hC4, x₄, _, h4⟩ := hmin θ₂ ζ ι ϱ δ C E ζβ k hP bump0 cutoff0 isBump_bump0
    isCutoff_cutoff0 N hN
  refine ⟨Real.sqrt 5 * Real.sqrt (C3 + C4), by positivity, max x₁ (max x₃ x₄),
    le_trans hx₁ (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : x₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : x₄ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD hM h hh c hc ς hς hcς
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  set L := Real.log x with hLdef
  set K : ℝ := (C3 + C4) * L ^ (-E) with hK
  have hK0 : 0 ≤ K := by positivity
  have hQ : ∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j := by
    intro j hne
    have hY1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e3 := h3 x hx3 lam M₁ M₂ a b c₂ d₂ α β hD hM h hh (2 ^ j) hY1 hne
    have e4 := h4 x hx4 lam M₁ M₂ a b c₂ d₂ α β hD h hh (2 ^ j) hY1 hne
    set Q := QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j)
    set Qm := QmajY x N k lam bump0 cutoff0 (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b)
      (Finset.Ioc c₂ d₂) α β (2 ^ j)
    have h1 : Q ≤ ‖((Q : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self Q
    have h2 : ‖((Q : ℝ) : ℂ)‖ ≤ ‖((Q : ℝ) : ℂ) - Qm‖ + ‖Qm‖ := by
      have := norm_add_le (((Q : ℝ) : ℂ) - Qm) Qm
      simpa using this
    push_cast at e3 e4
    have : K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j =
        C4 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) +
        C3 * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j * L ^ (-E) := by
      rw [hK]; ring
    rw [this]; linarith
  have hmain := hS x hx1 lam M₁ M₂ a b c₂ d₂ α β hD h hh c hc ς hς hcς K hK0 hQ
  refine le_trans hmain (le_of_eq ?_)
  have hsK : Real.sqrt K = Real.sqrt (C3 + C4) * L ^ (-(E / 2)) := by
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (L ^ (-E)),
      ← Real.rpow_mul hLpos.le]
    congr 2; ring
  rw [hsK]; ring

end

end KcShiftTII.HA

namespace KcShiftTII.F

section

open Finset Complex Classical

set_option maxHeartbeats 8000000 in
theorem perronSigmaAllZeta : PerronSigmaStmtAllZeta := by
  intro hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpar : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by linarith
    have h2 := lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hA₁ : 0 < A1par C E ζ ζβ ι ϱ k := by unfold A1par; linarith
  have hB₀ : 0 < B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    have h0 : 0 < 2 * (k : ℝ) * ι := by positivity
    have h1 : 0 < 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
      linarith
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C₂, hC₂, x₁, hx₁, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ
    (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k + 1) ζ hδ hA₀ (by linarith) (by linarith) hζ1 N hN
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 6) (C + E / 2 + 1) δ θ₂ ζ C₂ (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 6 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx lam hfam M₁ M₂ hR a b ha hb u v huv β hβ hβs c hc ς hς hςc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hB₀L : B0par δ C E ζ ζβ ι ϱ k ≤ B0par δ C E ζ ζβ ι ϱ k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 6 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  -- the endpoints
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  -- the data of the sums
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ Aset x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * ς with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    exact mul_nonneg (by positivity) hς
  -- Step 1: the sum as a sum over triples
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  -- Step 2: Theorem 2.3 at every height
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (Aset x N k lam) ν β c h Vc N t))) ?_
    have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      intro q _ ξ hq t' ht' u' v' hu' hv'
      have key := h22 x hxx₁ M₁ hM₁δ hM₁x (max u' a) (min v' b) (le_max_of_le_left hu')
        (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx q ξ hq t' ht'
      rw [← hLdef] at key
      refine le_trans (le_of_eq (congrArg norm ?_)) (le_trans key ?_)
      · have hset : Finset.Ioc (max u' a) (min v' b) =
            (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
        rw [hset, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ioc] at hm
        dsimp only
        by_cases hab : a < m ∧ m ≤ b
        · rw [if_pos hab, if_pos hab]
          have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
          have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
              I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
          rw [hexp, Complex.cpow_add _ _ hm0]
          simp only [hν]
          ring
        · rw [if_neg hab, if_neg hab]; ring
      · rw [show -(A1par C E ζ ζβ ι ϱ k + 1) = -A1par C E ζ ζβ ι ϱ k + -1 by ring,
          Real.rpow_add hL0, Real.rpow_neg_one]
        have hp : 0 ≤ (M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k) := by positivity
        have hc2 : C₂ * L⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hL0]; exact eC₂
        calc C₂ * (M₁ : ℝ) * (L ^ (-A1par C E ζ ζβ ι ϱ k) * L⁻¹) =
            (C₂ * L⁻¹) * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) := by ring
          _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) :=
            mul_le_mul_of_nonneg_right hc2 hp
          _ = _ := one_mul _
    exact hmain x hxx₀ lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfam, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc ς hς hςc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  -- Step 3: the error of the truncation
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  -- Step 4: the arithmetic
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
        ((Aset x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((Aset x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L * L = L ^ (C + 1 + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / (L * L) := by
    rw [div_eq_div_iff hsTpos.ne' (by positivity), ← hpow1]; ring
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / (2 * L) := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / (L * L)) := by rw [hq]
      _ = X * R / L * (49 / L) := by field_simp
      _ ≤ X * R / L * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / (2 * L) := by field_simp
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1 + 1) = (L ^ C * L * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 + 1 = (C + 1 + 1) + E / 2 by ring, Real.rpow_add hL0,
        Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / (2 * L) := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / (2 * L) := by
          field_simp; ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / (2 * L) := by ring
      _ ≤ X * R / (2 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / (2 * L) + X * R / (2 * L)) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L := by
        have hS0 : 0 ≤ Sbound k lam := by linarith
        have hl0 : (0 : ℝ) ≤ Real.log L := by linarith
        have hiL : (0 : ℝ) ≤ 1 / L := by positivity
        have n1 : 0 ≤ (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by linarith) hC₀.le) hS0) hX0) hR0.le) hiL) hl0
        have n2 : 0 ≤ Sbound k lam * X * R * ς * Real.log L :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS0 hX0) hR0.le) hς) hl0
        have h2 : X * R / (2 * L) + X * R / (2 * L) = X * R * (1 / L) := by field_simp; ring
        have hXR' := mul_le_mul_of_nonneg_right hXR hiL
        have expand : ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * (ς + 1 / L) * Real.log L =
            (Z + 4) * Real.log L * (C₀ * Sbound k lam * X * R * ς) +
            (Z + 4) * C₀ * Sbound k lam * X * R * (1 / L) * Real.log L +
            Sbound k lam * X * R * ς * Real.log L +
            Sbound k lam * X * R * Real.log L * (1 / L) := by ring
        rw [hBdef, expand, h2]
        linarith

end

end KcShiftTII.F
