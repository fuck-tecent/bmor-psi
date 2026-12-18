import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.PrimesAndDiff
import Conjectures.BenGreen.PyjamaPower.RingAlgebra
import Conjectures.BenGreen.PyjamaPower.SamplingCore
import Conjectures.BenGreen.PyjamaPower.SamplingAux

noncomputable section

namespace PyjamaUpper

open scoped BigOperators Classical
open SamplingMod SamplingImpl RingAlg

/-- Korsky Lemma 5.1 (`lem:sample`): finite-grid sampling of rotations in `CycloGauss ℓ`. -/
theorem lem_sample (hLoc : LocalHypType) : SampleHypType := by
  classical
  obtain ⟨C_loc, p₀, hC_loc, _hp₀10, hLocal⟩ := hLoc
  let C_Y_const : ℝ := (p₀ : ℝ) + 4 + (4 * C_loc + 1) ^ 4 * 16 + 2
  obtain ⟨C_Y, hC_Y⟩ := exists_pow_ge_const_mul_pow C_Y_const 4
  refine ⟨C_Y, 30, 25, ?_⟩
  intro ℓ hℓ_prime hℓ12 hℓ_odd hℓ3 ε hε0 hε4 m₀ hm₀2 U hU2
  let d : ℕ := (ℓ - 1) / 2
  have hℓ11 : 11 ≤ ℓ := by omega
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hd_le_ℓ : d ≤ ℓ := by dsimp [d]; omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hinvε_ge4 : (4 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith only [hε4]
  have hlogε_ge1 : (1 : ℝ) ≤ Real.log (1 / ε) := by
    have h1 : Real.log 4 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) hinvε_ge4
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow] at h1; push_cast at h1; linarith only [h1, hlog2_gt]
  have hlogm₀_nn : 0 ≤ Real.log (m₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m₀))
  have hlogU_nn : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU2])
  let L_m : ℝ := (ℓ : ℝ) + Real.log (m₀ : ℝ) + 2
  let L_all : ℝ := (ℓ : ℝ) + Real.log (1 / ε) + Real.log (m₀ : ℝ) + Real.log U + 2
  have hLm_ge2 : (2 : ℝ) ≤ L_m := by dsimp [L_m]; linarith only [hlogm₀_nn, Nat.cast_nonneg (α := ℝ) ℓ]
  have hLall_ge14 : (14 : ℝ) ≤ L_all := by
    dsimp [L_all]
    have : (11 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ11
    linarith only [this, hlogε_ge1, hlogm₀_nn, hlogU_nn]
  have hd_le_L : (d : ℝ) ≤ L_all := by
    have : (d : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hd_le_ℓ
    dsimp [L_all]; linarith only [this, hlogε_ge1, hlogm₀_nn, hlogU_nn]
  have hlm_L : Real.log (m₀ : ℝ) ≤ L_all := by dsimp [L_all]; linarith only [hlogε_ge1, hlogU_nn, Nat.cast_nonneg (α := ℝ) ℓ]
  have hlU_L : Real.log U ≤ L_all := by dsimp [L_all]; linarith only [hlogε_ge1, hlogm₀_nn, Nat.cast_nonneg (α := ℝ) ℓ]
  have hlε_L : Real.log (1 / ε) ≤ L_all := by dsimp [L_all]; linarith only [hlogm₀_nn, hlogU_nn, Nat.cast_nonneg (α := ℝ) ℓ]
  -- Step 1: Choose `Y`
  let Y_thr : ℝ := (2 * C_loc * (Real.log (m₀ : ℝ) / Real.log 2 + 1)) ^ 4
  let Y : ℕ := max (max p₀ (2 * ℓ + 1)) (Nat.ceil Y_thr + 1)
  have hY_gt_2ℓ : 2 * ℓ < Y := by
    have h1 : 2 * ℓ + 1 ≤ max p₀ (2 * ℓ + 1) := le_max_right _ _
    have h2 : max p₀ (2 * ℓ + 1) ≤ Y := le_max_left _ _
    omega
  have hY_ge_max : max p₀ (2 * ℓ + 1) ≤ Y := le_max_left _ _
  have hY_ge_thr : Y_thr ≤ (Y : ℝ) := by
    have h1 : Nat.ceil Y_thr + 1 ≤ Y := le_max_right _ _
    have h2 : Y_thr ≤ (Nat.ceil Y_thr : ℝ) := Nat.le_ceil Y_thr
    have h3 : (Nat.ceil Y_thr : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : Nat.ceil Y_thr ≤ Y)
    exact h2.trans h3
  have hY_bound : (Y : ℝ) ≤ L_m ^ C_Y := by
    have hY_thr_le : Y_thr ≤ (4 * C_loc + 1) ^ 4 * 16 * L_m ^ 4 := by
      have h1 : Real.log (m₀ : ℝ) / Real.log 2 + 1 ≤ 2 * L_m := by
        have hdiv : Real.log (m₀ : ℝ) / Real.log 2 ≤ 2 * Real.log (m₀ : ℝ) := by
          rw [div_le_iff₀ hlog2_pos]
          have hm := mul_le_mul_of_nonneg_left hlog2_gt.le hlogm₀_nn
          linarith only [hm]
        have hLm_ge : Real.log (m₀ : ℝ) + 2 ≤ L_m := by dsimp [L_m]; linarith only [Nat.cast_nonneg (α := ℝ) ℓ]
        linarith only [hdiv, hLm_ge, hlogm₀_nn]
      have h2 : 2 * C_loc * (Real.log (m₀ : ℝ) / Real.log 2 + 1) ≤ (4 * C_loc + 1) * (2 * L_m) :=
        mul_le_mul (by linarith only [hC_loc]) h1 (by positivity) (by linarith only [hC_loc])
      calc Y_thr = (2 * C_loc * (Real.log (m₀ : ℝ) / Real.log 2 + 1)) ^ 4 := rfl
        _ ≤ ((4 * C_loc + 1) * (2 * L_m)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
        _ = (4 * C_loc + 1) ^ 4 * 16 * L_m ^ 4 := by ring
    have hceil_le : (Nat.ceil Y_thr : ℝ) + 1 ≤ Y_thr + 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ Y_thr by positivity)
      linarith only [hc]
    have hLm1 : (1 : ℝ) ≤ L_m ^ 4 := one_le_pow₀ (by linarith only [hLm_ge2])
    have hLm_le4 : L_m ≤ L_m ^ 4 := by
      calc L_m = L_m ^ 1 := (pow_one L_m).symm
        _ ≤ L_m ^ 4 := pow_le_pow_right₀ (by linarith only [hLm_ge2]) (by norm_num)
    have h2ℓ_le : 2 * (ℓ : ℝ) + 1 ≤ 4 * L_m ^ 4 := by
      have hℓ_le : (ℓ : ℝ) ≤ L_m := by dsimp [L_m]; linarith only [hlogm₀_nn]
      linarith only [hℓ_le, hLm_le4, hLm1]
    have hp0_le : (p₀ : ℝ) ≤ (p₀ : ℝ) * L_m ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg p₀) hLm1
    have hY_le_const : (Y : ℝ) ≤ C_Y_const * L_m ^ 4 := by
      have hY_cases : (Y : ℝ) = max (max (p₀ : ℝ) (2 * (ℓ : ℝ) + 1)) ((Nat.ceil Y_thr : ℝ) + 1) := by
        dsimp [Y]; simp only [Nat.cast_max, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hY_cases]
      have h4C_nn : 0 ≤ (4 * C_loc + 1) ^ 4 * 16 * L_m ^ 4 := by positivity
      have hp0_nn : (0 : ℝ) ≤ (p₀ : ℝ) * L_m ^ 4 := by positivity
      have hCY_exp : C_Y_const * L_m ^ 4 = (p₀ : ℝ) * L_m ^ 4 + 4 * L_m ^ 4 +
          (4 * C_loc + 1) ^ 4 * 16 * L_m ^ 4 + 2 * L_m ^ 4 := by dsimp [C_Y_const]; ring
      apply max_le
      · apply max_le
        · linarith only [hp0_le, hLm1, h4C_nn, hCY_exp]
        · linarith only [h2ℓ_le, hp0_nn, h4C_nn, hLm1, hCY_exp]
      · linarith only [hceil_le, hY_thr_le, hp0_nn, hLm1, hCY_exp]
    exact hY_le_const.trans (hC_Y L_m hLm_ge2)
  -- Step 2: Choose odd `Q`
  let Q_ceil : ℕ := Nat.ceil (128 * ((d : ℝ) * U + 1) / (ε / 4))
  let Q : ℕ := 2 * (Q_ceil + 1) + 1
  have hQ_odd : Odd Q := ⟨Q_ceil + 1, rfl⟩
  have : NeZero Q := ⟨Nat.succ_ne_zero _⟩
  have hQ_ge : 128 * ((d : ℝ) * U + 1) / (ε / 4) ≤ (Q : ℝ) := by
    have h1 : 128 * ((d : ℝ) * U + 1) / (ε / 4) ≤ (Q_ceil : ℝ) := Nat.le_ceil _
    have h2 : Q_ceil ≤ Q := by dsimp [Q]; omega
    exact h1.trans (Nat.cast_le.mpr h2)
  -- Step 3: Build finite net of tests
  let step : ℝ := ε / (8 * (d : ℝ))
  have hstep_pos : 0 < step := by positivity
  let K_net : ℕ := Nat.ceil (U / step) + 1
  let GridIdx := Finset.Icc (-(K_net : ℤ)) (K_net : ℤ)
  let gridC (pq : GridIdx × GridIdx) : ℂ :=
    ((pq.1.1 : ℝ) * step : ℝ) + (((pq.2.1 : ℝ) * step : ℝ) : ℂ) * Complex.I
  let ValidMod := {m : ℕ // 1 ≤ m ∧ m ≤ m₀ ∧ ∀ p : ℕ, p.Prime → p ∣ m → Y < p}
  let ValidModFin := {m : Fin (m₀ + 1) // 1 ≤ m.val ∧ ∀ p : ℕ, p.Prime → p ∣ m.val → Y < p}
  let eValidMod : ValidModFin ≃ ValidMod :=
    { toFun := fun m => ⟨m.1.val, m.2.1, Nat.lt_succ_iff.mp m.1.isLt, m.2.2⟩
      invFun := fun m => ⟨⟨m.1, Nat.lt_succ_of_le m.2.2.1⟩, m.2.1, m.2.2.2⟩
      left_inv := fun _ => Subtype.ext (Fin.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have instFinValidMod : Fintype ValidMod := Fintype.ofEquiv ValidModFin eValidMod
  have hValidMod_card : Fintype.card ValidMod ≤ m₀ := by
    rw [Fintype.card_congr eValidMod.symm, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun m : Fin (m₀ + 1) =>
        1 ≤ m.val ∧ ∀ p : ℕ, p.Prime → p ∣ m.val → Y < p) ⊆
        Finset.univ.erase ⟨0, Nat.zero_lt_succ m₀⟩ := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hm ⊢
      refine ⟨fun h => ?_, trivial⟩
      have hm0 : m.val = 0 := congrArg Fin.val h
      omega
    calc _ ≤ (Finset.univ.erase (⟨0, Nat.zero_lt_succ m₀⟩ : Fin (m₀ + 1))).card :=
          Finset.card_le_card h1
      _ = m₀ := by simp
  let isValidΛ (m : ValidMod) (Λ : CycloGaussMod ℓ m.1 →+ ZMod m.1) : Prop :=
    Function.Surjective Λ ∧
    ∀ p : ℕ, p.Prime → p ∣ m.1 → (p % ℓ = 1 ∨ p % ℓ = ℓ - 1) →
      ∀ z : GaussianInt, (p : ℕ) ∣ (Λ (CycloGaussMod.gaussToRMod ℓ m.1 z)).val
  have hFinΛ : ∀ m : ValidMod, Finite (CycloGaussMod ℓ m.1 →+ ZMod m.1) := by
    intro m
    have : NeZero m.1 := ⟨by have := m.2.1; omega⟩
    have : Finite (CycloGaussMod ℓ m.1) := CycloGaussMod.finite_cycloGaussMod ℓ m.1 hℓ3
    exact Finite.of_injective
      (fun Λ : CycloGaussMod ℓ m.1 →+ ZMod m.1 => (Λ : CycloGaussMod ℓ m.1 → ZMod m.1))
      DFunLike.coe_injective
  have instFinΛ : ∀ m : ValidMod, Fintype (CycloGaussMod ℓ m.1 →+ ZMod m.1) :=
    fun m => @Fintype.ofFinite _ (hFinΛ m)
  let ValidΛ (m : ValidMod) := {Λ : CycloGaussMod ℓ m.1 →+ ZMod m.1 // isValidΛ m Λ}
  have instFinValidΛ : ∀ m : ValidMod, Fintype (ValidΛ m) :=
    fun m => @Subtype.fintype _ _ (Classical.decPred _) (instFinΛ m)
  let NetVec := {v : Fin d → GridIdx × GridIdx // ∀ j, ‖gridC (v j)‖ ≤ U}
  have instFinNetVec : Fintype NetVec := @Subtype.fintype _ _ (Classical.decPred _) inferInstance
  let Tests := Σ m : ValidMod, ValidΛ m × NetVec
  have instFinTests : Fintype Tests := @Sigma.instFintype ValidMod (fun m => ValidΛ m × NetVec)
    (fun m => @instFintypeProd _ _ (instFinValidΛ m) instFinNetVec) instFinValidMod
  let N : ℕ := @Fintype.card Tests instFinTests
  let N_eff : ℕ := max N 1
  have hN_le_eff : N ≤ N_eff := le_max_left _ _
  have hNeff_pos : 1 ≤ N_eff := le_max_right _ _
  have hGrid_card : Fintype.card GridIdx = 2 * K_net + 1 := by
    rw [Fintype.card_coe, Int.card_Icc]; omega
  have hN_bound : N ≤ m₀ ^ (2 * d + 1) * (2 * K_net + 1) ^ (2 * d) := by
    have hsigma : N = ∑ m : ValidMod,
        @Fintype.card (ValidΛ m × NetVec) (@instFintypeProd _ _ (instFinValidΛ m) instFinNetVec) := by
      dsimp [N]
      have heq : @Fintype.card Tests instFinTests =
          @Fintype.card (Σ m : ValidMod, ValidΛ m × NetVec)
            (@Sigma.instFintype ValidMod (fun m => ValidΛ m × NetVec)
              (fun m => @instFintypeProd _ _ (instFinValidΛ m) instFinNetVec) instFinValidMod) :=
        congrArg (@Fintype.card Tests) (Subsingleton.elim instFinTests _)
      rw [heq]
      exact @Fintype.card_sigma ValidMod (fun m => ValidΛ m × NetVec) instFinValidMod
        (fun m => @instFintypeProd _ _ (instFinValidΛ m) instFinNetVec)
    rw [hsigma]
    have hNet_card : @Fintype.card NetVec instFinNetVec ≤ (2 * K_net + 1) ^ (2 * d) := by
      have hsub : @Fintype.card NetVec instFinNetVec ≤ Fintype.card (Fin d → GridIdx × GridIdx) :=
        @Fintype.card_le_of_injective NetVec (Fin d → GridIdx × GridIdx) instFinNetVec inferInstance
          Subtype.val Subtype.val_injective
      calc @Fintype.card NetVec instFinNetVec
          ≤ Fintype.card (Fin d → GridIdx × GridIdx) := hsub
        _ = (Fintype.card GridIdx * Fintype.card GridIdx) ^ d := by
            rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
        _ = (2 * K_net + 1) ^ (2 * d) := by
            rw [hGrid_card, ← sq, ← pow_mul, mul_comm 2 d]
    have hΛ_card : ∀ m : ValidMod, @Fintype.card (ValidΛ m) (instFinValidΛ m) ≤ m₀ ^ (2 * d) := by
      intro m
      have : NeZero m.1 := ⟨by have := m.2.1; omega⟩
      have hsub : @Fintype.card (ValidΛ m) (instFinValidΛ m) ≤
          @Fintype.card (CycloGaussMod ℓ m.1 →+ ZMod m.1) (instFinΛ m) :=
        @Fintype.card_le_of_injective (ValidΛ m) (CycloGaussMod ℓ m.1 →+ ZMod m.1)
          (instFinValidΛ m) (instFinΛ m) Subtype.val Subtype.val_injective
      calc @Fintype.card (ValidΛ m) (instFinValidΛ m)
          ≤ @Fintype.card (CycloGaussMod ℓ m.1 →+ ZMod m.1) (instFinΛ m) := hsub
        _ = Nat.card (CycloGaussMod ℓ m.1 →+ ZMod m.1) := (@Nat.card_eq_fintype_card _ (instFinΛ m)).symm
        _ ≤ m.1 ^ (2 * d) := natCard_addMonoidHom_cycloGaussMod_le hℓ3 m.1
        _ ≤ m₀ ^ (2 * d) := Nat.pow_le_pow_left m.2.2.1 _
    calc ∑ m : ValidMod, @Fintype.card (ValidΛ m × NetVec)
            (@instFintypeProd _ _ (instFinValidΛ m) instFinNetVec)
        ≤ ∑ _m : ValidMod, (m₀ ^ (2 * d) * (2 * K_net + 1) ^ (2 * d)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [@Fintype.card_prod _ _ (instFinValidΛ m) instFinNetVec]
          exact Nat.mul_le_mul (hΛ_card m) hNet_card
      _ = @Fintype.card ValidMod instFinValidMod * (m₀ ^ (2 * d) * (2 * K_net + 1) ^ (2 * d)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ m₀ * (m₀ ^ (2 * d) * (2 * K_net + 1) ^ (2 * d)) :=
          Nat.mul_le_mul_right _ hValidMod_card
      _ = m₀ ^ (2 * d + 1) * (2 * K_net + 1) ^ (2 * d) := by
          rw [← mul_assoc, pow_succ']
  have hlogN_le : Real.log (N_eff : ℝ) ≤ 25 * L_all ^ 2 :=
    log_Neff_bound hd_pos hm₀2 hε0 hinvε_ge4 hU2 hLall_ge14 hd_le_L hlm_L hlU_L hlε_L rfl hN_bound rfl
  -- Step 4: Choose `s`, `B`, `T`
  let s : ℕ := Nat.clog 2 (4097 * N_eff * (Nat.ceil (1 / ε) + 1) + 2) + 1
  have ⟨hs1, h2s_ge⟩ := two_pow_s_ge_aux hNeff_pos hε0 (rfl : s = _)
  have hs_le : (s : ℝ) ≤ 100 * L_all ^ 2 :=
    s_bound_aux hNeff_pos hε0 hinvε_ge4 hLall_ge14 hlε_L hlogN_le rfl
  let B : ℕ := 10 * s * d * m₀ + 1
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  let T : ℝ := (10000 / ε) * (s : ℝ) * (d : ℝ) ^ 2 * U * (B : ℝ)
  have ⟨hT_pos, h6dB_le, h12dB_le⟩ :=
    T_bounds_aux hd_pos hs1 hB1 hε0 hinvε_ge4 hU2 (rfl : T = _)
  -- Step 5: First union bound over all `τ : Tests`
  have hbad_single : ∀ τ : Tests,
      ((Finset.univ.filter (RealBadPred hℓ_odd hℓ3 Q B s τ.1.1 T ε τ.2.1.1
        (fun j => gridC (τ.2.2.1 j)))).card : ℝ) <
      (1 / (2 * (N_eff : ℝ))) * (Fintype.card (RealSpace d Q B s) : ℝ) := by
    intro τ
    have : NeZero τ.1.1 := ⟨by have := τ.1.2.1; omega⟩
    have hmp_loc : ∀ p : ℕ, p.Prime → p ∣ τ.1.1 → max p₀ (2 * ℓ + 1) ≤ p := fun p hp hdvd =>
      hY_ge_max.trans (τ.1.2.2.2 p hp hdvd).le
    obtain ⟨Ω_loc, instFinΩ, instNeΩ, X_loc, hX_loc⟩ :=
      hLocal ℓ τ.1.1 hℓ_prime hℓ12 τ.1.2.1 hmp_loc τ.2.1.1 τ.2.1.2.1 τ.2.1.2.2
    have hprod_half := prod_one_sub_ge_half hC_loc τ.1.2.1 τ.1.2.2.1 hm₀2 τ.1.2.2.2 hY_ge_thr
    have hdom_nat : ∀ y : ZMod τ.1.1,
        (1 / 2 : ℝ) *
          (((Finset.univ.filter fun pq : Ω_loc × Ω_loc => X_loc pq.1 - X_loc pq.2 = y).card : ℝ) /
            ((Fintype.card Ω_loc : ℝ) ^ 2)) ≤
        ((Nat.card {g : CycloGaussMod.circleGroup ℓ τ.1.1 // τ.2.1.1 (g.1 : CycloGaussMod ℓ τ.1.1) = y} : ℝ) /
          (Nat.card (CycloGaussMod.circleGroup ℓ τ.1.1) : ℝ)) := by
      intro y
      have hnn : 0 ≤ (((Finset.univ.filter fun pq : Ω_loc × Ω_loc =>
          X_loc pq.1 - X_loc pq.2 = y).card : ℝ) / ((Fintype.card Ω_loc : ℝ) ^ 2)) :=
        div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hprod_half hnn).trans (hX_loc y)
    have h5 : 5 * (2 * d * s) * τ.1.1 ≤ B := by
      dsimp [B]
      have : 5 * (2 * d * s) * τ.1.1 = 10 * s * d * τ.1.1 := by ring
      rw [this]
      have : 10 * s * d * τ.1.1 ≤ 10 * s * d * m₀ := Nat.mul_le_mul_left _ τ.1.2.2.1
      omega
    exact bad_single_test_lt hℓ_odd hℓ3 hQ_odd hB1 hs1 hNeff_pos hε0 hε4 hU2 hT_pos
      hQ_ge h2s_ge h5 h6dB_le h12dB_le τ.2.1.1 (fun j => gridC (τ.2.2.1 j)) τ.2.2.2 X_loc hdom_nat
  have hGood_exists : ∃ ω₀ : RealSpace d Q B s,
      ∀ τ : Tests, ¬ RealBadPred hℓ_odd hℓ3 Q B s τ.1.1 T ε τ.2.1.1
        (fun j => gridC (τ.2.2.1 j)) ω₀ := by
    have : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
    exact union_bound_exists hNeff_pos hN_le_eff
      (fun τ ω => RealBadPred hℓ_odd hℓ3 Q B s τ.1.1 T ε τ.2.1.1 (fun j => gridC (τ.2.2.1 j)) ω)
      hbad_single
  obtain ⟨ω₀, hω₀⟩ := hGood_exists
  let D : ℕ := DOf hℓ_odd hℓ3 Q B s T ω₀
  have hbp0 := fun t => bOf_props hℓ_odd hℓ3 hB1 hT_pos h6dB_le h12dB_le (ω₀.1 t) (ω₀.2 t)
  have hpos0 : ∀ t : Fin s, 0 < normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω₀ t) := fun t => (hbp0 t).2.2.2.1
  have hne0 : ∀ (t : Fin s) (j : Fin d), emb hℓ_odd hℓ3 j (bTuple hℓ_odd hℓ3 Q B s T ω₀ t) ≠ 0 :=
    fun t j => (hbp0 t).1 j
  have hD1 : 1 ≤ D := by
    have : 0 < D := Finset.prod_pos fun t _ => Int.natAbs_pos.mpr (hpos0 t).ne'
    omega
  -- Step 6: Second union bound via `exists_hitting_finset_log`
  have : Nonempty (NonemptySub s) := ⟨⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _⟩⟩
  let TestsCop : Finset Tests := Finset.univ.filter fun τ : Tests => Nat.Coprime τ.1.1 D
  have hprob_sub : ∀ τ ∈ TestsCop,
      (ε / 512) * (Fintype.card (NonemptySub s) : ℝ) ≤
      ((Finset.univ.filter fun I : NonemptySub s =>
        RealHitsPred hℓ_odd hℓ3 Q B s τ.1.1 T ε τ.2.1.1 (fun j => gridC (τ.2.2.1 j)) ω₀ I).card : ℝ) := by
    intro τ hτ
    have hcop : Nat.Coprime τ.1.1 D := (Finset.mem_filter.mp hτ).2
    have hnot := hω₀ τ
    dsimp [RealBadPred] at hnot
    push Not at hnot
    rw [card_nonemptySub]
    exact hnot hcop
  obtain ⟨S_idx, hS_idx_card, hS_idx_hit⟩ :=
    exists_hitting_finset_log TestsCop
      (fun I τ => RealHitsPred hℓ_odd hℓ3 Q B s τ.1.1 T ε τ.2.1.1 (fun j => gridC (τ.2.2.1 j)) ω₀ I)
      (div_pos hε0 (by norm_num) : 0 < ε / 512) (by linarith only [hε4] : ε / 512 ≤ 1) hprob_sub
  let S : Finset (CycloGauss ℓ) := S_idx.image (hOf hℓ_odd hℓ3 Q B s T ω₀)
  -- Step 7: Quantitative bounds on `Real.log D` and `S.card`
  have hD_le : (D : ℝ) ≤ (2 * T) ^ (2 * d * s) := by
    dsimp [D, DOf]
    rw [Nat.cast_prod]
    have hprod : ∀ s_set : Finset (Fin s),
        ∏ t ∈ s_set, ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω₀ t)).natAbs : ℝ) ≤
          ((2 * T) ^ (2 * d)) ^ s_set.card := by
      intro s_set
      induction s_set using Finset.induction_on with
      | empty => simp
      | insert a s_set ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        conv_rhs => rw [pow_succ']
        exact mul_le_mul (hbp0 a).2.2.2.2 ih
          (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          (pow_nonneg (by linarith only [hT_pos] : (0 : ℝ) ≤ 2 * T) (2 * d))
    calc ∏ t : Fin s, ((normZ hℓ3 (bTuple hℓ_odd hℓ3 Q B s T ω₀ t)).natAbs : ℝ)
        ≤ ((2 * T) ^ (2 * d)) ^ (Finset.univ : Finset (Fin s)).card := hprod Finset.univ
      _ = (2 * T) ^ (2 * d * s) := by rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hlogD_le : Real.log (D : ℝ) ≤ L_all ^ 30 :=
    log_D_bound_aux hd_pos hm₀2 hs1 hB1 hD1 hε0 hinvε_ge4 hU2 hLall_ge14
      hd_le_L hlm_L hlU_L hlε_L hs_le rfl rfl hD_le
  have hTC_le : TestsCop.card ≤ N := (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hS_card_le : (S.card : ℝ) ≤ (1 / ε) * L_all ^ 25 :=
    card_S_bound_aux hNeff_pos hN_le_eff hTC_le
      hε0 hinvε_ge4 hLall_ge14 hlogN_le (Finset.card_image_le.trans hS_idx_card)
  -- Step 8: Package result and snap arbitrary `a : Fin d → ℂ` to the net
  refine ⟨Y, D, S, hY_gt_2ℓ, hD1, hY_bound, hlogD_le, hS_card_le, ?_, ?_⟩
  · intro h hh j
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hh
    exact norm_hOf hℓ_odd hℓ3 ω₀ hpos0 hne0 I j
  · intro m hm1 hm0 hmD hmpY Λ hΛ_surj hΛ_van a ha
    have hsnap : ∀ j : Fin d, ∃ pq : GridIdx × GridIdx,
        ‖gridC pq‖ ≤ U ∧ ‖a j - gridC pq‖ ≤ 2 * step := by
      intro j
      obtain ⟨p, q, hwU, hdiff⟩ := exists_disk_net_pt (by linarith only [hU2] : 0 ≤ U) hstep_pos (a j) (ha j)
      exact ⟨(p, q), hwU, hdiff⟩
    let v : Fin d → GridIdx × GridIdx := fun j => (hsnap j).choose
    have hvU : ∀ j, ‖gridC (v j)‖ ≤ U := fun j => (hsnap j).choose_spec.1
    have hvDiff : ∀ j, ‖a j - gridC (v j)‖ ≤ 2 * step := fun j => (hsnap j).choose_spec.2
    let τ : Tests := ⟨⟨m, hm1, hm0, hmpY⟩, ⟨⟨Λ, hΛ_surj, hΛ_van⟩, ⟨v, hvU⟩⟩⟩
    have hτ_mem : τ ∈ TestsCop := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hmD⟩
    obtain ⟨I, hI_mem, hI_hit⟩ := hS_idx_hit τ hτ_mem
    refine ⟨hOf hℓ_odd hℓ3 Q B s T ω₀ I, Finset.mem_image_of_mem _ hI_mem, ?_⟩
    intro r hr_eq
    have hhit_net : distInt ((r : ℝ) / (m : ℝ) +
        (∑ j : Fin d, gridC (v j) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re) ≤ ε / 2 :=
      hI_hit r hr_eq
    have hnet_err : |(∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re -
        (∑ j : Fin d, gridC (v j) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re| ≤ ε / 4 := by
      have hsub : (∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re -
          (∑ j : Fin d, gridC (v j) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re =
          (∑ j : Fin d, (a j - gridC (v j)) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re := by
        rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc |(∑ j : Fin d, (a j - gridC (v j)) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re|
          ≤ ‖∑ j : Fin d, (a j - gridC (v j)) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ∑ j : Fin d, ‖(a j - gridC (v j)) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, 2 * step := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hD_posR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
            rw [norm_mul, norm_div, norm_hOf hℓ_odd hℓ3 ω₀ hpos0 hne0 I j, Complex.norm_natCast,
                div_self hD_posR.ne', mul_one]
            exact hvDiff j
        _ = ε / 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [step]; field_simp [(Nat.cast_pos.mpr hd_pos).ne']; ring
    have hrew : (r : ℝ) / (m : ℝ) +
        (∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re =
        ((r : ℝ) / (m : ℝ) +
          (∑ j : Fin d, gridC (v j) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re) +
        ((∑ j : Fin d, a j * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re -
          (∑ j : Fin d, gridC (v j) * (emb hℓ_odd hℓ3 j (hOf hℓ_odd hℓ3 Q B s T ω₀ I) / (D : ℂ))).re) := by ring
    rw [hrew]
    exact (distInt_add_le_of_abs _ _).trans (by linarith only [hhit_net, hnet_err, hε0])

end PyjamaUpper
