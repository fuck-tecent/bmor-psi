import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2MinorRedPairA

/-! The spectral bound for `pairA` in terms of the trace `T_R` (owner MN2).
Forked from `unique_c_in_fiber_of_rough`, `sum_normSqF_le` and `pairA_D_le_of_TR` of
Conjectures.Goldbach.ChowlaMinorArcDeterminantForm (origin/main 94ecfa98c), with the marks of an
admissible family and the coefficient `star (α m) * β n` in place of `μ(m) β n`. -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcThm26.MinRed

open KcThm26

open Classical in
lemma pairA_D_le_of_energy
    {H k J m_exp M N₀ M₁ M₂ N₁ N₂ Y D : ℕ} {ζ C_β : ℝ} {lam : ℕ → ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k)
    {η : ℝ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet H k lam i) (markSet H k lam j))
    (hlam : 0 < lam 1) (hle : ∀ i : Fin k, lam 1 ≤ lam ((i : ℕ) + 1))
    (hM : 1 ≤ M) (hN₀ : 1 ≤ N₀)

    (hMN : M * N₀ < H) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hz : ∀ i : Fin k, ∀ p ∈ markSet H k lam i,
      (p : ℝ) < Real.exp ((Real.log (H : ℝ)) ^ ζ))
    (hV_pos : 0 < Vmass H k lam)
    {α β : ℕ → ℂ} (hα : ∀ m, ‖α m‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    (hβ : ∀ n, ‖β n‖ ≤ (Real.log (H : ℝ)) ^ (C_β / 2))
    {H_min : ℤ → ℕ → ℕ → ℂ} (hHmin_symm : ∀ t a b, H_min (-t) b a = star (H_min t a b))
    (goodState : ℕ → ℝ → Prop) [∀ c r, Decidable (goodState c r)] (r_fib : ℕ → (ℕ × ℕ) → ℝ) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ζ)
    let R := 2 ^ m_exp
    let P := markSet H k lam
    let V := Vmass H k lam
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p
    let A_Y := AY H k lam Y
    let I_M := (Finset.Ioc M₁ M₂).filter
      (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (g : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (g : ℕ) =>
      (B_D.filter (inFiber g)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
    let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
      let d := Nat.gcd u.2 u'.2
      let b := u.2 / d
      let a := u'.2 / d
      let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
      if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
          H_min (detv / (d : ℤ)) a b
      else 0
    let K_A := fun (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
      if goodState u.2 (r_fib g u.1) ∧ goodState u'.2 (r_fib g u'.1) then K_T u u' else 0
    let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
      if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        star (α (u.1.1 / u.2)) * β u.1.2
      else 0
    let pairA : ℂ :=
      ∑ g ∈ Finset.range H, (κ_J : ℂ) *
        ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
    let A_pow : ℕ → ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun g m =>
      Nat.rec
        (fun u u' => if u = u' then (1 : ℂ) else 0)
        (fun _ prev u u' => ∑ w ∈ S_fiber g, K_A g u w * prev w u')
        m
    let T_R : ℂ :=
      ∑ g ∈ Finset.range H, ∑ v ∈ B_D.filter (inFiber g), (κ_J : ℂ) *
        ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
          ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c),
            A_pow g (2 * R) (v, c) (v, c')
    ‖pairA‖ ≤
      (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2*C_β)) ^ (1/(2*(R:ℝ))) *
        ((∑ g ∈ Finset.range H, κ_J * ∑ u ∈ S_fiber g, ‖f_D u‖^2) ^ (1-1/(2*(R:ℝ))) *
          ‖T_R‖ ^ (1/(2*(R:ℝ)))) := by
  intro L z R P V isProdCard A_Y I_M I_N κ_J B_D inFiber S_fiber
    K_T K_A f_D pairA A_pow T_R
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hL2β_eq : (L ^ C_β) ^ 2 = L ^ (2 * C_β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; push_cast; ring_nf
  have hL2β_nn : 0 ≤ L ^ (2 * C_β) := Real.rpow_nonneg hLpos.le _
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) k) (pow_nonneg hV_pos.le _)
  have hR_ge1 : 1 ≤ R := Nat.one_le_pow m_exp 2 (by norm_num)
  have h2R_pos : (0 : ℝ) < 2 * (R : ℝ) := by positivity
  set θ : ℝ := 1 / (2 * (R : ℝ))
  have hθ_pos : 0 < θ := div_pos zero_lt_one h2R_pos
  have hθ_le1 : θ ≤ 1 := by
    dsimp only [θ]
    rw [div_le_one h2R_pos]
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge1
    linarith
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ_le1]
  have hDY_pos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) := by positivity
  set X : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  -- Helper: sum over S_fiber g = ∑ v ∈ B_D.filter (inFiber g), ∑ c ∈ C_v v
  let C_v := fun (v : ℕ × ℕ) => v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)
  have hsum_Sfiber : ∀ (g : ℕ) (Fg : ((ℕ × ℕ) × ℕ) → ℂ),
      ∑ u ∈ S_fiber g, Fg u = ∑ v ∈ B_D.filter (inFiber g), ∑ c ∈ C_v v, Fg (v, c) := by
    intro g Fg
    dsimp only [S_fiber]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun v _ => Finset.sum_image fun c₁ _ c₂ _ h => congrArg Prod.snd h
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases Finset.mem_image.mp hu1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  -- Unique-c fiber collapsing: f_D (v, c) = f_vec v for all c ∈ C_v v
  let f_vec : ℕ × ℕ → ℂ := fun v =>
    if h : ∃ c ∈ C_v v, (v.1 / c) ∈ I_M ∧ v.2 ∈ I_N then
      star (α (v.1 / h.choose)) * β v.2
    else 0
  have hfD_eq_fvec : ∀ (v : ℕ × ℕ) (c : ℕ), c ∈ C_v v → f_D (v, c) = f_vec v := by
    intro v c hc
    dsimp only [f_D, f_vec]
    split_ifs with h1 h2 h3
    · have hch_mem : h2.choose ∈ C_v v := h2.choose_spec.1
      have hch_IM : v.1 / h2.choose ∈ I_M := h2.choose_spec.2.1
      have hc_eq : c = h2.choose :=
        unique_c_in_fiber_of_rough hk hdisj hlam hle hz
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      rw [hc_eq]
    · exact absurd ⟨c, hc, h1⟩ h2
    · have hch_mem : h3.choose ∈ C_v v := h3.choose_spec.1
      have hch_IM : v.1 / h3.choose ∈ I_M := h3.choose_spec.2.1
      have hch_IN : v.2 ∈ I_N := h3.choose_spec.2.2
      have hc_eq : c = h3.choose :=
        unique_c_in_fiber_of_rough hk hdisj hlam hle hz
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hch_mem).1)
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hc).1)
          (Finset.mem_filter.mp hch_mem).2.2
          (Finset.mem_filter.mp hc).2.2
          (Finset.mem_filter.mp hch_IM).2.1
      exact absurd ⟨hc_eq.symm ▸ hch_IM, hch_IN⟩ h1
    · rfl
  have hfvec_bd : ∀ v, ‖f_vec v‖ ≤ L ^ C_β := by
    intro v
    dsimp only [f_vec]
    split_ifs with h
    · rw [norm_mul, norm_star]
      have h0 := mul_le_mul (hα (v.1 / h.choose)) (hβ v.2) (norm_nonneg _)
        (Real.rpow_nonneg hLpos.le _)
      refine h0.trans (le_of_eq ?_)
      rw [← Real.rpow_add hLpos]; congr 1; ring
    · rw [norm_zero]; exact Real.rpow_nonneg hLpos.le _
  -- Per-fiber Hermitian spectral quantities
  let pair1 : ℕ → ℂ := fun g =>
    (κ_J : ℂ) * ∑ u ∈ S_fiber g, ∑ u' ∈ S_fiber g, star (f_D u) * K_A g u u' * f_D u'
  let normSqF : ℕ → ℝ := fun g => κ_J * ∑ u ∈ S_fiber g, ‖f_D u‖ ^ 2
  let normSqKR : ℕ → ℝ := fun g =>
    κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2
  let T_R_α : ℕ → ℝ := fun g =>
    ∑ v ∈ B_D.filter (inFiber g),
      κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2
  have hKA_herm : ∀ g u u', K_A g u' u = star (K_A g u u') :=
    fun g u u' => KA_herm hD1 hHmin_symm u u'
  -- Step 1: normSqKR g ≤ (1040 * D * Y * L^(2*C_β)) * T_R_α g
  have hnormSqKR_le : ∀ g, normSqKR g ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) * T_R_α g := by
    intro g
    have hF_card : ((B_D.filter (inFiber g)).card : ℝ) ≤ 1040 * (D : ℝ) * (Y : ℝ) := by
      exact_mod_cast fiber_box_card_le (α := g) (by omega : 1 ≤ H) hD1 hY1 hM hN₀ hMN
    have hper_w : ∀ w ∈ S_fiber g,
        ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2 ≤
          (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 := by
      intro w _
      have hrew : ∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u' =
          ∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c) := by
        rw [hsum_Sfiber g]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hfD_eq_fvec v c hc, mul_comm]
      rw [hrew]
      have htri : ‖∑ v ∈ B_D.filter (inFiber g),
            f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ≤
          ∑ v ∈ B_D.filter (inFiber g),
            ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ := by
        calc ‖∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖
            ≤ ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ :=
              norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun v _ => norm_mul _ _
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (B_D.filter (inFiber g))
        (fun v => ‖f_vec v‖) (fun v => ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖)
      have hfsum : ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2 ≤ 1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β) := by
        calc ∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2
            ≤ ∑ _v ∈ B_D.filter (inFiber g), L ^ (2 * C_β) := Finset.sum_le_sum fun v _ => by
              rw [← hL2β_eq]; exact pow_le_pow_left₀ (norm_nonneg _) (hfvec_bd v) 2
          _ = ((B_D.filter (inFiber g)).card : ℝ) * L ^ (2 * C_β) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1040 * (D : ℝ) * (Y : ℝ)) * L ^ (2 * C_β) := mul_le_mul_of_nonneg_right hF_card hL2β_nn
      calc ‖∑ v ∈ B_D.filter (inFiber g), f_vec v * ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2
          ≤ (∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ * ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ (∑ v ∈ B_D.filter (inFiber g), ‖f_vec v‖ ^ 2) *
              (∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2) := hcs
        _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
              ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hfsum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [normSqKR, T_R_α]
    calc κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * f_D u'‖ ^ 2
        ≤ κ_J * ∑ w ∈ S_fiber g, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g), ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w) hκ_nn
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            (κ_J * ∑ w ∈ S_fiber g, ∑ v ∈ B_D.filter (inFiber g),
              ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) *
            ∑ v ∈ B_D.filter (inFiber g),
              κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 := by
          congr 1; rw [Finset.sum_comm, Finset.mul_sum]
  -- Step 2: ((∑ g ∈ range H, T_R_α g : ℝ) : ℂ) = T_R, hence ∑ g, T_R_α g = ‖T_R‖
  have hTR_cast : ((∑ g ∈ Finset.range H, T_R_α g : ℝ) : ℂ) = T_R := by
    dsimp only [T_R_α, T_R]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    let u_v : ((ℕ × ℕ) × ℕ) → ℂ := fun u => if u.1 = v then 1 else 0
    have happly_eq : ∀ w ∈ S_fiber g,
        ∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * u_v u' =
          ∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c) := by
      intro w _
      rw [hsum_Sfiber g]
      have hterm : ∀ v' ∈ B_D.filter (inFiber g),
          (∑ c ∈ C_v v', matPow (S_fiber g) (K_A g) R w (v', c) * u_v (v', c)) =
          if v' = v then ∑ c ∈ C_v v', matPow (S_fiber g) (K_A g) R w (v', c) else 0 := by
        intro v' _
        dsimp only [u_v]
        by_cases h : v' = v
        · simp only [h, ↓reduceIte, mul_one]
        · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
      simp only [hv, ↓reduceIte]
    have hnormSq_eq :
        ((κ_J * ∑ w ∈ S_fiber g, ‖∑ c ∈ C_v v, matPow (S_fiber g) (K_A g) R w (v, c)‖ ^ 2 : ℝ) : ℂ) =
        ((κ_J * ∑ w ∈ S_fiber g, ‖∑ u' ∈ S_fiber g, matPow (S_fiber g) (K_A g) R w u' * u_v u'‖ ^ 2 : ℝ) : ℂ) := by
      congr 2; refine Finset.sum_congr rfl fun w hw => by rw [happly_eq w hw]
    rw [hnormSq_eq, hermitian_normSq_applyK_eq (S_fiber g) (K_A g) (fun u _ u' _ => hKA_herm g u u') κ_J R u_v]
    congr 1
    rw [hsum_Sfiber g]
    have houter : ∀ v₁ ∈ B_D.filter (inFiber g),
        (∑ c ∈ C_v v₁, ∑ u' ∈ S_fiber g, star (u_v (v₁, c)) * matPow (S_fiber g) (K_A g) (2 * R) (v₁, c) u' * u_v u') =
        if v₁ = v then ∑ c ∈ C_v v₁, ∑ c' ∈ C_v v, matPow (S_fiber g) (K_A g) (2 * R) (v₁, c) (v, c') else 0 := by
      intro v₁ _
      by_cases h1 : v₁ = v
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hsum_Sfiber g]
        have hinner : ∀ v₂ ∈ B_D.filter (inFiber g),
            (∑ c' ∈ C_v v₂, star (u_v (v, c)) * matPow (S_fiber g) (K_A g) (2 * R) (v, c) (v₂, c') * u_v (v₂, c')) =
            if v₂ = v then ∑ c' ∈ C_v v₂, matPow (S_fiber g) (K_A g) (2 * R) (v, c) (v₂, c') else 0 := by
          intro v₂ _
          dsimp only [u_v]
          by_cases h2 : v₂ = v
          · simp only [h2, ↓reduceIte, star_one, one_mul, mul_one]
          · simp only [h2, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
        simp only [hv, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun u' _ => ?_
        dsimp only [u_v]; simp only [h1, ↓reduceIte, star_zero, zero_mul]
    rw [Finset.sum_congr rfl houter, Finset.sum_ite_eq' (B_D.filter (inFiber g)) v _]
    simp only [hv, ↓reduceIte]
    have hpow_eq : matPow (S_fiber g) (K_A g) (2 * R) = A_pow g (2 * R) :=
      matPow_eq_natRec (S_fiber g) (K_A g) (2 * R)
    rw [hpow_eq]
  have hTR_nn : ∀ g, 0 ≤ T_R_α g := fun g =>
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hTR_sum_eq : ∑ g ∈ Finset.range H, T_R_α g = ‖T_R‖ := by
    have hnn : 0 ≤ ∑ g ∈ Finset.range H, T_R_α g := Finset.sum_nonneg fun g _ => hTR_nn g
    rw [← hTR_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  -- Step 3: Per-fiber spectral Hölder + cross-fiber Hölder over g ∈ range H
  have hper_α : ∀ g ∈ Finset.range H,
      ‖pair1 g‖ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
        ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := by
    intro g _
    have hsp := hermitian_spectral_holder_pow2 (S_fiber g) (K_A g)
      (fun u _ u' _ => hKA_herm g u u') κ_J hκ_nn f_D m_exp
    have hnormF_nn : 0 ≤ normSqF g := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnormKR_nn : 0 ≤ normSqKR g := mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h1 : (‖pair1 g‖ ^ (2 * R)) ^ θ ≤ (normSqF g ^ (2 * R - 1) * normSqKR g) ^ θ :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) hsp hθ_pos.le
    have hlhs : (‖pair1 g‖ ^ (2 * R)) ^ θ = ‖pair1 g‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : ((2 * R : ℕ) : ℝ) * θ = 1 := by
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp, Real.rpow_one]
    have hfac1 : (normSqF g ^ (2 * R - 1)) ^ θ = (normSqF g) ^ (1 - θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnormF_nn]
      have hexp : ((2 * R - 1 : ℕ) : ℝ) * θ = 1 - θ := by
        have h2R1 : 1 ≤ 2 * R := by omega
        rw [Nat.cast_sub h2R1]
        dsimp only [θ]; push_cast; field_simp [h2R_pos.ne']
      rw [hexp]
    have hfac2 : (normSqKR g) ^ θ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α g) ^ θ := by
      rw [← Real.mul_rpow (by positivity) (hTR_nn g)]
      exact Real.rpow_le_rpow hnormKR_nn (hnormSqKR_le g) hθ_pos.le
    rw [hlhs, Real.mul_rpow (pow_nonneg hnormF_nn _) hnormKR_nn, hfac1] at h1
    calc ‖pair1 g‖ ≤ (normSqF g) ^ (1 - θ) * (normSqKR g) ^ θ := h1
      _ ≤ (normSqF g) ^ (1 - θ) * ((1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * (T_R_α g) ^ θ) :=
          mul_le_mul_of_nonneg_left hfac2 (Real.rpow_nonneg hnormF_nn _)
      _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ * ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := by ring
  have hhold := holder_sum_rpow (Finset.range H) normSqF T_R_α
    (fun g _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (fun g _ => hTR_nn g) hR_ge1
  have hsum_normF_nn : 0 ≤ ∑ g ∈ Finset.range H, normSqF g :=
    Finset.sum_nonneg fun _ _ => mul_nonneg hκ_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hC1_nn : 0 ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ :=
    Real.rpow_nonneg (by positivity) _
  -- Combine everything with exact exponent algebra
  calc ‖pairA‖ ≤ ∑ g ∈ Finset.range H, ‖pair1 g‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ Finset.range H, (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ) := Finset.sum_le_sum hper_α
    _ = (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ∑ g ∈ Finset.range H, (normSqF g) ^ (1 - θ) * (T_R_α g) ^ θ := (Finset.mul_sum _ _ _).symm
    _ ≤ (1040 * (D : ℝ) * (Y : ℝ) * L ^ (2 * C_β)) ^ θ *
          ((∑ g ∈ Finset.range H, normSqF g) ^ (1 - θ) * (∑ g ∈ Finset.range H, T_R_α g) ^ θ) :=
        mul_le_mul_of_nonneg_left hhold hC1_nn
    _ = _ := by rw [hTR_sum_eq]

end KcThm26.MinRed
