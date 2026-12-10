import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.L69
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.Trans

/-! Block (a2): the removal of the bad states (Lemma 5.4) with an explicit mark exponent and
two powers of `L` to spare: `L9_choose1` and `bad_core1` are `KcThm26.BadB.L9_choose` and
`KcThm26.BadB.bad_core` (Minor/Bad/L69.lean) with `12 (2kι + E + 4C + 3A₀ + 1) ≤ B₀` in place of
`12 (2kι + E + 4C + 3A₀ + 3) ≤ B₀` (the proof of the source keeps a factor `L^(-3)` which is
only needed as `L^(-1)`).  Applied with `E + 2` this is the condition of Lemma 5.4 for `E`.
Owner KTa2b. -/

namespace KcThm26.BadB

open KcThm26

open scoped BigOperators

variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}

set_option maxHeartbeats 2000000 in
theorem L9_choose1 {θ₂ ϱ A₀ C E c₀ C_F B₀ : ℝ} {k : ℕ} (hθ₂ : 0 < θ₂) (hι : 0 < ι)
    (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀)
    (hk : 1 ≤ k) (hC : 0 < C) (hE : 0 < E) (hc₀ : 0 < c₀) (hC_F : 0 < C_F)
    (hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 1) ≤ B₀) :
    ∃ H₉ : ℕ, 4 ≤ H₉ ∧ ∀ H : ℕ, H₉ ≤ H →
      let L := Real.log (H : ℝ)
      let J := ⌊L ^ ι⌋₊
      Real.exp 20 ≤ L ∧ 7 / 3 * L ^ θ₂ ≤ L ∧
      ∀ T K : ℝ, B₀ * Real.log L ≤ T → 0 ≤ K → K ≤ 7 / 3 * L ^ θ₂ →
      ∀ Y D : ℕ, 1 ≤ Y → Real.exp T / 4 ≤ (Y : ℝ) → (Y : ℝ) ≤ Real.exp K →
        1 ≤ D → D ≤ (4 * Y) ^ (2 * J) →
        ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ ∧
        ((10 * D * Y : ℕ) : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) ∧
        ∀ (G : ℕ) (V κ : ℝ), (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) → (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 →
          ((1 : ℝ) / 30) ^ k ≤ V → 0 ≤ κ →
          κ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1)) →
          2 * (L ^ C * L ^ C) ^ 2 * PhiB H k J Y D G T K A₀ c₀ C_F V κ ≤ 1 / L ^ E := by
  obtain ⟨Kc, hKdef⟩ : ∃ Kc : ℝ, Kc = 17 * (k : ℝ) + 96 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 4 * C + 3 * A₀ + 2 * (k : ℝ) * ι + E := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (ϱ - ι) / (2 * ι) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; apply div_pos <;> linarith
  have hιs : ι * (1 + s) < ϱ := by
    rw [hsdef, mul_add, mul_one, mul_div_assoc', mul_comm ι (ϱ - ι),
      mul_div_mul_right _ _ hι.ne']
    linarith
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 2 * 177 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * 185400 :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ,
      C₂ = 2 * 177 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (2 * k)) * (18000 + 38880 * C_F) := ⟨_, rfl⟩
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 20 ≤ L ∧ 7 / 3 * L ^ θ₂ ≤ L ^ (1 : ℝ) ∧ 7 / 3 * L ^ θ₂ ≤ L ^ ϱ ∧
      4 * L ^ ι ≤ L ^ ϱ ∧ 14 / 3 * L ^ (ι + θ₂) ≤ L ^ ϱ ∧
      2 ^ (1 + s) / s * L ^ (ι * (1 + s)) ≤ L ^ ϱ ∧ 15 * L ^ ι ≤ L ^ ϱ ∧
      (4 * Kc / c₀) * L ^ ϱ ≤ L ^ (1 : ℝ) ∧ 32 ≤ L ^ ϱ ∧
      C₁ * L ^ (-(1 : ℝ)) ≤ 1 / 2 ∧
      C₂ * (L ^ p * Real.exp (-(c₀ / 4) * L ^ (1 : ℝ))) ≤ 1 / 2 := by
    have e0 := Filter.eventually_ge_atTop (Real.exp 20)
    have e1 := L9_ev_pow (7 / 3) θ₂ 1 (by linarith)
    have e2 := L9_ev_pow (7 / 3) θ₂ ϱ (by linarith)
    have e3 := L9_ev_pow 4 ι ϱ (by linarith)
    have e4 := L9_ev_pow (14 / 3) (ι + θ₂) ϱ (by linarith)
    have e5 := L9_ev_pow (2 ^ (1 + s) / s) (ι * (1 + s)) ϱ hιs
    have e6 := L9_ev_pow 15 ι ϱ (by linarith)
    have e7 := L9_ev_pow (4 * Kc / c₀) ϱ 1 hϱ1
    have e8 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ϱ)).eventually_ge_atTop 32
    have e9 := L9_ev_pow (2 * C₁) (-(1 : ℝ)) 0 (by norm_num)
    have e10 := L9_ev_small C₂ p 1 (c₀ / 4) one_pos (by positivity)
    filter_upwards [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] with L h0 h1 h2 h3 h4 h5 h6
      h7 h8 h9 h10
    rw [Real.rpow_zero] at h9
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, by linarith, h10⟩
  obtain ⟨H₉, hH₉4, hall⟩ := L9_of_eventually hev
  refine ⟨H₉, hH₉4, fun H hH => ?_⟩
  obtain ⟨h20, hθL, hθr, hιr, hιθr, hfacr, h15r, hKcr, hr32, hmain, herr⟩ := hall H hH
  clear hall hev
  rw [Real.rpow_one] at hθL hKcr herr
  have hH4 : 4 ≤ H := hH₉4.trans hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 (by omega)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  dsimp only
  unfold PhiB NBmaxB
  set L := Real.log (H : ℝ) with hLdef
  set J := ⌊L ^ ι⌋₊ with hJdef
  set r := L ^ ϱ with hrdef
  have h20' : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hJι : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι.le
  clear_value L J r
  refine ⟨h20, hθL, ?_⟩
  intro T K hT hK0 hKθ Y D hY1 hYlo hYhi hD1 hDhi
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hB0 : 0 ≤ B₀ := by
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hT0 : 0 ≤ T := le_trans (mul_nonneg hB0 hlogL) hT
  have hr0 : 0 ≤ r := by linarith
  have hKr : K ≤ r := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.2 hY1
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2); nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).2 hexp2
  have hlogY : Real.log Y ≤ K := (Real.log_le_iff_le_exp hYpos).2 hYhi
  have hJK : (J : ℝ) * K ≤ 7 / 3 * L ^ (ι + θ₂) := by
    calc (J : ℝ) * K ≤ L ^ ι * (7 / 3 * L ^ θ₂) := mul_le_mul hJι hKθ hK0 (by positivity)
      _ = 7 / 3 * L ^ (ι + θ₂) := by rw [Real.rpow_add hL0]; ring
  have hlogD : Real.log D ≤ 8 * r := by
    have h1 : (D : ℝ) ≤ (4 * (Y : ℝ)) ^ (2 * J) := by exact_mod_cast hDhi
    have h2 : Real.log D ≤ Real.log ((4 * (Y : ℝ)) ^ (2 * J)) := Real.log_le_log hDpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at h2
    push_cast at h2
    have ha : (J : ℝ) * Real.log 4 ≤ (J : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 hJ0
    have hb : (J : ℝ) * Real.log Y ≤ (J : ℝ) * K := mul_le_mul_of_nonneg_left hlogY hJ0
    nlinarith
  have hDexp : (D : ℝ) ≤ Real.exp (8 * r) := (Real.log_le_iff_le_exp hDpos).1 hlogD
  have hYexp : (Y : ℝ) ≤ Real.exp (2 * r) := hYhi.trans (Real.exp_le_exp.2 (by linarith))
  have hexpr : (32 : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hS : (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp (13 * r) := by
    calc (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) ^ 2 := by
          gcongr
      _ = Real.exp (13 * r) := by
          rw [show (13 : ℝ) * r = r + 8 * r + (2 * r + 2 * r) by ring, Real.exp_add,
            Real.exp_add, Real.exp_add]; ring
  have h10 : (10 : ℝ) * D * Y ≤ Real.exp (11 * r) := by
    calc (10 : ℝ) * D * Y ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) := by gcongr; linarith
      _ = Real.exp (11 * r) := by
          rw [show (11 : ℝ) * r = r + 8 * r + 2 * r by ring, Real.exp_add, Real.exp_add]
  have hHrpow : ∀ x : ℝ, (H : ℝ) ^ x = Real.exp (L * x) := by
    intro x; rw [hLdef]; exact Real.rpow_def_of_pos hHpos x
  have hKc96 : (96 : ℝ) ≤ Kc := by
    rw [hKdef]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hKcL : 4 * Kc * r ≤ L * c₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₀] at hKcr; linarith
  have h96r : 96 * r ≤ Kc * r := mul_le_mul_of_nonneg_right hKc96 hr0
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [hHrpow]
    refine hS.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  · push_cast
    rw [hHrpow]
    refine h10.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  intro G V κ hGlo hGhi hV hκ0 hκ
  set Hc := (H : ℝ) ^ (c₀ / 2) with hHcdef
  have hHc1 : 1 ≤ Hc := by rw [hHcdef]; exact Real.one_le_rpow hH1 (by linarith)
  clear_value Hc
  have hHm : (H : ℝ) ^ (-c₀) * (Hc * Hc) = 1 := by
    rw [hHcdef, ← Real.rpow_add hHpos, ← Real.rpow_add hHpos,
      show -c₀ + (c₀ / 2 + c₀ / 2) = 0 by ring, Real.rpow_zero]
  set E1 := Real.exp (-(1 / 12) * T) with hE1def
  set E2 := Real.exp (-(c₀ / 4) * L) with hE2def
  have hE1pos : 0 < E1 := by rw [hE1def]; exact Real.exp_pos _
  have hE2pos : 0 < E2 := by rw [hE2def]; exact Real.exp_pos _
  have hE1le : E1 ≤ 1 := by
    rw [hE1def]; exact Real.exp_le_one_iff.2 (by linarith)
  have hE1L : E1 ≤ L ^ (-(p + 1)) := by
    rw [hE1def]
    calc Real.exp (-(1 / 12) * T) ≤ Real.exp (Real.log L * (-(B₀ / 12))) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = L ^ (-(B₀ / 12)) := (Real.rpow_def_of_pos hL0 _).symm
      _ ≤ L ^ (-(p + 1)) := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hpdef]; linarith)
  clear_value E1 E2
  have hKexp : Real.exp (Kc * r) ≤ Hc * E2 := by
    rw [hHcdef, hHrpow, hE2def, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hinvV : 1 / V ≤ (30 : ℝ) ^ k := by
    rw [div_le_iff₀ hVpos]
    calc (1 : ℝ) = 30 ^ k * (1 / 30) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 30 ^ k * V := by gcongr
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h30 : (30 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc (30 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
  have hJ1pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hfac : (Nat.factorial (J + 1) : ℝ) ≤
      Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1)) := by
    calc (Nat.factorial (J + 1) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le_pow (J + 1)
      _ = ((J : ℝ) + 1) ^ (J + 1) := by push_cast; ring
      _ = Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1)) := by
          rw [show ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) =
              ((J + 1 : ℕ) : ℝ) * Real.log ((J : ℝ) + 1) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hJ1pos]
  have hJlog : ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) ≤ r := by
    have h1 : Real.log ((J : ℝ) + 1) ≤ ((J : ℝ) + 1) ^ s / s :=
      Real.log_le_rpow_div hJ1pos.le hs0
    have h2 : ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ s / s) = ((J : ℝ) + 1) ^ (1 + s) / s := by
      rw [Real.rpow_add hJ1pos, Real.rpow_one]; ring
    have h3 : ((J : ℝ) + 1) ^ (1 + s) ≤ (2 * L ^ ι) ^ (1 + s) :=
      Real.rpow_le_rpow hJ1pos.le (by linarith) (by linarith)
    have h4 : (2 * L ^ ι) ^ (1 + s) = 2 ^ (1 + s) * L ^ (ι * (1 + s)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
    calc ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) ≤ ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ s / s) :=
          mul_le_mul_of_nonneg_left h1 hJ1pos.le
      _ = ((J : ℝ) + 1) ^ (1 + s) / s := h2
      _ ≤ (2 * L ^ ι) ^ (1 + s) / s := div_le_div_of_nonneg_right h3 hs0.le
      _ = 2 ^ (1 + s) / s * L ^ (ι * (1 + s)) := by rw [h4]; ring
      _ ≤ r := hfacr
  have hκV : κ / V ≤ Real.exp (17 * (k : ℝ) * r) := by
    have hinvV0 : 0 ≤ 1 / V := (one_div_pos.2 hVpos).le
    calc κ / V = κ * (1 / V) := by ring
      _ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k / V ^ (J + 1)) * (1 / V) :=
          mul_le_mul_of_nonneg_right hκ hinvV0
      _ = (Nat.factorial (J + 1) : ℝ) ^ k * (1 / V) ^ (J + 1 + 1) := by
          rw [one_div_pow, mul_one_div, mul_one_div, div_div, ← pow_succ]
      _ ≤ (Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1))) ^ k *
            ((30 : ℝ) ^ k) ^ (J + 1 + 1) := by gcongr
      _ ≤ (Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1))) ^ k *
            (Real.exp 5 ^ k) ^ (J + 1 + 1) := by gcongr
      _ = Real.exp ((k : ℝ) * (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2))) := by
          rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ Real.exp (17 * (k : ℝ) * r) := by
          apply Real.exp_le_exp.2
          have hq : ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2) ≤ 17 * r := by
            linarith
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left hq hk0
          linarith
  have hP0 : 0 ≤ 1 + 176 * L ^ (3 * A₀) := by positivity
  have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by linarith)
  have hP177 : 1 + 176 * L ^ (3 * A₀) ≤ 177 * L ^ (3 * A₀) := by linarith
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
  have hQ0 : 0 ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) := by positivity
  have hJk : ((J : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) := by
    have h1 : ((J : ℝ) + 1) ^ k ≤ ((J : ℝ) + 1) ^ (2 * k) := pow_le_pow_right₀ hJ1 (by omega)
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have h3 : ((J : ℝ) + 1) ^ (2 * k) ≤ (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have hYhalf : (Y : ℝ) ^ (-(1 : ℝ) / 2) ≤ 3 * E1 := by
    have hlogY_lo : T - 2 ≤ Real.log Y := by
      rw [Real.le_log_iff_exp_le hYpos]
      calc Real.exp (T - 2) = Real.exp T / Real.exp 2 := Real.exp_sub T 2
        _ ≤ Real.exp T / 4 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hexp2
        _ ≤ Y := hYlo
    rw [Real.rpow_def_of_pos hYpos, hE1def]
    calc Real.exp (Real.log Y * (-(1 : ℝ) / 2)) ≤ Real.exp (1 + (-(1 / 12) * T)) := by
          apply Real.exp_le_exp.2; linarith
      _ = Real.exp 1 * Real.exp (-(1 / 12) * T) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-(1 / 12) * T) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          linarith [Real.exp_one_lt_d9]
  have hX0 : 0 ≤ 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 := by positivity
  have hX1 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 ≤
      1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * E1 := by
    have h1 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) ≤
        10 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * (3 * E1) := by gcongr
    linarith
  have hX2 : 10 * ((J : ℝ) + 1) ^ k * (Y : ℝ) ^ (-(1 : ℝ) / 2) +
      1000 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * E1 ≤
      1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) := by
    have h1 : 1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * E1 ≤
        1030 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * 1 := by gcongr
    linarith
  have hW0 : 0 ≤ 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * K) := by
    positivity
  have hW1 : 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * K) ≤
      100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * Real.exp (18 * r) := by
    have h1 : (D : ℝ) * Real.exp (10 * K) ≤ Real.exp (18 * r) := by
      calc (D : ℝ) * Real.exp (10 * K) ≤ Real.exp (8 * r) * Real.exp (10 * r) := by
            gcongr <;> linarith
        _ = Real.exp (18 * r) := by rw [← Real.exp_add]; ring_nf
    calc 100 * (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k) * (D : ℝ) * Real.exp (10 * K) =
          100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * ((D : ℝ) * Real.exp (10 * K)) := by
          ring
      _ ≤ 100 * ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) * Real.exp (18 * r) := by gcongr
  have he18 : 1 ≤ Real.exp (18 * r) := Real.one_le_exp (by positivity)
  have hK18 : 18 * r ≤ Kc * r := by
    have h18 : (18 : ℝ) ≤ Kc := by linarith
    exact mul_le_mul_of_nonneg_right h18 hr0
  have he18E : Real.exp (18 * r) ≤ Hc * E2 := (Real.exp_le_exp.2 hK18).trans hKexp
  have hprod : Real.exp (17 * (k : ℝ) * r) * Real.exp (13 * r) ^ 6 * Real.exp (18 * r) ≤
      Hc * E2 := by
    have h1 : Real.exp (17 * (k : ℝ) * r) * Real.exp (13 * r) ^ 6 * Real.exp (18 * r) =
        Real.exp (Kc * r) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, hKdef]; congr 1; push_cast; ring
    rw [h1]; exact hKexp
  have hPhi := L9_phi_alg (P := 1 + 176 * L ^ (3 * A₀))
    (Q := (2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) (G := (G : ℝ)) (κ := κ) (V := V)
    (S := 32 * (D : ℝ) * (Y : ℝ) ^ 2) (Hm := (H : ℝ) ^ (-c₀)) (Hc := Hc) (E1 := E1) (E2 := E2)
    (CF := C_F) (e18 := Real.exp (18 * r)) (eK := Real.exp (17 * (k : ℝ) * r))
    (eS := Real.exp (13 * r)) hP0 hQ0 hHc1 hGlo hGhi hX0 hX1 hX2 hW0 hW1 he18 he18E hHm hκ0
    hVpos hκV (by positivity) hS hC_F.le hE2pos.le hprod
  have hLE : 0 < L ^ E := Real.rpow_pos_of_pos hL0 E
  rw [le_div_iff₀ hLE]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhi (by positivity))
    hLE.le) ?_
  have hJ1L : (J : ℝ) + 1 ≤ 2 * L ^ ι := by linarith
  have hLp : L ^ p = (L ^ C * L ^ C) ^ 2 * L ^ (3 * A₀) * (L ^ ι) ^ (2 * k) * L ^ E := by
    rw [hpdef, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0,
      show 4 * C = C + C + C + C by ring, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0,
      show (2 : ℝ) * (k : ℝ) * ι = ι * ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul hL0.le ι, Real.rpow_natCast]
    ring
  have hLpE1 : L ^ p * E1 ≤ L ^ (-(1 : ℝ)) := by
    calc L ^ p * E1 ≤ L ^ p * L ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_left hE1L (Real.rpow_nonneg hL0.le _)
      _ = L ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hL0]; ring_nf
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁def]; positivity
  calc 2 * (L ^ C * L ^ C) ^ 2 * ((1 + 176 * L ^ (3 * A₀)) *
        ((2 : ℝ) ^ k * ((J : ℝ) + 1) ^ (2 * k)) *
        (185400 * E1 + (18000 + 38880 * C_F) * E2)) * L ^ E
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((177 * L ^ (3 * A₀)) * ((2 : ℝ) ^ k * (2 * L ^ ι) ^ (2 * k)) *
        (185400 * E1 + (18000 + 38880 * C_F) * E2)) * L ^ E := by gcongr
    _ = C₁ * (L ^ p * E1) + C₂ * (L ^ p * E2) := by rw [hC₁def, hC₂def, hLp]; ring
    _ ≤ C₁ * L ^ (-(1 : ℝ)) + 1 / 2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hLpE1 hC₁0) herr
    _ ≤ 1 / 2 + 1 / 2 := by linarith
    _ = 1 := by norm_num

/-! Region Core -/

-- The bad-state removal for abstract marks (generalised main theorem of the source).
open Classical in
theorem bad_core1 (hFib : FiberEquiStmt) {θ₂ ϱ A₀ C E B₀ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψ_even : ∀ u, ψ (-u) = ψ u)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 1) ≤ B₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      Real.exp 20 ≤ Real.log (H : ℝ) ∧ 7 / 3 * Real.log (H : ℝ) ^ θ₂ ≤ Real.log (H : ℝ) ∧
      ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MH H k Λ Jp T K →
      B₀ * Real.log (Real.log (H : ℝ)) ≤ T → K ≤ 7 / 3 * Real.log (H : ℝ) ^ θ₂ →
      let L := Real.log (H : ℝ)
      let z := Real.exp (L ^ ζ)
      let J := ⌊L ^ ι⌋₊
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ H ∧
          Real.exp (Λ j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * Λ j)
      let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
      let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
      let V := ∏ j ∈ Jp, V_j j
      let isActiveProd := fun a : ℕ =>
        ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
      let isProdCard := fun (m c : ℕ) =>
        ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
          c = ∏ j ∈ Jp, ∏ p ∈ S j, p
      ∀ M N₀ M₁ M₂ N₁ N₂ Y D : ℕ,
        (H : ℝ) ^ δ ≤ (M : ℝ) → (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
        M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
        N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
        M₂ * N₂ < H →
        1 ≤ Y →
        (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D →
        D ≤ (4 * Y) ^ (2 * J) →
      ∀ αc β : ℕ → ℂ, (∀ m, ‖αc m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
        let I_M := (Finset.Ioc M₁ M₂).filter
          (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
        let I_N := Finset.Ioc N₁ N₂
        let M_arc : Set ℝ :=
          {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
            ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
              Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
        let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
        let H_min := fun (t : ℤ) (a b : ℕ) =>
          if (H : ℤ) ∣ t then
            ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0
        let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
        let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
        let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
          (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
            Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
        let S_fiber := fun (α : ℕ) =>
          (B_D.filter (inFiber α)).biUnion (fun v =>
            (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
              (fun c => (v, c)))
        let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
          (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
        let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
        let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
          ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
        let goodState := fun (c : ℕ) (r : ℝ) =>
          (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
              (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
          (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
            let i_star := I.max' hI
            let lam_star := Λ i_star
            let Z_set := (Finset.Icc 1 H).filter (isProdOn (I.erase i_star))
            let T_set := (Finset.Icc 1 H).filter (isProdOn (Jp \ I))
            let V_out := ∏ j ∈ Jp \ I, V_j j
            let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
              (fun b => c / b)
            let badT := fun (Tf : ℕ) =>
              ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                d₁ * Z₁ ≠ d₂ * Z₂ ∧
                distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                  100 * Real.exp (-lam_star)
            ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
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
        let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
          if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
        let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
          if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
            αc (u.1.1 / u.2) * β u.1.2
          else 0
        let pairT : ℂ :=
          ∑ α ∈ Finset.range H, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
        let pairA : ℂ :=
          ∑ α ∈ Finset.range H, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
        ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  classical
  obtain ⟨c₀, C_F, hc₀, hC_F, H₇, hH₇, hcell⟩ := L7a_cell_count (δ := δ) hFib hδ0 hδ1
  obtain ⟨H₉, hH₉, hnum⟩ := L9_choose1 (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E)
    (c₀ := c₀) (C_F := C_F) (B₀ := B₀) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE hc₀ hC_F hB₀
  refine ⟨max H₇ H₉, le_trans hH₉ (le_max_right _ _), fun H hH => ?_⟩
  have hH7 : H₇ ≤ H := le_trans (le_max_left _ _) hH
  have hH9 : H₉ ≤ H := le_trans (le_max_right _ _) hH
  have hH4 : 4 ≤ H := le_trans hH₉ hH9
  obtain ⟨h20, hθL, hYD⟩ := hnum H hH9
  refine ⟨h20, hθL, ?_⟩
  intro Λ Jp T K hJp hT hKθ L z J inInt P_j V_j V isActiveProd isProdCard
    M N₀ M₁ M₂ N₁ N₂ Y D hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hMN hY1 hHYMN
    hAY_ne hD1 hD_hi αc β hα hβ A_Y I_M I_N M_arc m_arc H_min κ_J B_D inFiber S_fiber r_fib
    distInt isProdOn goodState K_T K_A f_D pairT pairA
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, haT, haK⟩ := activeProd_props hH4 hk hJp ha₀P
  obtain ⟨hYa1, hYa2⟩ := Finset.mem_Icc.1 ha₀I
  have hYa1' : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa1
  have hYa2' : (a₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hYa2
  have hY_lo : Real.exp T / 4 ≤ (Y : ℝ) := by linarith
  have hY_hi : (Y : ℝ) ≤ Real.exp K := hYa1'.trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD T K hT hK0 hKθ Y D hY1 hY_lo hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _hV_hi⟩ := Vj_bounds hH4 hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈(H : ℝ) ^ (c₀ / 2)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < (H : ℝ) ^ (c₀ / 2) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hG_lo : (H : ℝ) ^ (c₀ / 2) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 2) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hF : 0 ≤ L ^ C * L ^ C := by positivity
  -- bad-point weight
  let w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ := fun α u =>
    if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1) then 1 else 0
  have hw0 : ∀ α u, 0 ≤ w α u := by
    intro α u
    show 0 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hw1 : ∀ α u, w α u ≤ 1 := by
    intro α u
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hwsupp : ∀ α u, w α u ≠ 0 →
      (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1) := by
    intro α u h
    by_contra hc
    apply h
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]
  have hwf : ∀ α u, f_D u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) → 1 ≤ w α u := by
    intro α u hf hg
    have hc : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N := by
      by_contra hc
      apply hf
      show (if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        αc (u.1.1 / u.2) * β u.1.2 else 0) = 0
      rw [ite_eq_right hc]
    show 1 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    rw [ite_eq_left ⟨hc, hg⟩]
  -- L1: reduction to bad rows
  have hf : ∀ u, ‖f_D u‖ ≤ L ^ C * L ^ C := fun u => L1b_fD_norm hF (fun m n => by
    rw [norm_mul]; exact mul_le_mul (hα m) (hβ n) (norm_nonneg _) (Real.rpow_nonneg hLpos.le _)) u
  have hHsym : ∀ t a b, H_min (-t) b a = star (H_min t a b) := fun t a b =>
    H_min_conj_symm (H := H) (Y := Y) (m_arc := m_arc) hψ_even t a b
  have hK : ∀ u u', ‖K_T u' u‖ = ‖K_T u u'‖ := by
    intro u u'
    have h' : K_T u' u = star (K_T u u') :=
      L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := V) (η := η)
        (A_Y := A_Y) hD1 hHsym u u'
    rw [h', norm_star]
  have h1 := L1_reduction (Finset.range H) S_fiber κ_J (L ^ C * L ^ C) hκ_nn hF f_D K_T K_A
    (fun α u => goodState u.2 (r_fib α u.1)) w hf hK
    (fun α u u' h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (fun α u u' h => ite_eq_right h) hw0 hwf
  -- L4: reindexing
  have h4 := L4_reindex (ι := ι) (ζ := ζ) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 hJp hVpos w hw0 hw1 hwsupp
  -- L8: summation
  have h8 := L8_sum (ι := ι) (ζ := ζ) (δ := δ) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hc₀ hC_F (hcell H hH7) hY1 hD1 hG1
    hM_lo hN₀_lo hHYMN hJp hVj' hJp.KL hY_hi hG10' hS32
  -- L9: final smallness
  have h9 := hfinal G V κ_J hG_lo hG_hi hV_lo hκ_nn le_rfl
  have hX : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hP : κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        PhiB H k J Y D G T K A₀ c₀ C_F V κ_J := le_trans h4 h8
  calc ‖pairT - pairA‖
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) := h1
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          PhiB H k J Y D G T K A₀ c₀ C_F V κ_J) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 * PhiB H k J Y D G T K A₀ c₀ C_F V κ_J) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hX
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

end KcThm26.BadB
