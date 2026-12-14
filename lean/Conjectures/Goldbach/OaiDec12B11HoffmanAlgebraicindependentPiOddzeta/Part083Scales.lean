import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MixedTate.LoopD.Scales
section

/-!
# Scalar bookkeeping for LoopD
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter
open Real (exp log)

private lemma exp_half_le_two_pow (n : ℕ) : exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
  have h1 : exp (1 / 2) ≤ 2 := by
    have hneg : (1 : ℝ) / 2 ≤ exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
    linarith
  calc exp ((n : ℝ) / 2) = (exp (1 / 2)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) h1 n

private lemma two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp (n : ℝ) := by
  have h1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ (by positivity) h1 n
    _ = exp (n : ℝ) := by rw [← Real.exp_nat_mul]; simp

private lemma eventually_pow_le_exp (m : ℕ) :
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ m ≤ exp (s : ℝ) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := m)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with s hs
  simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) s) m),
    abs_of_pos (Real.exp_pos _)] using hs

private lemma mul_pow_le_pow {x : ℝ} (hx : 1000 ≤ x) {a b : ℕ} (hab : a + 1 ≤ b)
    {c : ℝ} (hc : c ≤ 1000) : c * x ^ a ≤ x ^ b := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) ≤ x ^ a := pow_nonneg (by linarith) a
  calc c * x ^ a ≤ x * x ^ a := mul_le_mul_of_nonneg_right (hc.trans hx) hx0
    _ = x ^ (a + 1) := by rw [pow_succ, mul_comm]
    _ ≤ x ^ b := pow_le_pow_right₀ hx1 hab

private lemma mul_pow_le_succ {x y : ℝ} (hx : 0 ≤ x) (hyx : y ≤ x) (n : ℕ) :
    y * x ^ n ≤ x ^ (n + 1) := by
  rw [pow_succ, mul_comm (x ^ n)]
  exact mul_le_mul_of_nonneg_right hyx (pow_nonneg hx n)

private lemma alphabet_ge {s : ℕ} : exp ((s : ℝ) ^ 10000 / 2) ≤ alphabet s := by
  rw [alphabet_def]; push_cast
  have h := exp_half_le_two_pow (s ^ 10000)
  push_cast at h
  exact h

private lemma alphabet_le {s : ℕ} : (alphabet s : ℝ) ≤ exp ((s : ℝ) ^ 10000) := by
  rw [alphabet_def]; push_cast
  have h := two_pow_le_exp (s ^ 10000)
  push_cast at h
  exact h

private lemma level_ge {s : ℕ} {p : Nat.Primes} : exp ((s : ℝ) ^ 20000 / 2) ≤ level s p := by
  rw [level, Nat.cast_mul, primary, digits_def, extra_def]
  push_cast
  have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have h1 : (2 : ℝ) ^ (s ^ 20000) ≤ (p.val : ℝ) ^ (s ^ 20000) :=
    pow_le_pow_left₀ (by positivity) hp2 _
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (s ^ 5000) := by positivity
    linarith
  have h3 := exp_half_le_two_pow (s ^ 20000)
  push_cast at h3
  exact h3.trans (h1.trans (le_mul_of_one_le_right (by positivity) h2))

private lemma level_le {s : ℕ} (hs_num : 1000 ≤ s) {p : Nat.Primes} (hp : p.val ≤ s) :
    (level s p : ℝ) ≤ exp ((s : ℝ) ^ 20002) := by
  have hs : (1000 : ℝ) ≤ s := by exact_mod_cast hs_num
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hps : (p.val : ℝ) ≤ s := by exact_mod_cast hp
  rw [level, Nat.cast_mul, primary, digits_def, extra_def]
  push_cast
  have hps_exp : (p.val : ℝ) ≤ exp (s : ℝ) := hps.trans (by linarith [Real.add_one_le_exp (s : ℝ)])
  have h1 : (p.val : ℝ) ^ (s ^ 20000) ≤ exp ((s : ℝ) ^ 20001) := by
    calc (p.val : ℝ) ^ (s ^ 20000) ≤ (exp (s : ℝ)) ^ (s ^ 20000) :=
          pow_le_pow_left₀ (by positivity) hps_exp _
      _ = exp ((s ^ 20000 : ℕ) * (s : ℝ)) := (Real.exp_nat_mul ..).symm
      _ = exp ((s : ℝ) ^ 20001) := by push_cast; rw [← pow_succ]
  have h2 : (2 : ℝ) ^ (s ^ 5000) + 1 ≤ exp ((s : ℝ) ^ 5000 + 1) := by
    have h2a := two_pow_le_exp (s ^ 5000)
    push_cast at h2a
    have h1e : (1 : ℝ) ≤ exp ((s : ℝ) ^ 5000) := Real.one_le_exp (by positivity)
    have he1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left he1 (Real.exp_nonneg ((s : ℝ) ^ 5000))
    rw [Real.exp_add]
    linarith
  calc (p.val : ℝ) ^ (s ^ 20000) * ((2 : ℝ) ^ (s ^ 5000) + 1)
      ≤ exp ((s : ℝ) ^ 20001) * exp ((s : ℝ) ^ 5000 + 1) := by gcongr
    _ = exp ((s : ℝ) ^ 20001 + (s : ℝ) ^ 5000 + 1) := by rw [← Real.exp_add, add_assoc]
    _ ≤ exp ((s : ℝ) ^ 20002) := by
        apply Real.exp_le_exp.mpr
        have h5 : (s : ℝ) ^ 5000 ≤ (s : ℝ) ^ 20001 := pow_le_pow_right₀ hs1 (by decide)
        have h0 : (1 : ℝ) ≤ (s : ℝ) ^ 20001 := one_le_pow₀ hs1
        have h3 := mul_pow_le_pow hs (a := 20001) (b := 20002) (by decide) (c := 3) (by norm_num)
        linarith

private lemma goodPrec_le {s : ℕ} (hs_num : 1000 ≤ s) (p : Nat.Primes) {B : ℝ} (hB : 1 ≤ B) :
    (cfg s p B).goodPrec ≤ exp (2 * (s : ℝ) ^ 25000) * B := by
  have hs : (1000 : ℝ) ≤ s := by exact_mod_cast hs_num
  have hB0 : (0 : ℝ) < B := by linarith
  have halph_pos : (0 : ℝ) < alphabet s := lt_of_lt_of_le (Real.exp_pos _) alphabet_ge
  unfold Config.goodPrec
  simp only [cfg_k, cfg_ell, overhead_def]
  have h1 : (alphabet s : ℝ) ^ 1000 ≤ exp (1000 * (s : ℝ) ^ 10000) := by
    calc (alphabet s : ℝ) ^ 1000 ≤ (exp ((s : ℝ) ^ 10000)) ^ 1000 :=
          pow_le_pow_left₀ halph_pos.le alphabet_le 1000
      _ = exp (1000 * (s : ℝ) ^ 10000) := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : 1000 * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 25000 :=
    mul_pow_le_pow hs (by decide) (by norm_num)
  have h3 : (alphabet s : ℝ) ^ 1000 * (exp ((s : ℝ) ^ 25000) * B) ≤
      exp ((s : ℝ) ^ 25000) * (exp ((s : ℝ) ^ 25000) * B) := by
    gcongr; exact h1.trans (Real.exp_le_exp.mpr h2)
  have h4 : exp ((s : ℝ) ^ 25000) * (exp ((s : ℝ) ^ 25000) * B) =
      exp (2 * (s : ℝ) ^ 25000) * B := by
    rw [← mul_assoc, ← Real.exp_add, ← two_mul]
  linarith

private lemma worldBounds_of_large {s : ℕ} (hs_num : 1000 ≤ s)
    (hs_exp : (s : ℝ) ^ 30001 ≤ exp (s : ℝ))
    (p : Nat.Primes) (hp : p.val ≤ s) (B : ℝ) (hB : 1 ≤ B)
    (b : Type) [Fintype b] [Nonempty b] (hb : Fintype.card b ≤ s) :
    WorldBounds s p B b := by
  have hs : (1000 : ℝ) ≤ s := by exact_mod_cast hs_num
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs0 : (0 : ℝ) < s := by linarith
  have hb_pos : 0 < Fintype.card b := Fintype.card_pos
  have hb_le : (Fintype.card b : ℝ) ≤ s := by exact_mod_cast hb
  have hB0 : (0 : ℝ) < B := by linarith
  have hpow_le : ∀ {i j : ℕ}, i ≤ j → (s : ℝ) ^ i ≤ (s : ℝ) ^ j :=
    fun hij => pow_le_pow_right₀ hs1 hij
  have halph_ge : exp ((s : ℝ) ^ 10000 / 2) ≤ alphabet s := alphabet_ge
  have halph_le : (alphabet s : ℝ) ≤ exp ((s : ℝ) ^ 10000) := alphabet_le
  have halph_pos : (0 : ℝ) < alphabet s := lt_of_lt_of_le (Real.exp_pos _) halph_ge
  have hlev_ge : exp ((s : ℝ) ^ 20000 / 2) ≤ level s p := level_ge
  have hlev_le : (level s p : ℝ) ≤ exp ((s : ℝ) ^ 20002) := level_le hs_num hp
  have hlev_pos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) hlev_ge
  have h_log_alph : log (alphabet s) ≤ exp (s : ℝ) := by
    have h1 : log (alphabet s) ≤ (s : ℝ) ^ 10000 := by
      have := Real.log_le_log halph_pos halph_le
      rwa [Real.log_exp] at this
    exact h1.trans ((hpow_le (by decide)).trans hs_exp)
  have h_log_lev : log (level s p) ≤ exp (s : ℝ) := by
    have h1 : log (level s p) ≤ (s : ℝ) ^ 20002 := by
      have := Real.log_le_log hlev_pos hlev_le
      rwa [Real.log_exp] at this
    exact h1.trans ((hpow_le (by decide)).trans hs_exp)
  have h_valid_k : exp ((s : ℝ) ^ 1000) ≤ alphabet s := by
    refine (Real.exp_le_exp.mpr ?_).trans halph_ge
    have h1 := mul_pow_le_pow hs (a := 1000) (b := 10000) (by decide) (c := 2) (by norm_num)
    linarith
  have h_valid_n_ge : exp ((s : ℝ) ^ 250) ≤ level s p := by
    refine (Real.exp_le_exp.mpr ?_).trans hlev_ge
    have h1 := mul_pow_le_pow hs (a := 250) (b := 20000) (by decide) (c := 2) (by norm_num)
    linarith
  have h_valid_n_le : (level s p : ℝ) ≤ exp (overhead s B) := by
    rw [overhead_def]
    refine hlev_le.trans (Real.exp_le_exp.mpr ?_)
    have h1 : (s : ℝ) ^ 20002 ≤ exp ((s : ℝ) ^ 25000) := by
      have h2 : (s : ℝ) ^ 20002 ≤ (s : ℝ) ^ 25000 := hpow_le (by decide)
      linarith [Real.add_one_le_exp ((s : ℝ) ^ 25000)]
    exact h1.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
  have h_valid_ell : (alphabet s : ℝ) ^ (Fintype.card b + 10) ≤ overhead s B := by
    rw [overhead_def]
    have h1 : (alphabet s : ℝ) ^ (Fintype.card b + 10) ≤
        exp (((Fintype.card b : ℝ) + 10) * (s : ℝ) ^ 10000) := by
      calc (alphabet s : ℝ) ^ (Fintype.card b + 10)
          ≤ (exp ((s : ℝ) ^ 10000)) ^ (Fintype.card b + 10) :=
            pow_le_pow_left₀ halph_pos.le halph_le _
        _ = exp (((Fintype.card b + 10 : ℕ) : ℝ) * (s : ℝ) ^ 10000) := (Real.exp_nat_mul ..).symm
        _ = exp (((Fintype.card b : ℝ) + 10) * (s : ℝ) ^ 10000) := by push_cast; rfl
    have h2 : ((Fintype.card b : ℝ) + 10) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 25000 := by
      have h3 : (Fintype.card b : ℝ) + 10 ≤ 2 * (s : ℝ) := by linarith
      have h4 : 2 * (s : ℝ) * (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 25000 := by
        have h5 : (s : ℝ) * (s : ℝ) ^ 10000 = (s : ℝ) ^ 10001 := by rw [mul_comm, ← pow_succ]
        have h6 := mul_pow_le_pow hs (a := 10001) (b := 25000) (by decide) (c := 2) (by norm_num)
        linarith
      exact (mul_le_mul_of_nonneg_right h3 (pow_nonneg hs0.le 10000)).trans h4
    exact (h1.trans (Real.exp_le_exp.mpr h2)).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
  have h_good_le : (cfg s p B).goodPrec ≤ exp (2 * (s : ℝ) ^ 25000) * B := goodPrec_le hs_num p hB
  have h_cap_margin : exp ((s : ℝ) ^ 40) * (cfg s p B).goodPrec ≤ hcap s B := by
    rw [hcap_def, precision_def, le_div_iff₀ (Real.exp_pos _)]
    calc exp ((s : ℝ) ^ 40) * (cfg s p B).goodPrec * exp ((s : ℝ) ^ 90)
        ≤ exp ((s : ℝ) ^ 40) * (exp (2 * (s : ℝ) ^ 25000) * B) * exp ((s : ℝ) ^ 90) := by gcongr
      _ = exp ((s : ℝ) ^ 40 + 2 * (s : ℝ) ^ 25000 + (s : ℝ) ^ 90) * B := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ exp ((s : ℝ) ^ 30000) * B := by
          gcongr
          have h40 : (s : ℝ) ^ 40 ≤ (s : ℝ) ^ 25000 := hpow_le (by decide)
          have h90 : (s : ℝ) ^ 90 ≤ (s : ℝ) ^ 25000 := hpow_le (by decide)
          have h4 := mul_pow_le_pow hs (a := 25000) (b := 30000) (by decide) (c := 4) (by norm_num)
          linarith
  refine {
    valid := ⟨hb_pos, hb, h_valid_k, h_valid_n_ge, h_valid_n_le, h_valid_ell⟩
    validAmp := {
      frame := by
        simp only [cfg_s, ampFrame_def]
        exact hpow_le (by decide)
      level := by
        simp only [ampFrame_def]
        refine (Real.exp_le_exp.mpr ?_).trans hlev_ge
        have h1 := mul_pow_le_pow hs (a := 12000) (b := 20000) (by decide) (c := 200) (by norm_num)
        linarith
      ample := by
        rw [ampU, precision_def]
        have h1 : (cfg s p B).goodPrec ≤ hcap s B :=
          (le_mul_of_one_le_left (by unfold Config.goodPrec; simp only [overhead_def]; positivity)
            (Real.one_le_exp (by positivity))).trans h_cap_margin
        rw [hcap_def, precision_def] at h1
        have h2 : exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 90) ≤ exp ((s : ℝ) ^ 30000) * B :=
          div_le_self (by positivity) (Real.one_le_exp (by positivity))
        have h3 : (0 : ℝ) ≤ exp ((s : ℝ) ^ 30000) * B := by positivity
        linarith
    }
    cap_margin := h_cap_margin
    log_alphabet := h_log_alph
    log_level := h_log_lev
    fixed_lift := by
      have h1 : (2 : ℝ) ^ s * (alphabet s : ℝ) ^ 100 ≤ exp ((s : ℝ) + 100 * (s : ℝ) ^ 10000) := by
        have h2s := two_pow_le_exp s
        have ha100 : (alphabet s : ℝ) ^ 100 ≤ exp (100 * (s : ℝ) ^ 10000) := by
          calc (alphabet s : ℝ) ^ 100 ≤ (exp ((s : ℝ) ^ 10000)) ^ 100 :=
                pow_le_pow_left₀ halph_pos.le halph_le 100
            _ = exp (100 * (s : ℝ) ^ 10000) := by rw [← Real.exp_nat_mul]; norm_num
        calc (2 : ℝ) ^ s * (alphabet s : ℝ) ^ 100
            ≤ exp (s : ℝ) * exp (100 * (s : ℝ) ^ 10000) := by gcongr
          _ = exp ((s : ℝ) + 100 * (s : ℝ) ^ 10000) := (Real.exp_add ..).symm
      refine (h1.trans (Real.exp_le_exp.mpr ?_)).trans hlev_ge
      have hs10000 : (s : ℝ) ≤ (s : ℝ) ^ 10000 := le_self_pow₀ hs1 (by decide)
      have h2 := mul_pow_le_pow hs (a := 10000) (b := 20000) (by decide) (c := 202) (by norm_num)
      linarith
    ell := by
      rw [bits, overhead_def]
      have h2s := two_pow_le_exp s
      have h1 : 10 * (2 : ℝ) ^ s * B ≤ 10 * exp (s : ℝ) * B := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2s hB0.le) (show (0 : ℝ) ≤ 10 by norm_num)
        linarith
      have h2 : log (level s p) ≤ exp (s : ℝ) * B :=
        h_log_lev.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
      have h3 : 11 * exp (s : ℝ) ≤ exp ((s : ℝ) ^ 25000) := by
        have h16 : (11 : ℝ) ≤ exp 4 := by
          have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have : (2 : ℝ) ^ 4 ≤ exp 4 := by
            calc (2 : ℝ) ^ 4 ≤ (exp 1) ^ 4 := by gcongr
              _ = exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          linarith [show (11 : ℝ) ≤ (2 : ℝ) ^ 4 by norm_num]
        calc 11 * exp (s : ℝ) ≤ exp 4 * exp (s : ℝ) := by gcongr
          _ = exp (4 + (s : ℝ)) := (Real.exp_add ..).symm
          _ ≤ exp ((s : ℝ) ^ 25000) := by
              apply Real.exp_le_exp.mpr
              have h4 : 2 * (s : ℝ) ^ 1 ≤ (s : ℝ) ^ 25000 := mul_pow_le_pow hs (by decide) (by norm_num)
              rw [pow_one] at h4
              linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hB0.le
      linarith
    ample := by
      rw [overhead_def, precision_def]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hpow_le (by decide))) hB0.le
    plane := by
      unfold Config.planeCount
      simp only [cfg_s, cfg_k]
      rw [lastWidth_def, alphabet_def]
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hinv : (s : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
      have h1 : (s : ℝ) ^ 6000 ≤ (s : ℝ) ^ 10000 * (1 / 2) := by
        have h2 := mul_pow_le_pow hs (a := 6000) (b := 10000) (by decide) (c := 2) (by norm_num)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hinv (pow_nonneg hs0.le 10000)
      linarith
    tiny := by
      unfold Config.tiny
      simp only [cfg_s]
      have hprim_pos : (0 : ℝ) < primary s p := by
        rw [primary, digits_def]; push_cast
        have hp2 : (2 : ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
        positivity
      have hextra_eq : (extra s : ℝ) = (2 : ℝ) ^ (s ^ 5000) + 1 := by
        rw [extra_def]; push_cast; rfl
      rw [level, Nat.cast_mul, mul_div_mul_left _ _ hprim_pos.ne']
      rw [div_le_iff₀ (by rw [hextra_eq]; positivity)]
      rw [hextra_eq]
      have h2 : (2 : ℝ) ^ s * exp ((s : ℝ) ^ 250) ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by
        have h2s := two_pow_le_exp s
        have h2_5000 : exp ((s : ℝ) ^ 5000 / 2) ≤ (2 : ℝ) ^ (s ^ 5000) := by
          have := exp_half_le_two_pow (s ^ 5000); push_cast at this; exact this
        have hsum : (s : ℝ) + (s : ℝ) ^ 250 ≤ (s : ℝ) ^ 5000 / 2 := by
          have hs250 : (s : ℝ) ≤ (s : ℝ) ^ 250 := le_self_pow₀ hs1 (by decide)
          have h4 := mul_pow_le_pow hs (a := 250) (b := 5000) (by decide) (c := 4) (by norm_num)
          linarith
        calc (2 : ℝ) ^ s * exp ((s : ℝ) ^ 250)
            ≤ exp (s : ℝ) * exp ((s : ℝ) ^ 250) := by gcongr
          _ = exp ((s : ℝ) + (s : ℝ) ^ 250) := (Real.exp_add ..).symm
          _ ≤ exp ((s : ℝ) ^ 5000 / 2) := Real.exp_le_exp.mpr hsum
          _ ≤ (2 : ℝ) ^ (s ^ 5000) := h2_5000
          _ ≤ (2 : ℝ) ^ (s ^ 5000) + 1 := by linarith
      have hneg : exp (-((s : ℝ) ^ 250)) * exp ((s : ℝ) ^ 250) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg (-((s : ℝ) ^ 250)))
      have heq : exp (-((s : ℝ) ^ 250)) * ((2 : ℝ) ^ s * exp ((s : ℝ) ^ 250)) = (2 : ℝ) ^ s := by
        calc exp (-((s : ℝ) ^ 250)) * ((2 : ℝ) ^ s * exp ((s : ℝ) ^ 250))
            = (exp (-((s : ℝ) ^ 250)) * exp ((s : ℝ) ^ 250)) * (2 : ℝ) ^ s := by ring
          _ = (2 : ℝ) ^ s := by rw [hneg, one_mul]
      linarith
    step := by
      unfold Config.stepPrec
      simp only [hcap_def, bits, precision_def]
      have h1 : exp ((s : ℝ) ^ 10) * (exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 90)) =
          exp ((s : ℝ) ^ 10 - (s : ℝ) ^ 90) * (exp ((s : ℝ) ^ 30000) * B) := by
        rw [Real.exp_sub]; ring
      rw [h1]
      have h2 : exp ((s : ℝ) ^ 10 - (s : ℝ) ^ 90) ≤ 1 / 2 := by
        have : (s : ℝ) ^ 10 - (s : ℝ) ^ 90 ≤ -1 := by
          have h10 : (1 : ℝ) ≤ (s : ℝ) ^ 10 := one_le_pow₀ hs1
          have h2a := mul_pow_le_pow hs (a := 10) (b := 90) (by decide) (c := 2) (by norm_num)
          linarith
        have h3 : exp (-1 : ℝ) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (Real.exp_le_exp.mpr this).trans h3
      have h3 : (2 : ℝ) ^ s ≤ exp ((s : ℝ) ^ 30000) / 2 := by
        have h2s := two_pow_le_exp s
        have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h4 : 2 * (2 : ℝ) ^ s ≤ exp (1 + (s : ℝ)) := by
          rw [Real.exp_add]; gcongr
        have h5 : 1 + (s : ℝ) ≤ (s : ℝ) ^ 30000 := by
          have h6 : 2 * (s : ℝ) ^ 1 ≤ (s : ℝ) ^ 30000 := mul_pow_le_pow hs (by decide) (by norm_num)
          rw [pow_one] at h6
          linarith
        linarith [h4.trans (Real.exp_le_exp.mpr h5)]
      have hm1 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ exp ((s : ℝ) ^ 30000) * B by positivity)
      have hm2 := mul_le_mul_of_nonneg_right h3 hB0.le
      linarith
    grid := by
      unfold Config.D
      simp only [cfg_k]
      push_cast
      have h1 : 200 * (Fintype.card b : ℝ) ≤ (alphabet s : ℝ) := by
        have h2 : 200 * (Fintype.card b : ℝ) ≤ (s : ℝ) ^ 2 := by
          have h2a : 200 * (Fintype.card b : ℝ) ≤ 200 * (s : ℝ) := by linarith
          have h2b := mul_pow_le_pow hs (a := 1) (b := 2) (by decide) (c := 200) (by norm_num)
          rw [pow_one] at h2b
          linarith
        have h3 : (s : ℝ) ^ 2 ≤ exp ((s : ℝ) ^ 1000) := by
          have : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 1000 := hpow_le (by decide)
          linarith [Real.add_one_le_exp ((s : ℝ) ^ 1000)]
        exact h2.trans (h3.trans h_valid_k)
      have h2 : (alphabet s : ℝ) ^ 2 ≤ (alphabet s : ℝ) ^ 100 :=
        pow_le_pow_right₀ (by linarith [Real.one_le_exp (show (0 : ℝ) ≤ (s : ℝ) ^ 1000 by positivity), h_valid_k]) (by decide)
      calc 200 * (Fintype.card b : ℝ) * (alphabet s : ℝ)
          ≤ (alphabet s : ℝ) * (alphabet s : ℝ) := by gcongr
        _ = (alphabet s : ℝ) ^ 2 := (sq _).symm
        _ ≤ (alphabet s : ℝ) ^ 100 := h2
    ampLift := by
      unfold Config.D
      simp only [cfg_k, ampFrame_def]
      rw [div_le_iff₀ hlev_pos]
      have hD : ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) ≤ (alphabet s : ℝ) ^ 2 := by
        push_cast
        have h1 : 200 * (Fintype.card b : ℝ) ≤ (alphabet s : ℝ) := by
          have h2 : 200 * (Fintype.card b : ℝ) ≤ (s : ℝ) ^ 2 := by
            have h2a : 200 * (Fintype.card b : ℝ) ≤ 200 * (s : ℝ) := by linarith
            have h2b := mul_pow_le_pow hs (a := 1) (b := 2) (by decide) (c := 200) (by norm_num)
            rw [pow_one] at h2b
            linarith
          have h3 : (s : ℝ) ^ 2 ≤ exp ((s : ℝ) ^ 1000) := by
            have : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 1000 := hpow_le (by decide)
            linarith [Real.add_one_le_exp ((s : ℝ) ^ 1000)]
          exact h2.trans (h3.trans h_valid_k)
        rw [sq]; gcongr
      have hprod : ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s * exp (100 * (s : ℝ) ^ 12000) ≤
          exp ((s : ℝ) ^ 20000 / 2) := by
        have ha2 : (alphabet s : ℝ) ^ 2 ≤ exp (2 * (s : ℝ) ^ 10000) := by
          calc (alphabet s : ℝ) ^ 2 ≤ (exp ((s : ℝ) ^ 10000)) ^ 2 := pow_le_pow_left₀ halph_pos.le halph_le 2
            _ = exp (2 * (s : ℝ) ^ 10000) := by rw [← Real.exp_nat_mul]; norm_num
        calc ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s * exp (100 * (s : ℝ) ^ 12000)
            ≤ exp (2 * (s : ℝ) ^ 10000) * exp (s : ℝ) * exp (100 * (s : ℝ) ^ 12000) := by
              gcongr; exact hD.trans ha2; exact two_pow_le_exp s
          _ = exp (2 * (s : ℝ) ^ 10000 + (s : ℝ) + 100 * (s : ℝ) ^ 12000) := by
              rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ exp ((s : ℝ) ^ 20000 / 2) := by
              apply Real.exp_le_exp.mpr
              have h10 : (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 12000 := hpow_le (by decide)
              have h1 : (s : ℝ) ≤ (s : ℝ) ^ 12000 := le_self_pow₀ hs1 (by decide)
              have h2 := mul_pow_le_pow hs (a := 12000) (b := 20000) (by decide) (c := 206) (by norm_num)
              linarith
      have hneg : exp (-100 * (s : ℝ) ^ 12000) * exp (100 * (s : ℝ) ^ 12000) = 1 := by
        rw [← Real.exp_add]; simp
      have hle := hprod.trans hlev_ge
      have hm := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-100 * (s : ℝ) ^ 12000))
      have heq : exp (-100 * (s : ℝ) ^ 12000) * (((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s *
          exp (100 * (s : ℝ) ^ 12000)) = ((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s := by
        have : exp (-100 * (s : ℝ) ^ 12000) * (((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s *
            exp (100 * (s : ℝ) ^ 12000)) =
            (exp (-100 * (s : ℝ) ^ 12000) * exp (100 * (s : ℝ) ^ 12000)) *
            (((200 * Fintype.card b * alphabet s : ℕ) : ℝ) * (2 : ℝ) ^ s) := by ring
        rw [this, hneg, one_mul]
      linarith
  }

theorem WorldScales.assemblyStep : WorldScales := by
  unfold WorldScales
  filter_upwards [eventually_ge_atTop 1000, eventually_pow_le_exp 30001] with s hs_num hs_exp
  intro p hp B hB b _ _ hb
  exact worldBounds_of_large hs_num hs_exp p hp B hB b hb

namespace Engine

set_option maxHeartbeats 800000 in
theorem EngineScales.assemblyStep : EngineScales := by
  intro ι _ C c S
  obtain ⟨s0, hs0⟩ := Filter.eventually_atTop.mp (eventually_pow_le_exp 30001)
  let M := max (max s0 1000) (max S (C + c + Fintype.card ι + 100))
  let k := 10 * (Fintype.card ι + 1) + 10 * (M + 11)
  refine ⟨k, fun d s hds => ?_⟩
  have hk_ge_M : M ≤ k := by omega
  have h2_le : 2 ^ k ≤ s := le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) k) hds
  have hk_le_2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hM_le_s : M ≤ s := hk_ge_M.trans (hk_le_2k.trans h2_le)
  have hs0_le : s0 ≤ s := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hM_le_s
  have hs_num : 1000 ≤ s := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hM_le_s
  have hS_le : S ≤ s := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hM_le_s
  have hs_exp : (s : ℝ) ^ 30001 ≤ exp (s : ℝ) := hs0 s hs0_le
  refine ⟨hS_le, fun p hp B hB => ?_⟩
  have hs : (1000 : ℝ) ≤ s := by exact_mod_cast hs_num
  have hs1 : (1 : ℝ) ≤ s := by linarith
  have hs0' : (0 : ℝ) < s := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hpow_le : ∀ {i j : ℕ}, i ≤ j → (s : ℝ) ^ i ≤ (s : ℝ) ^ j :=
    fun hij => pow_le_pow_right₀ hs1 hij
  have hm_nat : Fintype.card (Mon ι d) ≤ (d + 1) ^ Fintype.card ι := Mon.card_le ι d
  have hm_pos : 0 < Fintype.card (Mon ι d) := Fintype.card_pos
  have htiny_nat : (d + C + c + Fintype.card ι + Fintype.card (Mon ι d)) ^ 10 ≤ s := by
    have hd2 : d + 1 ≤ d + 2 := by omega
    have hmon : Fintype.card (Mon ι d) ≤ (d + 2) ^ Fintype.card ι :=
      hm_nat.trans (Nat.pow_le_pow_left hd2 _)
    have hbase : C + c + Fintype.card ι ≤ 2 ^ (M + 10) := by
      have h1 : C + c + Fintype.card ι ≤ M :=
        le_trans (by omega) (le_max_right S (C + c + Fintype.card ι + 100)) |>.trans (le_max_right _ _)
      exact h1.trans (Nat.le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (by omega))))
    have hsum : d + C + c + Fintype.card ι + Fintype.card (Mon ι d) ≤
        (d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 11) := by
      have h1 : d ≤ (d + 2) ^ (Fintype.card ι + 1) :=
        le_trans (by omega : d ≤ d + 2) (Nat.le_self_pow (by omega) _)
      have h2 : Fintype.card (Mon ι d) ≤ (d + 2) ^ (Fintype.card ι + 1) :=
        hmon.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : 1 ≤ (d + 2) ^ (Fintype.card ι + 1) := Nat.one_le_pow _ _ (by omega)
      have h5 : 2 ^ (M + 11) = 2 * 2 ^ (M + 10) := by rw [Nat.pow_succ, Nat.mul_comm]
      have ha : (d + 2) ^ (Fintype.card ι + 1) + (d + 2) ^ (Fintype.card ι + 1) ≤
          (d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 10) := by
        have h2le : 2 ≤ 2 ^ (M + 10) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have := Nat.mul_le_mul_left ((d + 2) ^ (Fintype.card ι + 1)) h2le
        omega
      have hb : 2 ^ (M + 10) ≤ (d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 10) :=
        Nat.le_mul_of_pos_left _ (by omega)
      calc d + C + c + Fintype.card ι + Fintype.card (Mon ι d)
          ≤ (d + 2) ^ (Fintype.card ι + 1) + 2 ^ (M + 10) + (d + 2) ^ (Fintype.card ι + 1) := by omega
        _ ≤ (d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 10) + (d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 10) := by omega
        _ = (d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 11) := by rw [h5]; ring
    calc (d + C + c + Fintype.card ι + Fintype.card (Mon ι d)) ^ 10
        ≤ ((d + 2) ^ (Fintype.card ι + 1) * 2 ^ (M + 11)) ^ 10 := Nat.pow_le_pow_left hsum 10
      _ = (d + 2) ^ (10 * (Fintype.card ι + 1)) * (2 ^ (M + 11)) ^ 10 := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (Fintype.card ι + 1)]
      _ ≤ (d + 2) ^ (10 * (Fintype.card ι + 1)) * (d + 2) ^ (10 * (M + 11)) := by
          apply Nat.mul_le_mul_left
          rw [← Nat.pow_mul, Nat.mul_comm (M + 11)]
          exact Nat.pow_le_pow_left (by omega) _
      _ = (d + 2) ^ k := (Nat.pow_add ..).symm
      _ ≤ s := hds
  set u : ℝ := (d : ℝ) + C + c + Fintype.card ι + Fintype.card (Mon ι d)
  have hu_nn : 0 ≤ u := by positivity
  have hu1 : 1 ≤ u := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Mon ι d) := by exact_mod_cast hm_pos
    have h2 : (0 : ℝ) ≤ (d : ℝ) + C + c + Fintype.card ι := by positivity
    linarith
  have htiny : u ^ 10 ≤ s := by dsimp [u]; exact_mod_cast htiny_nat
  have hsum_le_s : u ≤ s := (le_self_pow₀ hu1 (by decide)).trans htiny
  have hsum_sq : u ^ 3 ≤ s := (pow_le_pow_right₀ hu1 (by decide)).trans htiny
  have hd_le_u : (d : ℝ) ≤ u := by
    have : (0 : ℝ) ≤ (C : ℝ) + c + Fintype.card ι + Fintype.card (Mon ι d) := by positivity
    linarith
  have hC_le_u : (C : ℝ) ≤ u := by
    have : (0 : ℝ) ≤ (d : ℝ) + c + Fintype.card ι + Fintype.card (Mon ι d) := by positivity
    linarith
  have hc_le_u : (c : ℝ) ≤ u := by
    have : (0 : ℝ) ≤ (d : ℝ) + C + Fintype.card ι + Fintype.card (Mon ι d) := by positivity
    linarith
  have hi_le_u : (Fintype.card ι : ℝ) ≤ u := by
    have : (0 : ℝ) ≤ (d : ℝ) + C + c + Fintype.card (Mon ι d) := by positivity
    linarith
  have hmon_le_u : (Fintype.card (Mon ι d) : ℝ) ≤ u := by
    have : (0 : ℝ) ≤ (d : ℝ) + C + c + Fintype.card ι := by positivity
    linarith
  have hcs : (c : ℝ) ≤ s := hc_le_u.trans hsum_le_s
  have hd_le_s : (d : ℝ) ≤ s := hd_le_u.trans hsum_le_s
  have hmon_le_s : (Fintype.card (Mon ι d) : ℝ) ≤ s := hmon_le_u.trans hsum_le_s
  have hi_le_s : (Fintype.card ι : ℝ) ≤ s := hi_le_u.trans hsum_le_s
  have hwb := worldBounds_of_large hs_num hs_exp p hp B hB (Mon ι d) (by exact_mod_cast hmon_le_s)
  have halph_le : (alphabet s : ℝ) ≤ exp ((s : ℝ) ^ 10000) := alphabet_le
  have halph_pos : (0 : ℝ) < alphabet s := lt_of_lt_of_le (Real.exp_pos _) alphabet_ge
  have hlev_le : (level s p : ℝ) ≤ exp ((s : ℝ) ^ 20002) := level_le hs_num hp
  have hsmall_eq : (small s : ℝ) = (2 : ℝ) ^ (s ^ 120) := by rw [small_def]; push_cast; rfl
  have hlarge_eq : (large s : ℝ) = (2 : ℝ) ^ (s ^ 11000) := by rw [large_def]; push_cast; rfl
  have hsmall_ge : exp ((s : ℝ) ^ 120 / 2) ≤ small s := by
    rw [hsmall_eq]; have := exp_half_le_two_pow (s ^ 120); push_cast at this; exact this
  have hsmall_le : (small s : ℝ) ≤ exp ((s : ℝ) ^ 120) := by
    rw [hsmall_eq]; have := two_pow_le_exp (s ^ 120); push_cast at this; exact this
  have hlarge_ge : exp ((s : ℝ) ^ 11000 / 2) ≤ large s := by
    rw [hlarge_eq]; have := exp_half_le_two_pow (s ^ 11000); push_cast at this; exact this
  have hlarge_le : (large s : ℝ) ≤ exp ((s : ℝ) ^ 11000) := by
    rw [hlarge_eq]; have := two_pow_le_exp (s ^ 11000); push_cast at this; exact this
  have hjets_ge : exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B ≤ jets s B := by
    rw [jets_def, precision_def]
    have hdiv : exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 100) =
        exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B := by
      rw [mul_div_right_comm, ← Real.exp_sub]
    rw [hdiv]
    exact Nat.le_ceil _
  have hjets_le : (jets s B : ℝ) ≤ 2 * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B := by
    rw [jets_def, precision_def]
    have hdiv : exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 100) =
        exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B := by
      rw [mul_div_right_comm, ← Real.exp_sub]
    rw [hdiv]
    have h1 : (1 : ℝ) ≤ exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B := by
      have : (0 : ℝ) ≤ (s : ℝ) ^ 30000 - (s : ℝ) ^ 100 := by
        have := hpow_le (i := 100) (j := 30000) (by decide); linarith
      exact (Real.one_le_exp this).trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B by positivity)
    linarith
  have h_good_le : (cfg s p B).goodPrec ≤ exp (2 * (s : ℝ) ^ 25000) * B := goodPrec_le hs_num p hB
  have hD_le : ((cfg s p B).D (Mon ι d) : ℝ) ≤ 200 * (s : ℝ) * exp ((s : ℝ) ^ 10000) := by
    unfold Config.D; simp only [cfg_k]; push_cast
    have hm := mul_le_mul hmon_le_s halph_le halph_pos.le hs0'.le
    linarith
  have h_lev_large2 : (level s p : ℝ) * large s * large s ≤ exp ((s : ℝ) ^ 20003) := by
    calc (level s p : ℝ) * large s * large s
        ≤ exp ((s : ℝ) ^ 20002) * exp ((s : ℝ) ^ 11000) * exp ((s : ℝ) ^ 11000) := by
          gcongr
      _ = exp ((s : ℝ) ^ 20002 + (s : ℝ) ^ 11000 + (s : ℝ) ^ 11000) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ exp ((s : ℝ) ^ 20003) := by
          apply Real.exp_le_exp.mpr
          have h11 : (s : ℝ) ^ 11000 ≤ (s : ℝ) ^ 20002 := hpow_le (by decide)
          have h3 := mul_pow_le_pow hs (a := 20002) (b := 20003) (by decide) (c := 3) (by norm_num)
          linarith
  have h_e29 : exp ((s : ℝ) ^ 29000) ≤ exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) := by
    apply Real.exp_le_exp.mpr
    have h100 : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 29000 := hpow_le (by decide)
    have h2 := mul_pow_le_pow hs (a := 29000) (b := 30000) (by decide) (c := 2) (by norm_num)
    linarith
  refine {
    n_ge := by
      rw [level, primary, digits_def, extra_def]
      have h1 : 2 ≤ p.val := p.prop.two_le
      have h2 : 0 < s ^ 20000 := Nat.pow_pos (by omega)
      have h3 : 2 ≤ p.val ^ (s ^ 20000) := h1.trans (Nat.le_self_pow h2.ne' _)
      exact h3.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    lo_ge := by
      rw [small_def]
      exact Nat.le_self_pow (Nat.pow_pos (by omega : 0 < s)).ne' 2
    lo_ge' := by
      rw [small_def]
      have hd_nat : d ≤ s := by exact_mod_cast hd_le_s
      have hs120 : s ≤ s ^ 120 := Nat.le_self_pow (by decide) s
      exact hd_nat.trans (hs120.trans Nat.lt_two_pow_self.le)
    hi_ge := by
      rw [small_def, large_def]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    comparison := by
      unfold cost
      have h2' : (Fintype.card ι : ℝ) + C ≤ u := by
        have : (0 : ℝ) ≤ (d : ℝ) + c + Fintype.card (Mon ι d) := by positivity
        linarith
      have hmul : (d : ℝ) * ((Fintype.card ι : ℝ) + C) ≤ u ^ 2 := by
        rw [sq]; exact mul_le_mul hd_le_u h2' (by positivity) hu_nn
      have hsq : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by decide)
      exact hmul.trans (hsq.trans hsum_sq)
    probe := by
      unfold cost
      have h2' : (Fintype.card ι : ℝ) + d ≤ u := by
        have : (0 : ℝ) ≤ (C : ℝ) + c + Fintype.card (Mon ι d) := by positivity
        linarith
      have hmul : (d : ℝ) * ((Fintype.card ι : ℝ) + d) ≤ u ^ 2 := by
        rw [sq]; exact mul_le_mul hd_le_u h2' (by positivity) hu_nn
      have hsq : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by decide)
      exact hmul.trans (hsq.trans hsum_sq)
    reads_inv := by
      unfold cost
      have hlog : log (Fintype.card (Mon ι d)) ≤ u :=
        (Real.log_le_self (by positivity)).trans hmon_le_u
      have hcost : (d : ℝ) * ((Fintype.card ι : ℝ) + d) ≤ u ^ 2 := by
        have h2 : (Fintype.card ι : ℝ) + d ≤ u := by
          have : (0 : ℝ) ≤ (C : ℝ) + c + Fintype.card (Mon ι d) := by positivity
          linarith
        rw [sq]; exact mul_le_mul hd_le_u h2 (by positivity) hu_nn
      have h1 : (Fintype.card (Mon ι d) : ℝ) * (log (Fintype.card (Mon ι d)) + (d : ℝ) * ((Fintype.card ι : ℝ) + d)) ≤
          u * (u + u ^ 2) := by
        apply mul_le_mul hmon_le_u (by linarith) (by
          have : 0 ≤ log (Fintype.card (Mon ι d)) := Real.log_natCast_nonneg _
          positivity) hu_nn
      have h2 : u * (u + u ^ 2) ≤ s := by
        by_cases hu2 : u ≤ 2
        · have hu2' : u * (u + u ^ 2) ≤ 2 * (2 + 2 ^ 2) := by gcongr
          linarith
        · push Not at hu2
          have hu4 : u ^ 4 ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by decide)
          have h3 : u * (u + u ^ 2) ≤ u ^ 4 := by
            have hsq : u ≤ u ^ 2 := le_self_pow₀ hu1 (by decide)
            have h2u2 : u + u ^ 2 ≤ 2 * u ^ 2 := by linarith
            have h2u3 : 2 * u ^ 2 ≤ u ^ 3 := by
              calc 2 * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hu2.le (by positivity)
                _ = u ^ 3 := by ring
            calc u * (u + u ^ 2) ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left (h2u2.trans h2u3) hu_nn
              _ = u ^ 4 := by ring
          exact h3.trans (hu4.trans htiny)
      exact h1.trans h2
    degree := by
      have h1 : (((cfg s p B).D (Mon ι d) * d : ℕ) : ℝ) ≤ (large s : ℝ) := by
        push_cast
        calc ((cfg s p B).D (Mon ι d) : ℝ) * d
            ≤ (200 * (s : ℝ) * exp ((s : ℝ) ^ 10000)) * (s : ℝ) := by gcongr
          _ = (200 * (s : ℝ) ^ 2) * exp ((s : ℝ) ^ 10000) := by ring
          _ ≤ exp (s : ℝ) * exp ((s : ℝ) ^ 10000) := by
              gcongr
              have h2 : 200 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := mul_pow_le_pow hs (by decide) (by norm_num)
              exact h2.trans ((hpow_le (by decide)).trans hs_exp)
          _ = exp ((s : ℝ) + (s : ℝ) ^ 10000) := (Real.exp_add ..).symm
          _ ≤ exp ((s : ℝ) ^ 11000 / 2) := by
              apply Real.exp_le_exp.mpr
              have hs10 : (s : ℝ) ≤ (s : ℝ) ^ 10000 := le_self_pow₀ hs1 (by decide)
              have h4 := mul_pow_le_pow hs (a := 10000) (b := 11000) (by decide) (c := 4) (by norm_num)
              linarith
          _ ≤ large s := hlarge_ge
      exact_mod_cast h1
    complexity := by
      unfold regCost cost
      simp only [Fintype.card_sum]
      push_cast
      have h1 : ((Fintype.card (Mon ι d) : ℝ) + ((Fintype.card (Mon ι d) : ℝ) + Fintype.card (Mon ι d)) +
          (d : ℝ) * ((Fintype.card ι : ℝ) + 0)) ≤ 4 * (s : ℝ) ^ 2 := by
        have hds' : (d : ℝ) * (Fintype.card ι : ℝ) ≤ (s : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hd_le_s hi_le_s (by positivity) hs0'.le
        have hs_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := le_self_pow₀ hs1 (by decide)
        linarith
      calc ((cfg s p B).D (Mon ι d) : ℝ) * ((Fintype.card (Mon ι d) : ℝ) +
            ((Fintype.card (Mon ι d) : ℝ) + Fintype.card (Mon ι d)) + (d : ℝ) * ((Fintype.card ι : ℝ) + 0))
          ≤ (200 * (s : ℝ) * exp ((s : ℝ) ^ 10000)) * (4 * (s : ℝ) ^ 2) := by gcongr
        _ = (800 * (s : ℝ) ^ 3) * exp ((s : ℝ) ^ 10000) := by ring
        _ ≤ exp (s : ℝ) * exp ((s : ℝ) ^ 10000) := by
            gcongr
            have h2 : 800 * (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 4 := mul_pow_le_pow hs (by decide) (by norm_num)
            exact h2.trans ((hpow_le (by decide)).trans hs_exp)
        _ = exp ((s : ℝ) + (s : ℝ) ^ 10000) := (Real.exp_add ..).symm
        _ ≤ exp ((s : ℝ) ^ 11000 / 2) := by
            apply Real.exp_le_exp.mpr
            have hs10 : (s : ℝ) ≤ (s : ℝ) ^ 10000 := le_self_pow₀ hs1 (by decide)
            have h4 := mul_pow_le_pow hs (a := 10000) (b := 11000) (by decide) (c := 4) (by norm_num)
            linarith
        _ ≤ large s := hlarge_ge
    jets_ge := by
      have h1 : (1 : ℝ) ≤ exp ((s : ℝ) ^ 29000) := Real.one_le_exp (by positivity)
      exact (le_mul_of_one_le_left hB0.le (h1.trans h_e29)).trans hjets_ge
    jets_poly := by
      have h1 : (((level s p * large s * large s) ^ c : ℕ) : ℝ) ≤ (jets s B : ℝ) := by
        push_cast
        calc ((level s p : ℝ) * large s * large s) ^ c
            ≤ (exp ((s : ℝ) ^ 20003)) ^ c := pow_le_pow_left₀ (by positivity) h_lev_large2 c
          _ = exp ((c : ℝ) * (s : ℝ) ^ 20003) := (Real.exp_nat_mul ..).symm
          _ ≤ exp ((s : ℝ) ^ 29000) := by
              apply Real.exp_le_exp.mpr
              have h2 : (c : ℝ) * (s : ℝ) ^ 20003 ≤ (s : ℝ) ^ 20004 :=
                mul_pow_le_succ hs0'.le hcs 20003
              exact h2.trans (hpow_le (by decide))
          _ ≤ exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B :=
              h_e29.trans (le_mul_of_one_le_right (Real.exp_nonneg _) hB)
          _ ≤ jets s B := hjets_ge
      exact_mod_cast h1
    aux := by
      rw [overhead_def]
      have h1 : ((level s p : ℝ) * large s) ^ c ≤ exp ((s : ℝ) ^ 20004) := by
        have hll : (level s p : ℝ) * large s ≤ exp ((s : ℝ) ^ 20003) := by
          have h1l : (1 : ℝ) ≤ large s := (Real.one_le_exp (by positivity)).trans hlarge_ge
          exact (le_mul_of_one_le_right (by positivity) h1l).trans h_lev_large2
        calc ((level s p : ℝ) * large s) ^ c ≤ (exp ((s : ℝ) ^ 20003)) ^ c :=
              pow_le_pow_left₀ (by positivity) hll c
          _ = exp ((c : ℝ) * (s : ℝ) ^ 20003) := (Real.exp_nat_mul ..).symm
          _ ≤ exp ((s : ℝ) ^ 20004) := by
              apply Real.exp_le_exp.mpr
              exact mul_pow_le_succ hs0'.le hcs 20003
      have h2 : (2 : ℝ) * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B ≤
          exp (1 + (s : ℝ) ^ 30000) * B := by
        have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsub : (s : ℝ) ^ 30000 - (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 30000 := by
          have : (0 : ℝ) ≤ (s : ℝ) ^ 100 := by positivity
          linarith
        have hmul : 2 * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) ≤ exp 1 * exp ((s : ℝ) ^ 30000) :=
          mul_le_mul h2e (Real.exp_le_exp.mpr hsub) (Real.exp_nonneg _) (Real.exp_nonneg _)
        rw [← Real.exp_add] at hmul
        exact mul_le_mul_of_nonneg_right hmul hB0.le
      have hBexp : B ≤ exp (B) := by linarith [Real.add_one_le_exp B]
      calc ((level s p : ℝ) * large s) ^ c * jets s B
          ≤ exp ((s : ℝ) ^ 20004) * (exp (1 + (s : ℝ) ^ 30000) * B) :=
            mul_le_mul h1 (hjets_le.trans h2) (by positivity) (Real.exp_nonneg _)
        _ ≤ exp ((s : ℝ) ^ 20004) * (exp (1 + (s : ℝ) ^ 30000) * exp B) := by gcongr
        _ = exp (((s : ℝ) ^ 20004 + 1 + (s : ℝ) ^ 30000) + B) := by
            simp only [← Real.exp_add, add_assoc]
        _ ≤ exp (exp ((s : ℝ) ^ 25000) * B) := by
            apply Real.exp_le_exp.mpr
            have h30001 : (s : ℝ) ^ 20004 + 1 + (s : ℝ) ^ 30000 ≤ (s : ℝ) ^ 30001 := by
              have ha : (s : ℝ) ^ 20004 ≤ (s : ℝ) ^ 30000 := hpow_le (by decide)
              have h1' : (1 : ℝ) ≤ (s : ℝ) ^ 30000 := one_le_pow₀ hs1
              have h3 := mul_pow_le_pow hs (a := 30000) (b := 30001) (by decide) (c := 3) (by norm_num)
              linarith
            have hexp25 : (s : ℝ) ^ 30001 + 1 ≤ exp ((s : ℝ) ^ 25000) := by
              have hs25 : (s : ℝ) + 1 ≤ (s : ℝ) ^ 25000 := by
                have h2s : 2 * (s : ℝ) ^ 1 ≤ (s : ℝ) ^ 25000 := mul_pow_le_pow hs (by decide) (by norm_num)
                rw [pow_one] at h2s
                linarith
              have h1e : exp (s : ℝ) + 1 ≤ exp ((s : ℝ) + 1) := by
                rw [Real.exp_add]
                have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                have he : (1 : ℝ) ≤ exp (s : ℝ) := Real.one_le_exp hs0'.le
                have hm := mul_le_mul_of_nonneg_left h2e (Real.exp_nonneg (s : ℝ))
                linarith
              exact (by linarith : (s : ℝ) ^ 30001 + 1 ≤ exp (s : ℝ) + 1).trans
                (h1e.trans (Real.exp_le_exp.mpr hs25))
            have hmul := mul_le_mul_of_nonneg_right hexp25 hB0.le
            have h30001B : (s : ℝ) ^ 30001 ≤ (s : ℝ) ^ 30001 * B :=
              le_mul_of_one_le_right (by positivity) hB
            linarith
    h_ge := by
      exact (le_mul_of_one_le_left (by unfold Config.goodPrec; simp only [cfg_k, cfg_ell, overhead_def]; positivity)
        (Real.one_le_exp (by positivity))).trans hwb.cap_margin
    height := by
      rw [hcap_def, precision_def, le_div_iff₀ (Real.exp_pos _)]
      have hlev_pos : (0 : ℝ) < level s p := lt_of_lt_of_le (Real.exp_pos _) level_ge
      have hlarge_pos : (0 : ℝ) < large s := lt_of_lt_of_le (Real.exp_pos _) hlarge_ge
      have hpos : (0 : ℝ) < (level s p : ℝ) * large s * large s := by positivity
      have hlog : log ((level s p : ℝ) * large s * large s) ≤ (s : ℝ) ^ 20003 := by
        have := Real.log_le_log hpos h_lev_large2
        rwa [Real.log_exp] at this
      have hlog_nn : 0 ≤ log ((level s p : ℝ) * large s * large s) := by
        have h1 : (1 : ℝ) ≤ (level s p : ℝ) * large s * large s := by
          have hl : (1 : ℝ) ≤ large s := (Real.one_le_exp (by positivity)).trans hlarge_ge
          have hv : (1 : ℝ) ≤ level s p := (Real.one_le_exp (by positivity)).trans level_ge
          have h12 : (1 : ℝ) ≤ (level s p : ℝ) * large s := one_le_mul_of_one_le_of_one_le hv hl
          exact one_le_mul_of_one_le_of_one_le h12 hl
        exact Real.log_nonneg h1
      have hjets_mul : (jets s B : ℝ) * exp ((s : ℝ) ^ 90) ≤ 2 * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100 + (s : ℝ) ^ 90) * B := by
        have hm := mul_le_mul_of_nonneg_right hjets_le (Real.exp_nonneg ((s : ℝ) ^ 90))
        have heq : 2 * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B * exp ((s : ℝ) ^ 90) =
            2 * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100 + (s : ℝ) ^ 90) * B := by
          rw [Real.exp_add]; ring
        linarith
      have hpref : (c : ℝ) * (2 * (s : ℝ) ^ 20003) ≤ exp ((s : ℝ) ^ 100 - (s : ℝ) ^ 90) := by
        have h1 : (c : ℝ) * (2 * (s : ℝ) ^ 20003) ≤ 2 * (s : ℝ) ^ 20004 := by
          have : (c : ℝ) * (s : ℝ) ^ 20003 ≤ (s : ℝ) ^ 20004 :=
            mul_pow_le_succ hs0'.le hcs 20003
          linarith
        have h2 : 2 * (s : ℝ) ^ 20004 ≤ (s : ℝ) ^ 30001 :=
          mul_pow_le_pow hs (by decide) (by norm_num)
        have h3 : (s : ℝ) ≤ (s : ℝ) ^ 100 - (s : ℝ) ^ 90 := by
          have hs90 : (s : ℝ) ≤ (s : ℝ) ^ 90 := le_self_pow₀ hs1 (by decide)
          have h2a := mul_pow_le_pow hs (a := 90) (b := 100) (by decide) (c := 2) (by norm_num)
          linarith
        exact h1.trans (h2.trans (hs_exp.trans (Real.exp_le_exp.mpr h3)))
      calc (c : ℝ) * jets s B * log ((level s p : ℝ) * large s * large s) * exp ((s : ℝ) ^ 90)
          = (c : ℝ) * log ((level s p : ℝ) * large s * large s) * ((jets s B : ℝ) * exp ((s : ℝ) ^ 90)) := by ring
        _ ≤ (c : ℝ) * (s : ℝ) ^ 20003 * (2 * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100 + (s : ℝ) ^ 90) * B) := by
            gcongr
        _ = ((c : ℝ) * (2 * (s : ℝ) ^ 20003)) * (exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100 + (s : ℝ) ^ 90) * B) := by ring
        _ ≤ exp ((s : ℝ) ^ 100 - (s : ℝ) ^ 90) * (exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100 + (s : ℝ) ^ 90) * B) := by
            gcongr
        _ = exp ((s : ℝ) ^ 30000) * B := by
            rw [← mul_assoc, ← Real.exp_add]; exact congrArg (fun v : ℝ => exp v * B) (by abel)
    good := by
      refine h_good_le.trans ((mul_le_mul_of_nonneg_right ?_ hB0.le).trans hjets_ge)
      refine (Real.exp_le_exp.mpr ?_).trans h_e29
      exact mul_pow_le_pow hs (by decide) (by norm_num)
    action := by
      unfold regCost cost actionCost ampU
      rw [precision_def]
      simp only [Fintype.card_sum]
      push_cast
      have hlog_m : log (Fintype.card (Mon ι d)) ≤ s :=
        (Real.log_le_self (by positivity)).trans hmon_le_s
      have hinner : (Fintype.card (Mon ι d) : ℝ) + Fintype.card (Mon ι d) + Fintype.card (Mon ι d) +
          ((s : ℝ) + s + log (Fintype.card (Mon ι d)) + s + log (Fintype.card (Mon ι d))) ≤ 8 * (s : ℝ) := by
        linarith
      have h1 : ((cfg s p B).D (Mon ι d) : ℝ) * ((Fintype.card (Mon ι d) : ℝ) + Fintype.card (Mon ι d) +
          Fintype.card (Mon ι d) + ((s : ℝ) + s + log (Fintype.card (Mon ι d)) + s + log (Fintype.card (Mon ι d)))) + 1 ≤
          (200 * (s : ℝ) * exp ((s : ℝ) ^ 10000)) * (8 * (s : ℝ)) + 1 := by
        have hnn : 0 ≤ (Fintype.card (Mon ι d) : ℝ) + Fintype.card (Mon ι d) + Fintype.card (Mon ι d) +
            ((s : ℝ) + s + log (Fintype.card (Mon ι d)) + s + log (Fintype.card (Mon ι d))) := by
          have : 0 ≤ log (Fintype.card (Mon ι d)) := Real.log_natCast_nonneg _
          positivity
        have hm := mul_le_mul hD_le hinner hnn (by positivity)
        linarith
      have h2 : (200 * (s : ℝ) * exp ((s : ℝ) ^ 10000)) * (8 * (s : ℝ)) + 1 ≤ exp ((s : ℝ) ^ 30000) := by
        have h16 : 1600 * (s : ℝ) ^ 2 + 1 ≤ exp (s : ℝ) := by
          have h1s : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs1
          have h2a : 800 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := mul_pow_le_pow hs (by decide) (by norm_num)
          have h2b : 3 * (s : ℝ) ^ 3 ≤ (s : ℝ) ^ 4 := mul_pow_le_pow hs (by decide) (by norm_num)
          have h4 : 1600 * (s : ℝ) ^ 2 + 1 ≤ (s : ℝ) ^ 4 := by linarith
          exact h4.trans ((hpow_le (by decide)).trans hs_exp)
        have he1 : (1 : ℝ) ≤ exp ((s : ℝ) ^ 10000) := Real.one_le_exp (by positivity)
        have hprod : (1600 * (s : ℝ) ^ 2 + 1) * exp ((s : ℝ) ^ 10000) ≤ exp ((s : ℝ) + (s : ℝ) ^ 10000) := by
          rw [Real.exp_add]; gcongr
        have hexp : (s : ℝ) + (s : ℝ) ^ 10000 ≤ (s : ℝ) ^ 30000 := by
          have hs10 : (s : ℝ) ≤ (s : ℝ) ^ 10000 := le_self_pow₀ hs1 (by decide)
          have h2a := mul_pow_le_pow hs (a := 10000) (b := 30000) (by decide) (c := 2) (by norm_num)
          linarith
        have hle := hprod.trans (Real.exp_le_exp.mpr hexp)
        have h1a : (200 * (s : ℝ) * exp ((s : ℝ) ^ 10000)) * (8 * (s : ℝ)) + 1 ≤
            (1600 * (s : ℝ) ^ 2 + 1) * exp ((s : ℝ) ^ 10000) := by
          have : (200 * (s : ℝ) * exp ((s : ℝ) ^ 10000)) * (8 * (s : ℝ)) =
              1600 * (s : ℝ) ^ 2 * exp ((s : ℝ) ^ 10000) := by ring
          rw [add_mul, one_mul, this]; linarith
        linarith
      have h3 : exp ((s : ℝ) ^ 30000) ≤ 2 * (exp ((s : ℝ) ^ 30000) * B) := by
        have : exp ((s : ℝ) ^ 30000) ≤ exp ((s : ℝ) ^ 30000) * B :=
          le_mul_of_one_le_right (Real.exp_nonneg _) hB
        linarith [Real.exp_pos ((s : ℝ) ^ 30000)]
      linarith
    rank := by
      unfold Config.rankRatio; simp only [cfg_s]
      rw [Real.exp_neg]
      apply inv_anti₀ (Real.exp_pos _)
      refine (Real.exp_le_exp.mpr ?_).trans hsmall_ge
      have h2 := mul_pow_le_pow hs (a := 50) (b := 120) (by decide) (c := 2) (by norm_num)
      linarith
    lo_frame := by
      unfold cost Config.frameBound; simp only [cfg_s]
      have hlog : log (small s) ≤ (s : ℝ) ^ 120 := by
        have hpos : (0 : ℝ) < small s := lt_of_lt_of_le (Real.exp_pos _) hsmall_ge
        have := Real.log_le_log hpos hsmall_le
        rwa [Real.log_exp] at this
      have hlog_nn : 0 ≤ log (small s) := Real.log_natCast_nonneg _
      calc (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * log (small s))
          ≤ (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 120) := by gcongr
        _ = (s : ℝ) ^ 2 + (s : ℝ) ^ 122 := by ring
        _ ≤ (s : ℝ) ^ 200 := by
            have h2 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 122 := hpow_le (by decide)
            have h2a := mul_pow_le_pow hs (a := 122) (b := 200) (by decide) (c := 2) (by norm_num)
            linarith
    lo_loc := by
      unfold Config.stepPrec; simp only [cfg_s, hcap_def, precision_def]
      have h1 : exp ((s : ℝ) ^ 10) * (exp ((s : ℝ) ^ 30000) * B / exp ((s : ℝ) ^ 90)) =
          exp ((s : ℝ) ^ 10 - (s : ℝ) ^ 90 + (s : ℝ) ^ 100) * (exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_sub]
        have h90ne : exp ((s : ℝ) ^ 90) ≠ 0 := Real.exp_ne_zero _
        have h100ne : exp ((s : ℝ) ^ 100) ≠ 0 := Real.exp_ne_zero _
        field_simp
      rw [h1]
      have h2 : exp ((s : ℝ) ^ 10 - (s : ℝ) ^ 90 + (s : ℝ) ^ 100) ≤ small s := by
        refine (Real.exp_le_exp.mpr ?_).trans hsmall_ge
        have h10 : (s : ℝ) ^ 10 ≤ (s : ℝ) ^ 100 := hpow_le (by decide)
        have h4 := mul_pow_le_pow hs (a := 100) (b := 120) (by decide) (c := 4) (by norm_num)
        have h90 : (0 : ℝ) ≤ (s : ℝ) ^ 90 := by positivity
        linarith
      exact mul_le_mul h2 hjets_ge (by positivity) (by positivity)
    hi_frame := by
      unfold cost; rw [ampFrame_def]
      have hlog : log (large s) ≤ (s : ℝ) ^ 11000 := by
        have hpos : (0 : ℝ) < large s := lt_of_lt_of_le (Real.exp_pos _) hlarge_ge
        have := Real.log_le_log hpos hlarge_le
        rwa [Real.log_exp] at this
      have hlog_nn : 0 ≤ log (large s) := Real.log_natCast_nonneg _
      calc (d : ℝ) * ((Fintype.card ι : ℝ) + (c : ℝ) * log (large s))
          ≤ (s : ℝ) * ((s : ℝ) + (s : ℝ) * (s : ℝ) ^ 11000) := by gcongr
        _ = (s : ℝ) ^ 2 + (s : ℝ) ^ 11002 := by ring
        _ ≤ (s : ℝ) ^ 12000 := by
            have h2 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 11002 := hpow_le (by decide)
            have h2a := mul_pow_le_pow hs (a := 11002) (b := 12000) (by decide) (c := 2) (by norm_num)
            linarith
    hi_loc := by
      rw [ampU, precision_def]
      have h1 : (alphabet s : ℝ) ^ 100 * (2 * (exp ((s : ℝ) ^ 30000) * B)) =
          ((alphabet s : ℝ) ^ 100 * 2 * exp ((s : ℝ) ^ 100)) * (exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B) := by
        have : exp ((s : ℝ) ^ 100) * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) = exp ((s : ℝ) ^ 30000) := by
          rw [← Real.exp_add, add_sub_cancel]
        calc (alphabet s : ℝ) ^ 100 * (2 * (exp ((s : ℝ) ^ 30000) * B))
            = (alphabet s : ℝ) ^ 100 * 2 * (exp ((s : ℝ) ^ 100) * exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100)) * B := by
              rw [this]; ring
          _ = ((alphabet s : ℝ) ^ 100 * 2 * exp ((s : ℝ) ^ 100)) * (exp ((s : ℝ) ^ 30000 - (s : ℝ) ^ 100) * B) := by ring
      rw [h1]
      have h2 : (alphabet s : ℝ) ^ 100 * 2 * exp ((s : ℝ) ^ 100) ≤ large s := by
        have ha100 : (alphabet s : ℝ) ^ 100 ≤ exp (100 * (s : ℝ) ^ 10000) := by
          calc (alphabet s : ℝ) ^ 100 ≤ (exp ((s : ℝ) ^ 10000)) ^ 100 :=
                pow_le_pow_left₀ halph_pos.le halph_le 100
            _ = exp (100 * (s : ℝ) ^ 10000) := by rw [← Real.exp_nat_mul]; norm_num
        have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (alphabet s : ℝ) ^ 100 * 2 * exp ((s : ℝ) ^ 100)
            ≤ exp (100 * (s : ℝ) ^ 10000) * exp 1 * exp ((s : ℝ) ^ 100) := by gcongr
          _ = exp (100 * (s : ℝ) ^ 10000 + 1 + (s : ℝ) ^ 100) := by rw [← Real.exp_add, ← Real.exp_add]
          _ ≤ exp ((s : ℝ) ^ 11000 / 2) := by
              apply Real.exp_le_exp.mpr
              have h100 : (s : ℝ) ^ 100 ≤ (s : ℝ) ^ 10000 := hpow_le (by decide)
              have h1' : (1 : ℝ) ≤ (s : ℝ) ^ 10000 := one_le_pow₀ hs1
              have h204 := mul_pow_le_pow hs (a := 10000) (b := 11000) (by decide) (c := 204) (by norm_num)
              linarith
          _ ≤ large s := hlarge_ge
      exact mul_le_mul h2 hjets_ge (by positivity) (by positivity)
  }

end Engine

end OAI.NumberTheory.Transcendence.LoopD

end
