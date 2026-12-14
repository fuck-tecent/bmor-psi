import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Nat.Factorial.Basic
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof1
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof3

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma6Numerics.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset

namespace Matveev.Baker

def mexp (N m : ℕ) : ℕ := 8 * (N + 1) * m

noncomputable def cP6 (N : ℕ) (CK Ga : ℝ) : ℝ := N + 31 + log (max 1 CK) + (N + 1) * log Ga

noncomputable def Q6 (D N : ℕ) (CK Ga g Bℓ Bd Hα : ℝ) : ℝ :=
  (D + 1) * (N + 12 + 2 * cP6 N CK Ga) * g + (4 * D + 8) * log 2 + (N + 1) * Bℓ + Bd + Hα

noncomputable def Cδ6 (N m a : ℕ) (CK Ga g Bℓ : ℝ) : ℝ :=
  (N + 19 + 2 * cP6 N CK Ga) * g + 7 * log 2 + (N + 1) * Bℓ + log (N + 1) + 7 +
    (2 * m + 1) * a * log 2

lemma cP6_nonneg (N : ℕ) {CK Ga : ℝ} (hGa : 1 ≤ Ga) : 0 ≤ cP6 N CK Ga := by
  unfold cP6
  have := log_nonneg (le_max_left 1 CK)
  have := log_nonneg hGa
  positivity

lemma log_V3_step_le {h a K : ℕ} (hh : 1 ≤ h) :
    log (V3 (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h : ℝ) ≤
      2 * ((h : ℝ) * 2 ^ (a * K)) * ((a + 1) * log 2 + 8) := by
  have hV := log_V3_le (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h (by omega)
  have hc : ((h - 1 : ℕ) : ℝ) + h = 2 * h - 1 := by
    rw [Nat.cast_sub hh, Nat.cast_one]; ring
  rw [hc] at hV
  push_cast at hV
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set y : ℝ := 2 ^ (a * K) with hy
  set z : ℝ := 2 ^ a with hz
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hz1 : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hyK : (a : ℝ) * K + 1 ≤ y := by
    have : a * K < 2 ^ (a * K) := Nat.lt_two_pow_self
    have : ((a * K : ℕ) : ℝ) + 1 ≤ ((2 ^ (a * K) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hl2 := log_two_pos'
  have hc1 : (h : ℝ) ≤ 2 * h - 1 := by linarith
  have hc0 : 0 < 2 * (h : ℝ) - 1 := by linarith

  have hratio : ((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1) ≤ 2 * y * z := by
    rw [div_le_iff₀ hc0]
    have hyz : (0 : ℝ) ≤ y * z := mul_nonneg (by linarith) (by linarith)
    have h1 : (h : ℝ) * y * z ≤ (2 * h - 1) * (y * z) := by nlinarith
    have h2 : (2 * (h : ℝ) - 1) ≤ (2 * h - 1) * (y * z) := by
      nlinarith [one_le_mul_of_one_le_of_one_le hy1 hz1]
    nlinarith
  have hlog : log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) ≤
      log 2 + a * K * log 2 + a * log 2 := by
    refine (log_le_log (by positivity) hratio).trans (le_of_eq ?_)
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), hy, hz,
      log_pow, log_pow]
    push_cast; ring
  have hlog0 : 0 ≤ log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) :=
    log_nonneg (by
      rw [le_div_iff₀ hc0]
      have : (0 : ℝ) ≤ h * y * z := by positivity
      linarith)
  have hstep : log 2 + a * K * log 2 + a * log 2 + 8 ≤ y * ((a + 1) * log 2 + 8) := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : ((a : ℝ) * K + 1) * ((a + 1) * log 2 + 8) ≤ y * ((a + 1) * log 2 + 8) :=
      mul_le_mul_of_nonneg_right hyK (by positivity)
    have e2 : 0 ≤ (a : ℝ) * K * (a * log 2 + 8) := by positivity
    nlinarith
  calc log (V3 (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h : ℝ)
      ≤ (2 * h - 1) * (log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) + 8) := hV
    _ ≤ (2 * h) * (log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) + 8) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (2 * h) * (log 2 + a * K * log 2 + a * log 2 + 8) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 * h * (y * ((a + 1) * log 2 + 8)) := by gcongr
    _ = _ := by ring

lemma params_nat {N a m K : ℕ} (h : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (hK : K + 1 ≤ a * (m - 1)) :
    2 ^ (a * (mexp N m - 2 * m)) + 1 ≤ 2 ^ (a * mexp N m) ∧
    2 ^ (a * mexp N m - (K + 1)) ≤ 2 ^ (a * mexp N m) ∧
    2 * 2 ^ (a * mexp N m - (K + 1)) ≤ 2 ^ (a * mexp N m) ∧
    (2 ^ a) ^ (m + 1) * 2 ^ (a * (mexp N m - 2 * m)) ≤ 2 ^ (a * mexp N m - (K + 1)) ∧
    h * 2 ^ (a * mexp N m) ≤ 2 * (h * 2 ^ (a * K) * 2 ^ (a * mexp N m - (K + 1))) := by
  have hw8 : a * mexp N m = 8 * (N + 1) * (a * m) := by unfold mexp; ring
  have hwu : 8 * (a * m) ≤ a * mexp N m := by
    rw [hw8]; exact Nat.mul_le_mul_right _ (by omega)
  have hLe : a * (mexp N m - 2 * m) = a * mexp N m - 2 * (a * m) := by
    rw [Nat.mul_sub, show a * (2 * m) = 2 * (a * m) by ring]
  have hm1 : a * (m - 1) = a * m - a := Nat.mul_sub_one a m
  have ham : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
  have hm1' : a * (m + 1) = a * m + a := by ring
  have hKa : K ≤ a * K := Nat.le_mul_of_pos_left K ha
  have h2K : 2 ^ K ≤ 2 ^ (a * K) := Nat.pow_le_pow_right two_pos hKa
  rw [hm1] at hK
  rw [hLe, ← pow_mul, hm1']
  generalize 2 ^ (a * K) = y at *
  generalize a * mexp N m = W at *
  generalize a * m = u at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ (W - 2 * u) + 1 ≤ 2 ^ (W - 2 * u) * 2 := by
          have := Nat.one_le_two_pow (n := W - 2 * u); omega
      _ = 2 ^ (W - 2 * u + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  · exact Nat.pow_le_pow_right two_pos (by omega)
  · calc 2 * 2 ^ (W - (K + 1)) = 2 ^ (W - (K + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · have h2 : 2 ^ W = 2 * (2 ^ K * 2 ^ (W - (K + 1))) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [h2]
    calc h * (2 * (2 ^ K * 2 ^ (W - (K + 1)))) = 2 * (h * 2 ^ K * 2 ^ (W - (K + 1))) := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in

theorem lemma6_numerics {N D a m h K P : ℕ} {La L s R₀ t : ℕ}
    (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hs : s = 2 ^ (a * mexp N m - (K + 1))) (hR₀ : R₀ = h * 2 ^ (a * K)) (ht : t = 2 ^ a)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hK : K + 1 ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h)
    {Bc Bℓ Bd Hα Hβ g δ' CK Ga : ℝ} (hg : 1 ≤ g) (hB : 1 ≤ Bc) (hBcg : log Bc ≤ g * h)
    (hBℓ : 0 ≤ Bℓ) (hBd : 0 ≤ Bd) (hHα : 0 ≤ Hα) (hHβ : Hβ ≤ g * h) (hGa : 1 ≤ Ga)
    (hP : 1 ≤ P) (hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga)
    (HN1 : 2 * (D + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα < m * a * log 2)
    (hδ : 0 < δ')
    (Hδ : log δ' + h * 2 ^ (a * K) * 2 ^ (a * mexp N m) * Cδ6 N m a CK Ga g Bℓ ≤ 0) :
    (log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
        liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < R₀ * s * (m * log t - log 4)) ∧
    (s * log (N + 1) + log (epsB N La L h (2 * s) (R₀ * t) P Bc ((N + 1) * L * Bℓ) δ') +
        log s + (s + 1) * log R₀ + R₀ * s * (log 8 + 1 + (m + 1) * log t) +
        liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < 0) ∧
    ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ 1 := by
  obtain ⟨hLk, hsk, h2sk, htL, hF3⟩ := params_nat (N := N) h ha hm hK
  rw [← hL] at hLk htL
  rw [← hs] at htL hsk h2sk hF3
  rw [← hR₀] at hF3
  rw [← ht] at htL

  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_two_pow
  have hs1 : 1 ≤ s := hs ▸ Nat.one_le_two_pow
  have ht2 : 2 ≤ t := ht ▸ (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
  have hhR₀ : h ≤ R₀ := hR₀ ▸ Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)
  have hR₀t : R₀ * t = h * 2 ^ (a * K) * 2 ^ a := by rw [hR₀, ht]

  set k : ℝ := 2 ^ (a * mexp N m) with hk
  have hk1 : 1 ≤ k := one_le_pow₀ (by norm_num)
  have hl2 := log_two_pos'
  have hl21 := log_two_lt_one
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhR₀r : (h : ℝ) ≤ R₀ := by exact_mod_cast hhR₀
  have hLkr : (L : ℝ) + 1 ≤ k := by
    have : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast hLk
    push_cast at this; exact this
  have hskr : (s : ℝ) ≤ k := by
    have : ((s : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast hsk
    push_cast at this; exact this
  have h2skr : ((2 * s : ℕ) : ℝ) ≤ k := by
    have : ((2 * s : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast h2sk
    push_cast at this ⊢; exact this
  have htLr : (t : ℝ) ^ (m + 1) * L ≤ s := by exact_mod_cast htL
  have hF3r : (h : ℝ) * k ≤ 2 * (R₀ * s) := by
    have : ((h * 2 ^ (a * mexp N m) : ℕ) : ℝ) ≤ ((2 * (R₀ * s) : ℕ) : ℝ) := by
      exact_mod_cast hF3
    push_cast at this; exact this
  have hR₀k : (R₀ : ℝ) = h * 2 ^ (a * K) := by rw [hR₀]; push_cast; ring
  have hlogk : log k ≤ h := by rw [hk, log_pow]; exact hkh
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hlogt : log (t : ℝ) = a * log 2 := by rw [ht]; push_cast; rw [log_pow]
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm

  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogs : log (s : ℝ) ≤ g * h :=
    ((log_le_log (by linarith) hskr).trans hlogk).trans hgh
  have hlog2s : log ((2 * s : ℕ) : ℝ) ≤ g * h :=
    ((log_le_log (by push_cast; linarith) h2skr).trans hlogk).trans hgh
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hLkr).trans hlogk).trans hgh
  have hlogLa : log ((La : ℝ) + 1) ≤ g * h := by
    rw [hLar]; exact (log_le_self (by linarith)).trans hgh
  have hlogBc : log Bc ≤ g * h := hBcg

  have hR₀0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hU1 : (1 : ℝ) ≤ R₀ * s := one_le_mul_of_one_le_of_one_le (by linarith) hsr
  have hR₀1 : (1 : ℝ) ≤ R₀ := by linarith
  have hhU : (h : ℝ) ≤ R₀ * s := hhR₀r.trans (le_mul_of_one_le_right hR₀0 hsr)
  have hsU : (s : ℝ) ≤ R₀ * s := le_mul_of_one_le_left (by linarith) hR₀1
  have hshU : (s : ℝ) * h ≤ R₀ * s := by
    rw [mul_comm (R₀ : ℝ)]; exact mul_le_mul_of_nonneg_left hhR₀r (by linarith)
  have hRL : (R₀ : ℝ) * t ^ (m + 1) * L ≤ R₀ * s := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLr hR₀0
  have ht1m : (t : ℝ) ≤ (t : ℝ) ^ (m + 1) := by
    calc (t : ℝ) = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hR₁r : ((R₀ * t : ℕ) : ℝ) = R₀ * t := by push_cast; ring
  have hR₁R : ((R₀ * t : ℕ) : ℝ) ≤ R₀ * t ^ (m + 1) := by
    rw [hR₁r]; exact mul_le_mul_of_nonneg_left ht1m hR₀0
  have hR₁1 : 1 ≤ R₀ * t := Nat.mul_pos (by omega) (by omega)
  have hR₁L : ((R₀ * t : ℕ) : ℝ) * L ≤ R₀ * s :=
    (mul_le_mul_of_nonneg_right hR₁R (by linarith)).trans hRL
  have hRbig : 2 * (h : ℝ) + 1 ≤ R₀ * t ^ (m + 1) := by
    have h4 : (4 : ℝ) * t ≤ t ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right htm (by linarith)
    have := mul_le_mul hhR₀r (show (8 : ℝ) ≤ t ^ (m + 1) by linarith) (by norm_num) hR₀0
    linarith
  have hW0 : (0 : ℝ) ≤ (N + 1) * L * Bℓ := by positivity

  have hV := liouV_le (D := D) (N := N) (La := La) (L := L) (h := h) (R₁ := R₀ * t) (T := s)
    (P := P) (Bd := Bd) (Hα := Hα) (Hβ := Hβ) hL1 hP hΛ1 hlogs hlogL hlogLa
  have hV3 : log (V3 (R₀ * t) La h : ℝ) ≤ 2 * (R₀ : ℝ) * ((a + 1) * log 2 + 8) := by
    rw [hR₀t, hLa, hR₀k]; exact log_V3_step_le hh
  have T9 : (s : ℝ) * log (V3 (R₀ * t) La h) ≤ 2 * ((a + 1) * log 2 + 8) * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hV3 (by linarith : (0 : ℝ) ≤ s)
    linarith

  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hcP := cP6_nonneg N (CK := CK) hGa
  have T1 : ((N : ℝ) + 3) * (g * h) ≤ (N + 3) * g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hhU (by positivity : (0 : ℝ) ≤ (N + 3) * g); linarith
  have T2 : log (P : ℝ) ≤ 2 * g * cP6 N CK Ga * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hF3r (by positivity : (0 : ℝ) ≤ g * cP6 N CK Ga)
    linarith
  have T3 : (s : ℝ) * (g * h) ≤ g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hshU hg0; linarith
  have hRL4 : ∀ X : ℝ, X ≤ R₀ * t ^ (m + 1) →
      (X + La + h + 2) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * s) := by
    intro X hX
    have e1 : X + La + h + 2 ≤ 2 * (R₀ * t ^ (m + 1)) := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : (X + La + h + 2) * (L + 1) ≤ 2 * (R₀ * t ^ (m + 1)) * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 4 * log 2)
    linarith
  have T4 := hRL4 _ le_rfl
  have T8 : (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * s) := by
    have := hRL4 _ hR₁R
    have e : (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2 ≤
        (((R₀ * t : ℕ) : ℝ) + La + h + 2) * (L + 1) * log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hl2.le
    linarith
  have T5 : (R₀ : ℝ) * t ^ (m + 1) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have T5' : ((R₀ * t : ℕ) : ℝ) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hR₁L (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have T6 : (s : ℝ) * Bd ≤ Bd * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hsU hBd; linarith
  have T10 : ((R₀ * t : ℕ) : ℝ) * L * Hα ≤ Hα * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hR₁L hHα; linarith
  have T11 : (s : ℝ) * Hβ ≤ g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hHβ (by linarith : (0 : ℝ) ≤ s); linarith
  have T7 : (D : ℝ) * ((N + 3) * (g * h) + log P + 5 * s * (g * h) +
      s * log (V3 (R₀ * t) La h) + (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2) ≤
      D * (((N + 3) * g + 2 * g * cP6 N CK Ga + 5 * g + 2 * ((a + 1) * log 2 + 8) +
        4 * log 2) * (R₀ * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg D)
  have hU0 : (0 : ℝ) < R₀ * s := by linarith
  have HN1U := mul_lt_mul_of_pos_left HN1 hU0
  simp only [Q6, cP6] at HN1U T2 T7
  have hDg : (0 : ℝ) ≤ D * g * (R₀ * s) := by positivity
  have hlU : (0 : ℝ) ≤ log 2 * (R₀ * s) := by positivity
  have hlU' : log 2 ≤ log 2 * (R₀ * s) := le_mul_of_one_le_right hl2.le hU1

  have hM := log_supB_le (N := N) (La := La) (L := L) (h := h) (T := s) (P := P) (Bc := Bc)
    (R := (R₀ : ℝ) * t ^ (m + 1)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hP hL1 hB
    (by positivity) hW0 hΛ1 hlogs hlogL hlogLa hlogBc
  have hN1 : log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
      liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < R₀ * s * (m * log t - log 4) := by
    rw [hlog4, hlogt]
    linarith only [hM, hV, T1, T2, T3, T4, T5, T6, T9, T10, T11, T7, HN1U, hDg, hlU, hlU']
  refine ⟨hN1, ?_, ?_⟩
  ·
    have hE := log_epsB_le (N := N) (La := La) (L := L) (h := h) (T := 2 * s) (R₁ := R₀ * t)
      (P := P) (Bc := Bc) (Wb := (N + 1) * L * Bℓ) (δ' := δ') (Λ := g * h) hP hL1 hR₁1 hB hW0
      hδ hlogL hlogLa
    have hSt := log_stBound_le (La := La) (L := L) (h := h) (T := 2 * s) (Bc := Bc)
      (R := ((R₀ * t : ℕ) : ℝ)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hL1 hB (Nat.cast_nonneg _)
      hΛ1 hlog2s hlogL hlogBc
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
    rw [h2s] at hSt
    have T4' := hRL4 _ hR₁R
    have hMb1 : 1 ≤ supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) := by
      have hc : (1 : ℝ) ≤ (box3 N La L).card := by
        rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast hP) (one_le_stBound _ _ _ _ hB (by positivity)))
    have hlogMb := log_nonneg hMb1
    have e1 : (s : ℝ) * log ((N : ℝ) + 1) ≤ log ((N : ℝ) + 1) * (R₀ * s) := by
      have := mul_le_mul_of_nonneg_right hsU (log_nonneg
        (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
      linarith
    have e2 : log (s : ℝ) ≤ R₀ * s := by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s); linarith
    have e3 : ((s : ℝ) + 1) * log R₀ ≤ 2 * (R₀ * s) := by
      have h1 : log (R₀ : ℝ) ≤ R₀ := log_le_self hR₀0
      have h2 : 0 ≤ log (R₀ : ℝ) := log_nonneg (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ s + 1)
      have h4 := mul_le_mul_of_nonneg_right hsr hR₀0
      linarith
    have hC0 : 0 ≤ Cδ6 N m a CK Ga g Bℓ := by
      unfold Cδ6
      have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
        (1 : ℝ) ≤ (N : ℝ) + 1)
      positivity
    have hUC : (R₀ : ℝ) * s * Cδ6 N m a CK Ga g Bℓ ≤ R₀ * k * Cδ6 N m a CK Ga g Bℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hskr hR₀0) hC0
    have Hδ' : log δ' + R₀ * k * Cδ6 N m a CK Ga g Bℓ ≤ 0 := by rw [hR₀k]; exact Hδ
    simp only [Cδ6, cP6] at hUC Hδ'
    rw [hlog8, hlogt, hlog4]
    rw [hlog4, hlogt] at hN1
    linarith only [hE, hSt, T1, T2, T3, T4', T5', hR₁L, hN1, hlogMb, e1, e2, e3, hUC, Hδ', hU1,
      hlU]
  ·
    set Y : ℝ := R₀ * k
    have hY : (R₀ : ℝ) * s ≤ Y := mul_le_mul_of_nonneg_left hskr hR₀0
    have hC1 : 1 ≤ Cδ6 N m a CK Ga g Bℓ := by
      unfold Cδ6
      have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
        (1 : ℝ) ≤ (N : ℝ) + 1)
      have : (0 : ℝ) ≤ (N + 19 + 2 * cP6 N CK Ga) * g := by positivity
      have : (0 : ℝ) ≤ (2 * m + 1) * a * log 2 := by positivity
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) hBℓ]
    have Hδ' : log δ' + Y * Cδ6 N m a CK Ga g Bℓ ≤ 0 := by
      simp only [Y]; rw [hR₀k]; exact Hδ
    have hY0 : 0 ≤ Y := by linarith
    have hδle : δ' ≤ exp (-Y) := by
      rw [← exp_log hδ]
      have := le_mul_of_one_le_right hY0 hC1
      exact exp_le_exp.mpr (by linarith)
    have hYe : Y * exp (-Y) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp Y]
    calc ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ Y * δ' :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ ≤ Y * exp (-Y) := mul_le_mul_of_nonneg_left hδle hY0
      _ ≤ 1 := hYe

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma7Numerics.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset

namespace Matveev.Baker

lemma le_exp_of_log_le {X B : ℝ} (hX : 0 < X) (h : log X ≤ B) : X ≤ exp B := by
  rw [← exp_log hX]; exact exp_le_exp.mpr h

lemma log_fracScale_le {N e h L l δ : ℕ} {G : ℝ} (hδ : 0 < δ) (hδG : (δ : ℝ) ≤ G) :
    log (fracScale N e h L l δ : ℝ) ≤
      (L + 1) * ((e + 1) * h * log 2) + (N + 1) * (l * L) * log G := by
  have hT : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
  have hT0 : (0 : ℝ) < twoFact h := by exact_mod_cast twoFact_pos h
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  unfold fracScale
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  have h1 : log (twoFact h : ℝ) ≤ h * log 2 := by
    rw [← log_pow]; exact log_le_log hT0 hT
  have h2 : log (δ : ℝ) ≤ log G := log_le_log hδ0 hδG
  have hl2 := log_two_pos'
  push_cast
  have e1 : ((L : ℝ) + 1) * (h * (e * log 2) + log (twoFact h)) ≤
      (L + 1) * ((e + 1) * h * log 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have e2 : ((N : ℝ) + 1) * (l * L) * log δ ≤ (N + 1) * (l * L) * log G :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

lemma log_fracA_le (e h l La L : ℕ) :
    log (fracA e h l La L) ≤
      (L + 1) * (log 2 * (e * h + h + ((l : ℝ) / 2 ^ e + La + 1) + h + 1)) := by
  unfold fracA
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  have hc : (⌈(l : ℝ) / 2 ^ e + La⌉₊ : ℝ) ≤ (l : ℝ) / 2 ^ e + La + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hl2 := log_two_pos'
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

noncomputable def Z9 (N : ℕ) (Dp e L Yc k g cP Ga : ℝ) : ℝ :=
  ((L + 1) * ((e + 1) * log 2) + (N + 1) * (Yc * L) * log Ga) +
    Dp * ((N + 3) * g + g * k * cP + (L + 1) * (log 2 * (e + 5 + Yc / k)) +
      (N + 1) * (Yc * L) * log Ga)

noncomputable def CE9 (N : ℕ) (L T ρ m a k g cP Bℓ : ℝ) : ℝ :=
  log 2 + T * log (N + 1) + (N + 3) * g + g * k * cP + 8 * T * g +
    ρ * L * (8 * log 2 + (N + 1) * Bℓ + 1) + 2 + T + ρ + T * ρ +
    T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2))

noncomputable def CF9 (N : ℕ) (L Yc k g cP Bℓ : ℝ) : ℝ :=
  (N + 3) * g + g * k * cP + (Yc / k + 4) * ((L + 1) * log 2) + Yc / k * ((N + 1) * L * Bℓ) +
    log 2 + Yc / k * L

lemma log_three_lt_two : log (3 : ℝ) < 2 := by
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num); linarith

set_option maxHeartbeats 2000000 in

theorem lemma7_numerics {N D a m h J Yc l P δa : ℕ} {La L T R₀ t e k : ℕ}
    (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hT : T = 2 ^ (a * mexp N m - J)) (hR₀ : R₀ = h * 2 ^ (a * J)) (ht : t = 2 ^ a)
    (he : e = a * mexp N m) (hk : k = 2 ^ e)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ1 : 1 ≤ J) (hJ : J ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h)
    {Bc Bℓ g δ' CK Ga : ℝ} (hδa : 0 < δa) (hδGa : (δa : ℝ) ≤ Ga) (hg : 1 ≤ g) (hB : 1 ≤ Bc)
    (hBcg : log Bc ≤ g * h) (hBℓ : 0 ≤ Bℓ) (hP : 1 ≤ P)
    (hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga) (hGa : 1 ≤ Ga)
    (hl : l ≤ h * Yc) (hYc : (Yc : ℝ) ≤ (k : ℝ) * 2 ^ (a * (J + 1)))
    (HN9 : Z9 N ((D * (k * D) ^ (N + 1) : ℕ) : ℝ) e L Yc k g (cP6 N CK Ga) Ga +
        (N + 3) * g + g * k * cP6 N CK Ga + 2 <
      (2 : ℝ) ^ (a * J) * T * (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ))
    (hδ : 0 < δ')
    (Hδ9 : log δ' + h * (Z9 N ((D * (k * D) ^ (N + 1) : ℕ) : ℝ) e L Yc k g (cP6 N CK Ga) Ga +
        CE9 N L T ((2 : ℝ) ^ (a * J)) m a k g (cP6 N CK Ga) Bℓ +
        CF9 N L Yc k g (cP6 N CK Ga) Bℓ + 4) ≤ 0) :
    fracScale N e h L l δa * (smallFracBound N La L h T T t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (D * (k * D) ^ (N + 1)) < 1 ∧
    (R₀ : ℝ) * L * δ' ≤ 1 ∧ (l : ℝ) / k ≤ R₀ * t ∧ (l : ℝ) / k * L * δ' ≤ 1 := by

  obtain ⟨hLk, hTk, -, htL, -⟩ := params_nat (N := N) (K := J - 1) h ha hm (by omega)
  rw [show J - 1 + 1 = J by omega] at hTk htL
  rw [← hL] at hLk htL
  rw [← hT] at hTk htL
  rw [← ht] at htL
  rw [← he, ← hk] at hLk hTk
  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_two_pow
  have hT1 : 1 ≤ T := hT ▸ Nat.one_le_two_pow
  have ht2 : 2 ≤ t := ht ▸ (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
  have hhR₀ : h ≤ R₀ := hR₀ ▸ Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)

  set ρ : ℝ := (2 : ℝ) ^ (a * J) with hρ
  set D' : ℕ := D * (k * D) ^ (N + 1) with hD'
  set cP := cP6 N CK Ga with hcPdef
  have hcP : 0 ≤ cP := cP6_nonneg N hGa
  have hl2 := log_two_pos'
  have hl21 := log_two_lt_one
  have hρ1 : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hR₀ρ : (R₀ : ℝ) = h * ρ := by rw [hR₀, hρ]; push_cast; ring
  have hkr : (k : ℝ) = 2 ^ (a * mexp N m) := by rw [hk, he]; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by rw [hkr]; exact one_le_pow₀ (by norm_num)
  have hLkr : (L : ℝ) + 1 ≤ k := by exact_mod_cast hLk
  have hTkr : (T : ℝ) ≤ k := by exact_mod_cast hTk
  have htLr : (t : ℝ) ^ (m + 1) * L ≤ T := by exact_mod_cast htL
  have hlogk : log (k : ℝ) ≤ h := by rw [hkr, log_pow]; exact hkh
  have her : (e : ℝ) * log 2 ≤ h := by
    have : (e : ℝ) = ((a * mexp N m : ℕ) : ℝ) := by rw [he]
    rw [this]; exact hkh
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hlogt : log (t : ℝ) = a * log 2 := by rw [ht]; push_cast; rw [log_pow]
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hLkr).trans hlogk).trans hgh
  have hlogLa : log ((La : ℝ) + 1) ≤ g * h := by
    rw [hLar]; exact (log_le_self (by linarith)).trans hgh
  have hlogT : log (T : ℝ) ≤ g * h := ((log_le_log (by linarith) hTkr).trans hlogk).trans hgh
  have hlr : (l : ℝ) ≤ h * Yc := by exact_mod_cast hl
  have hYc0 : (0 : ℝ) ≤ Yc := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  have hlk : (l : ℝ) / k ≤ h * (Yc / k) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hlr hk0.le
  have hlk0 : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
  have hGa0 : 0 ≤ log Ga := log_nonneg hGa
  have hDp0 : (0 : ℝ) ≤ D' := Nat.cast_nonneg _

  have hR₀0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hRL : (R₀ : ℝ) * t ^ (m + 1) * L ≤ R₀ * T := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLr hR₀0
  have ht1m : (t : ℝ) ≤ (t : ℝ) ^ (m + 1) := by
    calc (t : ℝ) = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hhR₀r : (h : ℝ) ≤ R₀ := by exact_mod_cast hhR₀
  have hRbig : 2 * (h : ℝ) + 1 ≤ R₀ * t ^ (m + 1) := by
    have h4 : (4 : ℝ) * t ≤ t ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right htm (by linarith)
    have := mul_le_mul hhR₀r (show (8 : ℝ) ≤ t ^ (m + 1) by linarith) (by norm_num) hR₀0
    linarith
  have hW0 : (0 : ℝ) ≤ (N + 1) * L * Bℓ := by positivity

  set Zs : ℝ := (L + 1) * ((e + 1) * log 2) + (N + 1) * (Yc * L) * log Ga with hZs
  set Zh : ℝ := (N + 3) * g + g * k * cP + (L + 1) * (log 2 * (e + 5 + Yc / k)) +
    (N + 1) * (Yc * L) * log Ga with hZh
  have hS : log (fracScale N e h L l δa : ℝ) ≤ h * Zs := by
    refine (log_fracScale_le hδa hδGa).trans ?_
    have e1 : ((N : ℝ) + 1) * (l * L) * log Ga ≤ (N + 1) * ((h * Yc) * L) * log Ga := by gcongr
    rw [hZs]; linarith only [e1]
  have hH : log (fracHouse N e h l La L P Ga) ≤ h * Zh := by
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hA1 := one_le_fracA e h l La L
    unfold fracHouse
    rw [log_mul hc.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    have e1 := log_card_box3_le (N := N) hlogLa hlogL
    have e2 := log_fracA_le e h l La L
    have hke : (2 : ℝ) ^ e = k := by rw [hk]; push_cast; ring
    rw [hke] at e2
    have e3 : (L + 1) * (log 2 * (e * h + h + ((l : ℝ) / k + La + 1) + h + 1)) ≤
        h * ((L + 1) * (log 2 * (e + 5 + Yc / k))) := by
      have : (e : ℝ) * h + h + ((l : ℝ) / k + La + 1) + h + 1 ≤ h * (e + 5 + Yc / k) := by
        linarith only [hlk, hLar, hhr]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hl2.le)
        (by positivity : (0 : ℝ) ≤ L + 1)
      linarith
    have e4 : (((N + 1) * (l * L) : ℕ) : ℝ) * log Ga ≤ h * ((N + 1) * (Yc * L) * log Ga) := by
      push_cast
      have : ((N : ℝ) + 1) * (l * L) * log Ga ≤ (N + 1) * ((h * Yc) * L) * log Ga := by gcongr
      linarith
    have e5 : log (P : ℝ) ≤ h * (g * k * cP) := by rw [hkr]; linarith
    have e6 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
    rw [hZh]; linarith only [e1, e2, e3, e4, e5, e6]
  have hH1 : 1 ≤ fracHouse N e h l La L P Ga := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_mul_of_one_le_of_one_le (one_le_fracA _ _ _ _ _)
        (one_le_pow₀ hGa)))
  have hC0 : (0 : ℝ) < fracScale N e h L l δa := by
    have : 0 < fracScale N e h L l δa := by
      unfold fracScale
      exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos e))
        (twoFact_pos h))) (Nat.pow_pos hδa)
    exact_mod_cast this
  have hLiou : (fracScale N e h L l δa : ℝ) * fracHouse N e h l La L P Ga ^ D' ≤
      exp (h * Z9 N (D' : ℝ) e L Yc k g cP Ga) := by
    have e1 := le_exp_of_log_le hC0 hS
    have e2 : fracHouse N e h l La L P Ga ^ D' ≤ exp (D' * (h * Zh)) := by
      rw [← exp_log (by positivity : 0 < fracHouse N e h l La L P Ga ^ D'), log_pow]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hDp0)
    calc _ ≤ exp (h * Zs) * exp (D' * (h * Zh)) :=
          mul_le_mul e1 e2 (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; unfold Z9; rw [← hZs, ← hZh]; ring

  set Z := Z9 N (D' : ℝ) e L Yc k g cP Ga with hZdef
  set CE := CE9 N L T ρ m a k g cP Bℓ with hCEdef
  set CF := CF9 N L Yc k g cP Bℓ with hCFdef
  have hN1 : 0 ≤ log ((N : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hZ0 : 0 ≤ Z := by rw [hZdef]; unfold Z9; positivity
  have hCE0 : 0 ≤ CE := by rw [hCEdef]; unfold CE9; positivity
  have hCF0 : 0 ≤ CF := by rw [hCFdef]; unfold CF9; positivity
  have hlogP' : log (P : ℝ) ≤ h * (g * k * cP) := by rw [hkr]; linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hlog3 := log_three_lt_two
  have hU : (R₀ : ℝ) * T = h * (ρ * T) := by rw [hR₀ρ]; ring

  set Mb := supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) with hMb
  have hM := log_supB_le (N := N) (La := La) (L := L) (h := h) (T := 0) (P := P) (Bc := Bc)
    (R := (R₀ : ℝ) * t ^ (m + 1)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hP hL1 hB
    (by positivity) hW0 hΛ1 (by simp; linarith) hlogL hlogLa hBcg
  push_cast at hM
  have hMb1 : 1 ≤ Mb := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_stBound _ _ _ _ hB (by positivity)))
  have hRL4 : ∀ X : ℝ, X ≤ R₀ * t ^ (m + 1) →
      (X + La + h + 2) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * T) := by
    intro X hX
    have e1 : X + La + h + 2 ≤ 2 * (R₀ * t ^ (m + 1)) := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : (X + La + h + 2) * (L + 1) ≤ 2 * (R₀ * t ^ (m + 1)) * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 4 * log 2)
    linarith
  have T4 := hRL4 _ le_rfl
  have T5 : (R₀ : ℝ) * t ^ (m + 1) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * T) := by
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have hq0 : (0 : ℝ) < 4 / (t : ℝ) ^ m := by positivity
  set A₁ := Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * T) with hA₁
  have hA₁0 : 0 < A₁ := by rw [hA₁]; have : (0 : ℝ) < Mb := by linarith
                           positivity
  have hlogA₁ : log A₁ = log Mb + R₀ * T * (2 * log 2 - m * (a * log 2)) := by
    rw [hA₁, log_mul (by linarith) (by positivity), log_pow, log_div (by norm_num) (by positivity),
      log_pow, hlog4, hlogt]
    push_cast; ring
  have HN9h := mul_lt_mul_of_pos_left HN9 hh0
  have hE1 : h * Z + log A₁ < -log 3 := by
    rw [hlogA₁]
    have e1 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
    have e2 : (R₀ : ℝ) * T * (2 * log 2 - m * (a * log 2)) =
        h * (ρ * T * (2 * log 2 - m * (a * log 2))) := by rw [hU]; ring
    have e3 : 4 * log 2 * (R₀ * T) = h * (ρ * T * (4 * log 2)) := by rw [hU]; ring
    have e4 : (N + 1) * Bℓ * (R₀ * T) = h * (ρ * T * ((N + 1) * Bℓ)) := by rw [hU]; ring
    have e5 : h * (ρ * T * (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ)) =
        h * (ρ * T * (m * (a * log 2))) - h * (ρ * T * (6 * log 2)) -
          h * (ρ * T * ((N + 1) * Bℓ)) := by ring
    linarith only [hM, T4, T5, hlogP', HN9h, e1, e2, e3, e4, e5, hhr, hlog3]

  set ε := epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' with hεdef
  have hR₀1 : 1 ≤ R₀ := le_trans hh hhR₀
  have hε := log_epsB_le (N := N) (La := La) (L := L) (h := h) (T := T) (R₁ := R₀) (P := P)
    (Bc := Bc) (Wb := (N + 1) * L * Bℓ) (δ' := δ') (Λ := g * h) hP hL1 hR₀1 hB hW0 hδ hlogL
    hlogLa
  have hSt := log_stBound_le (La := La) (L := L) (h := h) (T := T) (Bc := Bc) (R := (R₀ : ℝ))
    (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hL1 hB hR₀0 hΛ1 hlogT hlogL hBcg
  have hε0 : 0 < ε := by
    rw [hεdef]; unfold epsB
    have hS1 := one_le_stBound La L h T hB (R := (R₀ : ℝ)) (mul_nonneg hR₀0 hW0)
      (Wb := (N + 1) * L * Bℓ)
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have : (0 : ℝ) < stBound La L h T Bc R₀ ((N + 1) * L * Bℓ) := by linarith
    have : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
    positivity
  set c8 : ℝ := 8 * exp 1 * (t : ℝ) ^ (m + 1) with hc8
  set A₂ := 2 * (((N : ℝ) + 1) ^ T * ε * T * R₀ * (R₀ * c8 ^ R₀) ^ T) with hA₂
  have hR₀pos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
  have hlogA₂ : log A₂ = log 2 + (T * log ((N : ℝ) + 1) + log ε + log T + log R₀ +
      T * (log R₀ + R₀ * (3 * log 2 + 1 + (m + 1) * (a * log 2)))) := by
    have hlc : log c8 = 3 * log 2 + 1 + (m + 1) * (a * log 2) := by
      rw [hc8, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
        log_exp, log_pow, hlog8, hlogt]
      push_cast; ring
    rw [hA₂, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_mul (by positivity) (by positivity), log_pow, hlc]
  have f6 : ((R₀ : ℝ) + La + h + 2) * (L + 1) * log 2 ≤ h * (8 * log 2 * ρ * L) := by
    have e1 : (R₀ : ℝ) + La + h + 2 ≤ 4 * R₀ := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : ((R₀ : ℝ) + La + h + 2) * (L + 1) ≤ 4 * R₀ * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have e4 : 4 * (R₀ : ℝ) * (2 * L) * log 2 = h * (8 * log 2 * ρ * L) := by rw [hR₀ρ]; ring
    linarith
  have f1 : (T : ℝ) * log ((N : ℝ) + 1) ≤ h * (T * log ((N : ℝ) + 1)) :=
    le_mul_of_one_le_left (by positivity) hhr
  have f2 : log (T : ℝ) ≤ h * T := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ T) hhr
    linarith
  have f3 : log (R₀ : ℝ) ≤ h * ρ := by rw [← hR₀ρ]; exact log_le_self hR₀0
  have f4 : (T : ℝ) * log R₀ ≤ h * (T * ρ) := by
    have := mul_le_mul_of_nonneg_left f3 (by linarith : (0 : ℝ) ≤ T); linarith
  have f5 : (T : ℝ) * (R₀ * (3 * log 2 + 1 + (m + 1) * (a * log 2))) =
      h * (T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2))) := by rw [hR₀ρ]; ring
  have f7 : (R₀ : ℝ) * ((N + 1) * L * Bℓ) = h * (ρ * L * ((N + 1) * Bℓ)) := by rw [hR₀ρ]; ring
  have f8 : (R₀ : ℝ) * L = h * (ρ * L) := by rw [hR₀ρ]; ring
  have f9 : log 2 ≤ h * log 2 := le_mul_of_one_le_left hl2.le hhr
  have f11 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
  have f12 : 8 * (T : ℝ) * (g * h) = h * (8 * T * g) := by ring
  have hE2 : log A₂ ≤ log δ' + h * CE := by
    rw [hlogA₂, hCEdef]
    unfold CE9
    linarith only [hε, hSt, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f12, hlogP', hhr]

  have hE3 : fracErrBound N La L h k l P Bℓ δ' ≤ δ' * exp (h * CF) := by
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hcard := log_card_box3_le (N := N) hlogLa hlogL
    set x : ℝ := (l : ℝ) / k * L with hx
    have hx0 : 0 ≤ x := by positivity
    have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
    set E : ℕ := (⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1) with hE
    set F : ℝ := (l : ℝ) / k * ((N + 1) * L * Bℓ) with hF
    have hY : (box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x) ≤
        exp (log ((box3 N La L).card : ℝ) + log P + E * log 2 + F + log 2 + x) := by
      have h2E : (2 : ℝ) ^ E = exp (E * log 2) := by
        rw [← log_pow, exp_log (by positivity)]
      have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
      rw [exp_add, exp_add, exp_add, exp_add, exp_add, exp_log hc, exp_log hP0,
        exp_log (by norm_num : (0 : ℝ) < 2), ← h2E]
      have hb : (0 : ℝ) ≤ (box3 N La L).card * P * 2 ^ E * exp F * 2 := by positivity
      calc (box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x)
          = ((box3 N La L).card * P * 2 ^ E * exp F * 2) * x := by ring
        _ ≤ ((box3 N La L).card * P * 2 ^ E * exp F * 2) * exp x :=
            mul_le_mul_of_nonneg_left hxe hb
    have hEb : (E : ℝ) * log 2 ≤ h * ((Yc / k + 4) * ((L + 1) * log 2)) := by
      have hceil : (⌈(l : ℝ) / k⌉₊ : ℝ) ≤ (l : ℝ) / k + 1 :=
        (Nat.ceil_lt_add_one hlk0).le
      have e1 : (⌈(l : ℝ) / k⌉₊ : ℝ) + La + h + 1 ≤ h * (Yc / k + 4) := by
        have : (0 : ℝ) ≤ h * (Yc / k) := by positivity
        linarith
      rw [hE]; push_cast
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1
        (by positivity : (0 : ℝ) ≤ L + 1)) hl2.le
      linarith
    have hFb : F ≤ h * (Yc / k * ((N + 1) * L * Bℓ)) := by
      rw [hF]
      have := mul_le_mul_of_nonneg_right hlk hW0
      linarith
    have hxb : x ≤ h * (Yc / k * L) := by
      rw [hx]
      have := mul_le_mul_of_nonneg_right hlk (by linarith : (0 : ℝ) ≤ L)
      linarith
    have heq : fracErrBound N La L h k l P Bℓ δ' =
        δ' * ((box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x)) := by
      unfold fracErrBound; rw [hx, hE, hF]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (hY.trans (exp_le_exp.mpr ?_)) hδ.le
    rw [hCFdef]; unfold CF9
    linarith only [hcard, hlogP', hEb, hFb, f9, hxb, f11]

  have hδle : log δ' ≤ -(h * (Z + CE + CF + 4)) := by linarith only [Hδ9]
  have h13 : exp (-log 3) = 1 / 3 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have hP1 : exp (h * Z) * A₁ < 1 / 3 := by
    rw [← exp_log hA₁0, ← exp_add, ← h13]; exact exp_lt_exp.mpr hE1
  have hP2 : exp (h * Z) * A₂ < 1 / 3 := by
    have hA₂0 : 0 < A₂ := by rw [hA₂]; positivity
    rw [← exp_log hA₂0, ← exp_add, ← h13]
    refine exp_lt_exp.mpr ?_
    have h0 : 0 ≤ h * CF := by positivity
    have h1 : h * (Z + CE + CF + 4) = h * Z + h * CE + h * CF + 4 * h := by ring
    linarith only [hE2, hδle, h0, h1, hhr, hlog3]
  have hP3 : exp (h * Z) * fracErrBound N La L h k l P Bℓ δ' < 1 / 3 := by
    calc exp (h * Z) * fracErrBound N La L h k l P Bℓ δ'
        ≤ exp (h * Z) * (δ' * exp (h * CF)) :=
          mul_le_mul_of_nonneg_left hE3 (exp_pos _).le
      _ = exp (h * Z + log δ' + h * CF) := by
          rw [exp_add, exp_add, exp_log hδ]; ring
      _ < 1 / 3 := by
          rw [← h13]; refine exp_lt_exp.mpr ?_
          have h0 : 0 ≤ h * CE := by positivity
          have h1 : h * (Z + CE + CF + 4) = h * Z + h * CE + h * CF + 4 * h := by ring
          linarith only [hδle, h0, h1, hhr, hlog3]
  have hErr0 : 0 ≤ fracErrBound N La L h k l P Bℓ δ' := by
    unfold fracErrBound; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : smallFracBound N La L h T T t m R₀ P Bc Bℓ δ' = A₁ + A₂ := by
      unfold smallFracBound; rfl
    rw [hsum]
    have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
    calc (fracScale N e h L l δa : ℝ) * (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') *
          fracHouse N e h l La L P Ga ^ D'
        = ((fracScale N e h L l δa : ℝ) * fracHouse N e h l La L P Ga ^ D') *
            (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') := by ring
      _ ≤ exp (h * Z) * (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') :=
          mul_le_mul_of_nonneg_right hLiou (by positivity)
      _ = exp (h * Z) * A₁ + exp (h * Z) * A₂ +
            exp (h * Z) * fracErrBound N La L h k l P Bℓ δ' := by ring
      _ < 1 := by linarith only [hP1, hP2, hP3]
  ·
    have hY : (R₀ : ℝ) * L ≤ h * CE := by
      rw [f8, hCEdef]; unfold CE9
      have : 0 ≤ ρ * L * (8 * log 2 + (N + 1) * Bℓ) := by positivity
      have h1 : ρ * L ≤ CE9 N L T ρ m a k g cP Bℓ := by
        unfold CE9
        have : (0 : ℝ) ≤ log 2 + T * log ((N : ℝ) + 1) + (N + 3) * g + g * k * cP + 8 * T * g +
            2 + T + ρ + T * ρ + T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2)) := by positivity
        have : ρ * L * (8 * log 2 + (N + 1) * Bℓ + 1) =
            ρ * L * (8 * log 2 + (N + 1) * Bℓ) + ρ * L := by ring
        linarith
      unfold CE9 at h1
      exact mul_le_mul_of_nonneg_left h1 hh0.le
    have hδ1 : δ' ≤ exp (-(h * CE)) := by
      rw [← exp_log hδ]; refine exp_le_exp.mpr ?_
      have : 0 ≤ h * Z := by positivity
      have : 0 ≤ h * CF := by positivity
      linarith
    have hye : h * CE * exp (-(h * CE)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h * CE)]
    calc (R₀ : ℝ) * L * δ' ≤ h * CE * δ' := mul_le_mul_of_nonneg_right hY hδ.le
      _ ≤ h * CE * exp (-(h * CE)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ 1 := hye
  ·
    have hYk : (Yc : ℝ) / k ≤ ρ * t := by
      rw [div_le_iff₀ hk0, ht, hρ]
      push_cast
      calc (Yc : ℝ) ≤ k * 2 ^ (a * (J + 1)) := hYc
        _ = 2 ^ (a * J) * 2 ^ a * k := by rw [mul_add, mul_one, pow_add]; ring
    calc (l : ℝ) / k ≤ h * (Yc / k) := hlk
      _ ≤ h * (ρ * t) := mul_le_mul_of_nonneg_left hYk hh0.le
      _ = R₀ * t := by rw [hR₀ρ]; ring
  ·
    have hY : (l : ℝ) / k * L ≤ h * CF := by
      have h1 : (Yc : ℝ) / k * L ≤ CF := by
        rw [hCFdef]; unfold CF9
        have : (0 : ℝ) ≤ (N + 3) * g + g * k * cP + (Yc / k + 4) * ((L + 1) * log 2) +
            Yc / k * ((N + 1) * L * Bℓ) + log 2 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right hlk (by linarith : (0 : ℝ) ≤ L)
      have := mul_le_mul_of_nonneg_left h1 hh0.le
      linarith
    have hδ1 : δ' ≤ exp (-(h * CF)) := by
      rw [← exp_log hδ]; refine exp_le_exp.mpr ?_
      have : 0 ≤ h * Z := by positivity
      have : 0 ≤ h * CE := by positivity
      linarith
    have hye : h * CF * exp (-(h * CF)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h * CF)]
    calc (l : ℝ) / k * L * δ' ≤ h * CF * δ' := mul_le_mul_of_nonneg_right hY hδ.le
      _ ≤ h * CF * exp (-(h * CF)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ 1 := hye

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma6.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset Height NumberField

namespace Matveev.Baker

lemma siegelP_bound {N a m h La L : ℕ} {Ga Gb CK g : ℝ} (hLa : La = h - 1)
    (hL : L = 2 ^ (a * (mexp N m - 2 * m))) (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g) (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb)
    (hGbg : log Gb ≤ g * h) :
    1 ≤ ((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (CK * houseBound3 N Ga Gb La L h h (2 ^ (a * mexp N m))) ∧
    log (((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (CK * houseBound3 N Ga Gb La L h h (2 ^ (a * mexp N m)))) ≤
      g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga := by
  obtain ⟨hLk, -, -, -, -⟩ := params_nat (N := N) (K := 0) h ha hm (by
    have : a ≤ a * (m - 1) := Nat.le_mul_of_pos_right a (by omega)
    omega)
  rw [← hL] at hLk
  have hkk : (((2 ^ (a * mexp N m) : ℕ)) : ℝ) = (2 : ℝ) ^ (a * mexp N m) := by push_cast; ring
  rw [← hkk]
  set k : ℕ := 2 ^ (a * mexp N m) with hk
  set HB := houseBound3 N Ga Gb La L h h k with hHB
  have hHB1 : 1 ≤ HB := one_le_houseBound3 hGa hGb La L h h k
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hkr : ((L : ℝ) + 1) ≤ k := by exact_mod_cast hLk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hlogk : log (k : ℝ) ≤ h := by rw [hk]; push_cast; rw [log_pow]; exact hkh
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hkr).trans hlogk).trans hgh
  have hlogk' : log (k : ℝ) ≤ g * h := hlogk.trans hgh
  have hmax1 : 1 ≤ max 1 (CK * HB) := le_max_left _ _
  refine ⟨?_, ?_⟩
  · rw [hLar]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hhr (one_le_pow₀ (by linarith))) hmax1
  have hmaxle : max 1 (CK * HB) ≤ max 1 CK * HB :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hHB1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hlogmax : log (max 1 (CK * HB)) ≤ log (max 1 CK) + log HB := by
    rw [← log_mul (by positivity) (by linarith)]
    exact log_le_log (by linarith) hmaxle
  have hHBb := log_houseBound3_le (N := N) (La := La) (L := L) (h := h) (R := h) (T := k)
    (Λ := g * h) hGa hGb hΛ1 hlogk' hlogL hGbg
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'

  have hV : log (V3 h La h : ℝ) ≤ 18 * h := by
    have hV0 := log_V3_le h La h (by omega)
    rw [show (La : ℝ) + h = 2 * h - 1 by linarith] at hV0
    have hc0 : (0 : ℝ) < 2 * h - 1 := by linarith
    have hr : ((h : ℝ) + (2 * h - 1)) / (2 * h - 1) ≤ 2 := by
      rw [div_le_iff₀ hc0]; linarith
    have hl := log_le_log (by positivity) hr
    have hl0 : 0 ≤ log (((h : ℝ) + (2 * h - 1)) / (2 * h - 1)) :=
      log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
    have e : (2 * (h : ℝ) - 1) * (log (((h : ℝ) + (2 * h - 1)) / (2 * h - 1)) + 8) ≤
        (2 * h - 1) * 9 := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    linarith
  have hkV : (k : ℝ) * log (V3 h La h) ≤ 18 * (h * k) := by
    have := mul_le_mul_of_nonneg_left hV (by linarith : (0 : ℝ) ≤ k); linarith
  have h3 : ((h : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ 3 * (h * k) := by
    rw [show (h : ℝ) + La + h + 1 = 3 * h by linarith]
    have e1 := mul_le_mul_of_nonneg_left hkr (by positivity : (0 : ℝ) ≤ 3 * h)
    have e2 : 3 * (h : ℝ) * (L + 1) * log 2 ≤ 3 * h * (L + 1) :=
      mul_le_of_le_one_right (by positivity) hl2.le
    linarith
  have hlGa : 0 ≤ log Ga := log_nonneg hGa
  have F1 : g * h ≤ g * h * k := le_mul_of_one_le_right (by linarith) hk1
  have F2 : (h : ℝ) * k ≤ g * h * k := by
    have := mul_le_mul_of_nonneg_right hgh (by linarith : (0 : ℝ) ≤ k); linarith
  have h4 : ((N : ℝ) + 1) * (h * L) * log Ga ≤ (N + 1) * log Ga * (g * h * k) := by
    have e1 : (h : ℝ) * L ≤ g * h * k :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans F2
    have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (N + 1) * log Ga)
    linarith
  have hlc : 0 ≤ log (max 1 CK) := log_nonneg (le_max_left _ _)
  have F3 : log (max 1 CK) ≤ log (max 1 CK) * (g * h * k) :=
    le_mul_of_one_le_right hlc (by linarith)
  have F4 : ((N : ℝ) + 2) * log ((L : ℝ) + 1) ≤ (N + 2) * (g * h * k) :=
    mul_le_mul_of_nonneg_left (hlogL.trans F1) (by positivity)
  have hlogh : log (h : ℝ) ≤ g * h * k := (log_le_self (by linarith)).trans (hgh.trans F1)
  have F5 : 7 * (k : ℝ) * (g * h) = 7 * (g * h * k) := by ring
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    hLar]
  push_cast
  unfold cP6
  linarith

lemma count_ok {N D a m h La L : ℕ} (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hh : 1 ≤ h) (hu : D + N + 2 ≤ a * m) :
    2 * (h * (2 ^ (a * mexp N m) + 1) ^ (N + 1) * D) ≤ (La + 1) * (L + 1) ^ (N + 2) := by
  have hLa1 : La + 1 = h := by omega
  rw [hLa1, hL]
  have hw8 : a * mexp N m = 8 * (N + 1) * (a * m) := by unfold mexp; ring
  have hLe : a * (mexp N m - 2 * m) = a * mexp N m - 2 * (a * m) := by
    rw [Nat.mul_sub, show a * (2 * m) = 2 * (a * m) by ring]
  rw [hLe]
  generalize a * mexp N m = W at *
  generalize a * m = u at *
  have hV' : W - 2 * u = (8 * N + 6) * u := by
    have : 8 * (N + 1) * u = (8 * N + 6) * u + 2 * u := by ring
    omega
  rw [hV']
  have hexp : D + 1 + (W + 1) * (N + 1) ≤ (8 * N + 6) * u * (N + 2) := by
    rw [hw8]; nlinarith [Nat.zero_le (N * u)]
  have h2D : 2 * D ≤ 2 ^ (D + 1) := by
    have := Nat.lt_two_pow_self (n := D); rw [pow_succ]; omega
  have hW1 : (2 ^ W + 1) ^ (N + 1) ≤ 2 ^ ((W + 1) * (N + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := W); omega) _
  calc 2 * (h * (2 ^ W + 1) ^ (N + 1) * D) = h * ((2 * D) * (2 ^ W + 1) ^ (N + 1)) := by ring
    _ ≤ h * (2 ^ (D + 1) * 2 ^ ((W + 1) * (N + 1))) := by gcongr
    _ = h * 2 ^ (D + 1 + (W + 1) * (N + 1)) := by rw [← pow_add]
    _ ≤ h * 2 ^ ((8 * N + 6) * u * (N + 2)) := by gcongr
    _ = h * (2 ^ ((8 * N + 6) * u)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ h * (2 ^ ((8 * N + 6) * u) + 1) ^ (N + 2) := by gcongr; omega

lemma Cδ6_nonneg (N m a : ℕ) {CK Ga g Bℓ : ℝ} (hGa : 1 ≤ Ga) (hg : 0 ≤ g) (hBℓ : 0 ≤ Bℓ) :
    0 ≤ Cδ6 N m a CK Ga g Bℓ := by
  unfold Cδ6
  have := cP6_nonneg N (CK := CK) hGa
  have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] : (1 : ℝ) ≤ (N : ℝ) + 1)
  have := log_two_pos'
  positivity

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ}

theorem lemma6 {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {Bc Bℓ Bd Hα Hβ g δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    {a m h Jmax : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ : Jmax ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g)
    (hBcg : log Bc ≤ g * h) (hGbg : log Gb ≤ g * h) (hHβg : Hβ ≤ g * h)
    (HN1 : 2 * (Module.finrank ℚ K + 1) * ((a + 1) * log 2 + 8) +
      Q6 (Module.finrank ℚ K) N (siegelConst K) Ga g Bℓ Bd Hα < m * a * log 2)
    (Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0) :
    ∃ p : Idx3 N → ℤ, ∃ P : ℕ,
      (∃ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), p i ≠ 0) ∧
      1 ≤ P ∧ log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga ∧
      (∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P) ∧
      ∀ J ≤ Jmax, A.ProxVanish (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h p
        (h * 2 ^ (a * J)) (2 ^ (a * mexp N m - J)) := by
  classical
  set D := Module.finrank ℚ K with hD
  have hBℓ : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hHα0 : 0 ≤ Hα := (add_nonneg (zero_le_logHeight₁ _)
    (sum_nonneg fun r _ ↦ zero_le_logHeight₁ _)).trans hHα
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'

  have hu : D + N + 2 ≤ a * m := by
    have hcP := cP6_nonneg N (CK := siegelConst K) hGa
    have hX : (D : ℝ) + N + 2 ≤ (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) := by
      have : (0 : ℝ) ≤ D * (N + 11 + 2 * cP6 N (siegelConst K) Ga) := by positivity
      nlinarith
    have hXg : (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) ≤
        (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) * g :=
      le_mul_of_one_le_right (by positivity) hg
    have hQ : (D : ℝ) + N + 2 ≤ Q6 D N (siegelConst K) Ga g Bℓ Bd Hα := by
      unfold Q6
      have : (0 : ℝ) ≤ (4 * D + 8) * log 2 := by positivity
      have : (0 : ℝ) ≤ (N + 1) * Bℓ := by positivity
      linarith
    have h0 : (0 : ℝ) ≤ 2 * (D + 1) * ((a + 1) * log 2 + 8) := by positivity
    have hma : (m : ℝ) * a * log 2 ≤ m * a :=
      mul_le_of_le_one_right (by positivity) hl2.le
    have : ((D + N + 2 : ℕ) : ℝ) < ((m * a : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.mp this
    rw [mul_comm] at this
    omega

  obtain ⟨p, hp0, hpb, hvan0⟩ := exists_p_proxies_vanish (A := A) hδa hδb hGa hδGa hGb hδGb
    iα iαn iβ iβ₀ gα gαn gβ gβ₀ (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h h (2 ^ (a * mexp N m))
    (count_ok rfl rfl hh hu)
  obtain ⟨hPr1, hlogPr⟩ := siegelP_bound (N := N) (CK := siegelConst K) (La := h - 1)
    (L := 2 ^ (a * (mexp N m - 2 * m))) rfl rfl ha hm hh hkh hg hGa hGb hGbg
  set Preal := (((h - 1 : ℕ) : ℝ) + 1) * (((2 ^ (a * (mexp N m - 2 * m)) : ℕ) : ℝ) + 1) ^ (N + 2) *
    max 1 (siegelConst K * houseBound3 N Ga Gb (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h h
      (2 ^ (a * mexp N m))) with hPreal
  set P := ⌊Preal⌋₊ with hPdef
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; exact hPr1)
  have hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga :=
    (log_le_log (by exact_mod_cast hP1) (Nat.floor_le (by linarith))).trans hlogPr
  have hpP : ∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P :=
    fun i _ ↦ Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hpb i)
  refine ⟨p, P, hp0, hP1, hlogP, hpP, ?_⟩

  have hL1 : 1 ≤ 2 ^ (a * (mexp N m - 2 * m)) := Nat.one_le_two_pow
  have ht2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have hC0 := Cδ6_nonneg N m a (CK := siegelConst K) (g := g) hGa (by linarith) hBℓ
  have hw : a * (m - 1) ≤ a * mexp N m := Nat.mul_le_mul_left a
    ((Nat.sub_le m 1).trans (by unfold mexp; exact Nat.le_mul_of_pos_left m (by positivity)))
  intro J
  induction J with
  | zero =>
    intro _
    have e : h * 2 ^ (a * 0) = h := by simp
    rw [e, Nat.sub_zero]
    exact hvan0
  | succ J ih =>
    intro hJ1
    have hvanJ := ih (by omega)
    have hK : J + 1 ≤ a * (m - 1) := by omega
    have HδJ : log δ' + h * 2 ^ (a * J) * 2 ^ (a * mexp N m) *
        Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0 := by
      have e1 : (2 : ℝ) ^ (a * J) ≤ 2 ^ (a * Jmax) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left a (by omega))
      have e2 : (h : ℝ) * 2 ^ (a * J) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ ≤
          h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ := by
        gcongr
      linarith
    obtain ⟨N1, N3, hsm⟩ := lemma6_numerics (N := N) (D := D) (K := J) (P := P)
      (La := h - 1) (L := 2 ^ (a * (mexp N m - 2 * m))) (s := 2 ^ (a * mexp N m - (J + 1)))
      (R₀ := h * 2 ^ (a * J)) (t := 2 ^ a) rfl rfl rfl rfl rfl ha hm hh hK hkh hg hB hBcg hBℓ
      hBd hHα0 hHβg hGa hP1 hlogP HN1 hδ HδJ
    have h2s : 2 * 2 ^ (a * mexp N m - (J + 1)) = 2 ^ (a * mexp N m - J) := by
      rw [← pow_succ']; congr 1; omega
    have hR : h * 2 ^ (a * J) * 2 ^ a = h * 2 ^ (a * (J + 1)) := by
      rw [mul_add, mul_one, pow_add, mul_assoc]
    rw [← hR]
    refine proxVanish_step_explicit hℓ hℓn hL1 hB hβc hβ₀c hℓc hℓB hlt hBd hℓ0 hlog hHα hHβ₀
      hHβ hΛ hδ hP1 hpP (R₀ := h * 2 ^ (a * J)) (s := 2 ^ (a * mexp N m - (J + 1)))
      (t := 2 ^ a) (m := m) (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) Nat.one_le_two_pow ht2
      hm (by rw [h2s]; exact hvanJ) hsm N1 N3

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma7Main.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset Height NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ}

theorem lemma7 {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {Bc Bℓ Bd Hα Hβ g δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    {a m h Jmax Yc : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ1 : 1 ≤ Jmax)
    (hJ : Jmax ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g)
    (hBcg : log Bc ≤ g * h) (hGbg : log Gb ≤ g * h) (hHβg : Hβ ≤ g * h)
    (HN1 : 2 * (Module.finrank ℚ K + 1) * ((a + 1) * log 2 + 8) +
      Q6 (Module.finrank ℚ K) N (siegelConst K) Ga g Bℓ Bd Hα < m * a * log 2)
    (Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0)
    (hYc : (Yc : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) * 2 ^ (a * (Jmax + 1)))
    (HN9 : Z9 N ((Module.finrank ℚ K * (2 ^ (a * mexp N m) * Module.finrank ℚ K) ^ (N + 1) : ℕ) :
          ℝ) (a * mexp N m : ℕ) (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Ga +
        (N + 3) * g + g * ((2 ^ (a * mexp N m) : ℕ) : ℝ) * cP6 N (siegelConst K) Ga + 2 <
      (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * mexp N m - Jmax) : ℕ) : ℝ) *
        (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ))
    (Hδ9 : log δ' + h * (Z9 N ((Module.finrank ℚ K *
          (2 ^ (a * mexp N m) * Module.finrank ℚ K) ^ (N + 1) : ℕ) : ℝ) (a * mexp N m : ℕ)
          (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Ga +
        CE9 N (2 ^ (a * (mexp N m - 2 * m)) : ℕ) (2 ^ (a * mexp N m - Jmax) : ℕ)
          ((2 : ℝ) ^ (a * Jmax)) m a (2 ^ (a * mexp N m) : ℕ) g (cP6 N (siegelConst K) Ga) Bℓ +
        CF9 N (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N (siegelConst K) Ga) Bℓ + 4) ≤ 0) :
    ∃ p : Idx3 N → ℤ, ∃ P : ℕ,
      (∃ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), p i ≠ 0) ∧
      1 ≤ P ∧ log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga ∧
      (∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P) ∧
      (∀ J ≤ Jmax, A.ProxVanish (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h p
        (h * 2 ^ (a * J)) (2 ^ (a * mexp N m - J))) ∧
      ∀ l ≤ h * Yc, ξFrac (box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m)))) p h
        (2 ^ (a * mexp N m)) l (fun r ↦ Complex.exp (ℓ r / (2 ^ (a * mexp N m) : ℕ)))
        (Complex.exp (ℓn / (2 ^ (a * mexp N m) : ℕ))) = 0 := by
  obtain ⟨p, P, hp0, hP1, hlogP, hpP, hvan⟩ := lemma6 hℓ hℓn hB hβc hβ₀c hℓc hℓB hlt hBd hℓ0
    hlog hHα hHβ₀ hHβ hΛ hδ hδa hδb hGa hδGa hGb hδGb iα iαn iβ iβ₀ gα gαn gβ gβ₀ ha hm hh hJ
    hkh hg hBcg hGbg hHβg HN1 Hδ
  refine ⟨p, P, hp0, hP1, hlogP, hpP, hvan, fun l hl ↦ ?_⟩
  have hBℓ : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  obtain ⟨hnum, hsmall, hlk, hsmall'⟩ := lemma7_numerics (N := N) (D := Module.finrank ℚ K)
    (J := Jmax) (Yc := Yc) (l := l) (P := P) (δa := δa) (La := h - 1)
    (L := 2 ^ (a * (mexp N m - 2 * m))) (T := 2 ^ (a * mexp N m - Jmax))
    (R₀ := h * 2 ^ (a * Jmax)) (t := 2 ^ a) (e := a * mexp N m) (k := 2 ^ (a * mexp N m))
    rfl rfl rfl rfl rfl rfl rfl ha hm hh hJ1 hJ hkh hδa hδGa hg hB hBcg hBℓ hP1 hlogP hGa hl hYc
    HN9 hδ Hδ9
  exact ξFrac_eq_zero hℓ hℓn hδa hδGa iα iαn gα gαn rfl hP1 hpP hB hβc hβ₀c hℓc hℓB hℓnB hlt hΛ
    hδ (hvan Jmax le_rfl) le_rfl (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) Nat.one_le_two_pow
    (by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha) hm hsmall hlk hsmall' hnum

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/ShiftVandermonde.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset

namespace Matveev

variable {K : Type*} [Field K]

noncomputable def euler (R : K[X]) : K[X] := X * derivative R

lemma coeff_euler_iterate (m : ℕ) (R : K[X]) (j : ℕ) :
    (euler^[m] R).coeff j = (j : K) ^ m * R.coeff j := by
  induction m generalizing R with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', euler]
    rcases j with _ | j
    · simp
    · rw [coeff_X_mul, coeff_derivative, ih]
      push_cast
      ring

lemma natDegree_euler_iterate_le (m : ℕ) (R : K[X]) : (euler^[m] R).natDegree ≤ R.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_euler_iterate, coeff_eq_zero_of_natDegree_lt hN, mul_zero]

lemma eval_euler_iterate (m : ℕ) (R : K[X]) (w : K) :
    (euler^[m] R).eval w = ∑ j ∈ range (R.natDegree + 1), R.coeff j * (j : K) ^ m * w ^ j := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_euler_iterate_le m R))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_euler_iterate]; ring

noncomputable def twist (P R : K[X]) : K[X] :=
  ∑ m ∈ range (P.natDegree + 1), C (P.coeff m) * euler^[m] R

lemma eval_twist (P R : K[X]) (w : K) :
    (twist P R).eval w = ∑ j ∈ range (R.natDegree + 1), R.coeff j * P.eval (j : K) * w ^ j := by
  simp only [twist, eval_finsetSum, eval_mul, eval_C, eval_euler_iterate, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [eval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl fun m _ ↦ by ring

lemma euler_root (e : ℕ) (w : K) (G : K[X]) :
    euler ((X - C w) ^ (e + 1) * G) =
      (X - C w) ^ e * (X * (C ((e : K) + 1) * G + (X - C w) * derivative G)) := by
  unfold euler
  simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, Nat.add_sub_cancel]
  rw [pow_succ]
  push_cast
  simp only [C_add, C_1, map_natCast]
  ring

lemma euler_iterate_root (e : ℕ) (w : K) (G : K[X]) :
    ∀ m ≤ e, ∃ G' : K[X], euler^[m] ((X - C w) ^ e * G) = (X - C w) ^ (e - m) * G' ∧
      G'.eval w = (e.descFactorial m : K) * w ^ m * G.eval w := by
  intro m
  induction m with
  | zero => intro _; exact ⟨G, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨G', hG', hG'w⟩ := ih (by omega)
    refine ⟨X * (C (((e - m - 1 : ℕ) : K) + 1) * G' + (X - C w) * derivative G'), ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hG', show e - m = (e - m - 1) + 1 by omega, euler_root,
        show e - (m + 1) = e - m - 1 by omega, show e - m - 1 + 1 - 1 = e - m - 1 by omega]
    · rw [eval_mul, eval_X, eval_add, eval_mul, eval_C, hG'w, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, add_zero, Nat.descFactorial_succ]
      have : ((e - m - 1 : ℕ) : K) + 1 = ((e - m : ℕ) : K) := by
        rw [show e - m = (e - m - 1) + 1 by omega]; push_cast; ring
      rw [this]
      push_cast
      ring

lemma eval_twist_eq (P G : K[X]) (w : K) {e : ℕ} (he : P.natDegree ≤ e) :
    (twist P ((X - C w) ^ e * G)).eval w = P.coeff e * (e.factorial * w ^ e * G.eval w) := by
  have hterm : ∀ m ≤ e, (euler^[m] ((X - C w) ^ e * G)).eval w =
      if m = e then (e.factorial : K) * w ^ e * G.eval w else 0 := by
    intro m hm
    obtain ⟨G', hG', hG'w⟩ := euler_iterate_root e w G m hm
    rw [hG', eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, hG'w]
    split_ifs with h
    · subst h; simp [Nat.descFactorial_self]
    · rw [zero_pow (by omega), zero_mul]
  unfold twist
  rw [eval_finsetSum]
  rw [sum_eq_single e]
  · simp only [eval_mul, eval_C, hterm e le_rfl, ↓reduceIte]
  · intro b hb hbe
    simp only [eval_mul, eval_C, hterm b ((Nat.lt_succ_iff.mp (mem_range.mp hb)).trans he), hbe,
      ↓reduceIte, mul_zero]
  · intro he'
    have : P.natDegree < e := by
      by_contra h; exact he' (mem_range.mpr (by omega))
    rw [eval_mul, eval_C, coeff_eq_zero_of_natDegree_lt this, zero_mul]

variable [CharZero K]

theorem eq_zero_of_sum_eval_mul_pow_eq_zero {ι : Type*} (S : Finset ι)
    (w : ι → K) (hw : Set.InjOn w S) (hw0 : ∀ s ∈ S, w s ≠ 0) (P : ι → K[X]) {d : ℕ}
    (hd : ∀ s ∈ S, (P s).natDegree < d)
    (h0 : ∀ j < S.card * d, ∑ s ∈ S, (P s).eval (j : K) * w s ^ j = 0) :
    ∀ s ∈ S, P s = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, hP₀⟩ := hne
  set e := (P s₀).natDegree
  set G := ∏ s ∈ S.erase s₀, (X - C (w s)) ^ d with hG
  set R := (X - C (w s₀)) ^ e * G with hR

  have hRdeg : R.natDegree < S.card * d := by
    have h1 : ((X - C (w s₀)) ^ e).natDegree ≤ e :=
      natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
    have h2 : G.natDegree ≤ (S.erase s₀).card * d := by
      rw [hG]
      calc (∏ s ∈ S.erase s₀, (X - C (w s)) ^ d).natDegree
          ≤ ∑ s ∈ S.erase s₀, ((X - C (w s)) ^ d).natDegree := natDegree_prod_le _ _
        _ ≤ ∑ _s ∈ S.erase s₀, d :=
            Finset.sum_le_sum (f := fun s ↦ ((X - C (w s)) ^ d).natDegree) (g := fun _ ↦ d)
            fun s _ ↦
            natDegree_pow_le.trans (by rw [natDegree_X_sub_C, mul_one])
        _ = (S.erase s₀).card * d := by rw [sum_const, smul_eq_mul]
    have h3 := natDegree_mul_le (p := (X - C (w s₀)) ^ e) (q := G)
    have hcard : (S.erase s₀).card + 1 = S.card := card_erase_add_one hs₀
    have he : e < d := hd s₀ hs₀
    calc R.natDegree ≤ e + (S.erase s₀).card * d := h3.trans (Nat.add_le_add h1 h2)
      _ < d + (S.erase s₀).card * d := by omega
      _ = S.card * d := by rw [← hcard]; ring

  have hsum : ∑ s ∈ S, (twist (P s) R).eval (w s) = 0 := by
    simp only [eval_twist]
    rw [sum_comm]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj' : j < S.card * d := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hRdeg
    rw [show (∑ s ∈ S, R.coeff j * (P s).eval (j : K) * w s ^ j) =
        R.coeff j * ∑ s ∈ S, (P s).eval (j : K) * w s ^ j by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring, h0 j hj', mul_zero]

  have hother : ∀ s ∈ S, s ≠ s₀ → (twist (P s) R).eval (w s) = 0 := by
    intro s hs hss₀
    have hRs : R = (X - C (w s)) ^ d *
        ((X - C (w s₀)) ^ e * ∏ s' ∈ (S.erase s₀).erase s, (X - C (w s')) ^ d) := by
      rw [hR, hG, ← mul_prod_erase (S.erase s₀) (fun s' ↦ (X - C (w s')) ^ d)
        (mem_erase.mpr ⟨hss₀, hs⟩)]
      ring
    rw [hRs, eval_twist_eq _ _ _ (hd s hs).le, coeff_eq_zero_of_natDegree_lt (hd s hs), zero_mul]

  have hmain : (twist (P s₀) R).eval (w s₀) =
      (P s₀).leadingCoeff * (e.factorial * w s₀ ^ e * G.eval (w s₀)) := by
    rw [hR, eval_twist_eq _ _ _ le_rfl]; rfl
  have hGw : G.eval (w s₀) ≠ 0 := by
    rw [hG, eval_prod]
    refine prod_ne_zero_iff.mpr fun s hs ↦ ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h ↦ ?_)
    obtain ⟨hss₀, hs'⟩ := mem_erase.mp hs
    exact hss₀ (hw hs' hs₀ h.symm)
  have hne0 : (twist (P s₀) R).eval (w s₀) ≠ 0 := by
    rw [hmain]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP₀) (mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e)) (pow_ne_zero _ (hw0 s₀ hs₀))) hGw)
  rw [← add_sum_erase S _ hs₀, sum_eq_zero (fun s hs ↦ hother s (mem_of_mem_erase hs)
    (ne_of_mem_erase hs)), add_zero] at hsum
  exact hne0 hsum

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/BinomialIndep.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset

namespace Matveev

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in

lemma sum_mul_eval_eq {m : ℕ} (c : ℕ → K) (Q : K[X]) (hQ : Q.natDegree ≤ m) :
    ∑ j ∈ range (m + 1), c j * Q.eval (j : K) =
      ∑ i ∈ range (m + 1), Q.coeff i * ∑ j ∈ range (m + 1), c j * (j : K) ^ i := by
  simp only [eval_eq_sum_range' (Nat.lt_succ_of_le hQ), mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem shift_indep {P : K[X]} (hP : P ≠ 0) {m : ℕ} (hm : m ≤ P.natDegree) (c : ℕ → K)
    (htop : ∀ s ≤ m,
      (∑ j ∈ range (m + 1), C (c j) * taylor (j : K) P).coeff (P.natDegree - s) = 0) :
    ∀ j ≤ m, c j = 0 := by
  set n := P.natDegree with hn
  set M : ℕ → K := fun i ↦ ∑ j ∈ range (m + 1), c j * (j : K) ^ i with hM

  have hcoeff : ∀ s ≤ m, (∑ j ∈ range (m + 1), C (c j) * taylor (j : K) P).coeff (n - s) =
      ∑ i ∈ range (s + 1), ((n - s + i).choose (n - s) : K) * P.coeff (n - s + i) * M i := by
    intro s hs
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, taylor_coeff]
    have hdeg : (hasseDeriv (n - s) P).natDegree < s + 1 := by
      rw [natDegree_hasseDeriv]; omega
    simp only [eval_eq_sum_range' hdeg, hasseDeriv_coeff, mul_sum, hM]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [show i + (n - s) = n - s + i by ring]
    ring

  have hlead : P.coeff n ≠ 0 := by rw [hn, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hP
  have hMz : ∀ s ≤ m, M s = 0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs
      have h := htop s hs
      rw [hcoeff s hs, sum_range_succ, sum_eq_zero (fun i hi ↦ by
        rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega), mul_zero]), zero_add,
        show n - s + s = n by omega] at h
      have hc : ((n - s + s).choose (n - s) : K) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.choose_pos (by omega)).ne'
      rw [show n - s + s = n by omega] at hc
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc hlead)

  intro j₀ hj₀
  set Q : K[X] := ∏ j ∈ (range (m + 1)).erase j₀, (X - C (j : K)) with hQ
  have hQdeg : Q.natDegree ≤ m := by
    rw [hQ, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range]; omega
  have h1 := sum_mul_eval_eq c Q hQdeg
  have hR : ∑ i ∈ range (m + 1), Q.coeff i * ∑ j ∈ range (m + 1), c j * (j : K) ^ i = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [show (∑ j ∈ range (m + 1), c j * (j : K) ^ i) = M i from rfl,
        hMz i (by have := mem_range.mp hi; omega), mul_zero]
  have hL : ∑ j ∈ range (m + 1), c j * Q.eval (j : K) = c j₀ * Q.eval (j₀ : K) :=
    sum_eq_single j₀ (fun j hj hjj₀ ↦ by
      rw [hQ, eval_prod, prod_eq_zero (mem_erase.mpr ⟨hjj₀, hj⟩) (by simp), mul_zero])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h)
  rw [hL, hR] at h1
  have hQj : Q.eval (j₀ : K) ≠ 0 := by
    rw [hQ, eval_prod]
    refine prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [eval_sub, eval_X, eval_C, sub_ne_zero, Ne, Nat.cast_inj]
    exact fun h ↦ (mem_erase.mp hj).1 h.symm
  exact (mul_eq_zero.mp h1).resolve_right hQj

lemma natDegree_binomPoly (h : ℕ) : (binomPoly K h).natDegree = h := by
  rw [binomPoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))),
    natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

lemma binomPoly_ne_zero (h : ℕ) : binomPoly K h ≠ 0 := by
  rw [binomPoly]
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))))
    (prod_ne_zero_iff.mpr fun i _ ↦ X_add_C_ne_zero _)

theorem binomFamily_indep {h : ℕ} (hh : 1 ≤ h) (L : ℕ) (c : ℕ → ℕ → K)
    (hsum : ∑ b ∈ range (L + 1), ∑ a ∈ range h,
      C (c a b) * taylor (a : K) (binomPoly K h ^ (b + 1)) = 0) :
    ∀ a < h, ∀ b ≤ L, c a b = 0 := by
  induction L with
  | zero =>
    intro a ha b hb
    obtain rfl : b = 0 := by omega
    rw [sum_range_one] at hsum
    have hP : binomPoly K h ^ (0 + 1) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero h)
    have hdeg : (binomPoly K h ^ (0 + 1)).natDegree = h := by
      rw [natDegree_pow, natDegree_binomPoly]; ring
    have := shift_indep hP (m := h - 1) (by omega) (fun j ↦ c j 0) (fun s _ ↦ by
      rw [show h - 1 + 1 = h by omega, hsum, coeff_zero])
    exact this a (by omega)
  | succ L ih =>
    intro a ha b hb
    rw [sum_range_succ] at hsum
    set S := ∑ b ∈ range (L + 1), ∑ a ∈ range h,
      C (c a b) * taylor (a : K) (binomPoly K h ^ (b + 1))
      with hS
    set T := ∑ a ∈ range h, C (c a (L + 1)) * taylor (a : K) (binomPoly K h ^ (L + 1 + 1))
      with hT
    have hSdeg : S.natDegree ≤ (L + 1) * h := by
      refine natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
      refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_taylor, natDegree_pow, natDegree_binomPoly]
      exact Nat.mul_le_mul_right _ (by have := mem_range.mp hb; omega)
    have hP : binomPoly K h ^ (L + 1 + 1) ≠ 0 := pow_ne_zero _ (binomPoly_ne_zero h)
    have hdeg : (binomPoly K h ^ (L + 1 + 1)).natDegree = (L + 2) * h := by
      rw [natDegree_pow, natDegree_binomPoly]
    have hT0 : ∀ a < h, c a (L + 1) = 0 := by
      have := shift_indep hP (m := h - 1)
        (by rw [hdeg]; exact (Nat.sub_le h 1).trans (Nat.le_mul_of_pos_left h (by omega)))
        (fun j ↦ c j (L + 1))
        (fun s hs ↦ by
          rw [show h - 1 + 1 = h by omega]
          change T.coeff _ = 0
          have hTS : T = -S := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
          rw [hTS, coeff_neg, coeff_eq_zero_of_natDegree_lt, neg_zero]
          rw [hdeg]
          have : (L + 1) * h + h = (L + 2) * h := by ring
          omega)
      exact fun a ha ↦ this a (by omega)
    have hT00 : T = 0 := by
      rw [hT]
      exact sum_eq_zero fun a ha ↦ by rw [hT0 a (mem_range.mp ha), C_0, zero_mul]
    rw [hT00, add_zero] at hsum
    rcases Nat.lt_or_ge b (L + 1) with hbL | hbL
    · exact ih hsum a ha b (by omega)
    · obtain rfl : b = L + 1 := by omega
      exact hT0 a ha

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Relation.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset

namespace Matveev.Baker

def lamSet (N L : ℕ) : Finset ((Fin N → ℕ) × ℕ) :=
  Fintype.piFinset (fun _ : Fin N ↦ range (L + 1)) ×ˢ range (L + 1)

lemma card_lamSet (N L : ℕ) : (lamSet N L).card = (L + 1) ^ (N + 1) := by
  rw [lamSet, card_product, Fintype.card_piFinset, card_range, prod_const, card_univ,
    Fintype.card_fin, pow_succ]

lemma mem_lamSet {N L : ℕ} {μ : (Fin N → ℕ) × ℕ} :
    μ ∈ lamSet N L ↔ (∀ r, μ.1 r ≤ L) ∧ μ.2 ≤ L := by
  simp [lamSet]

def wFrac {N : ℕ} (ω : Fin N → ℂ) (ωn : ℂ) (μ : (Fin N → ℕ) × ℕ) : ℂ :=
  (∏ r, ω r ^ μ.1 r) * ωn ^ μ.2

noncomputable def fracPoly {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    ℂ[X] :=
  ∑ a ∈ range (La + 1), ∑ b ∈ range (L + 1),
    C (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).comp (C ((k : ℂ)⁻¹) * X)

noncomputable def fracPoly₀ {N : ℕ} (p : Idx3 N → ℤ) (h La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    ℂ[X] :=
  ∑ a ∈ range (La + 1), ∑ b ∈ range (L + 1), C (p (a, b, μ) : ℂ) * F3 ℂ h (a, b, μ)

lemma eval_fracPoly {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) (x : ℂ) :
    (fracPoly p h k La L μ).eval x = (fracPoly₀ p h La L μ).eval (x / k) := by
  simp only [fracPoly, fracPoly₀, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_X]
  rw [div_eq_inv_mul]

lemma natDegree_fracPoly_le {N : ℕ} (p : Idx3 N → ℤ) (h k La L : ℕ) (μ : (Fin N → ℕ) × ℕ) :
    (fracPoly p h k La L μ).natDegree ≤ h * (L + 1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  refine natDegree_sum_le_of_forall_le _ _ fun b hb ↦ ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  have h1 : (C ((k : ℂ)⁻¹) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (F3 ℂ h (a, b, μ)).natDegree ≤ h * (L + 1) := by
    simp only [F3, bakerF]
    rw [natDegree_taylor]
    refine natDegree_pow_le.trans ?_
    have := natDegree_binomPoly (K := ℂ) h
    rw [this, mul_comm]
    exact Nat.mul_le_mul_left h (by have := mem_range.mp hb; omega)
  calc (F3 ℂ h (a, b, μ)).natDegree * (C ((k : ℂ)⁻¹) * X).natDegree
      ≤ h * (L + 1) * 1 := Nat.mul_le_mul h2 h1
    _ = h * (L + 1) := mul_one _

lemma ξFrac_eq_sum_lam {N : ℕ} (p : Idx3 N → ℤ) (h k La L l : ℕ) (ω : Fin N → ℂ) (ωn : ℂ) :
    ξFrac (box3 N La L) p h k l ω ωn =
      ∑ μ ∈ lamSet N L, (fracPoly p h k La L μ).eval (l : ℂ) * wFrac ω ωn μ ^ l := by
  have hbox : box3 N La L = range (La + 1) ×ˢ (range (L + 1) ×ˢ lamSet N L) := rfl
  rw [ξFrac, hbox, sum_product]
  simp_rw [sum_product]
  have e1 : ∀ a, ∑ b ∈ range (L + 1), ∑ μ ∈ lamSet N L,
      (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).eval ((l : ℂ) / k) *
        ((∏ r, ω r ^ (l * (lam3 (a, b, μ)).1 r)) * ωn ^ (l * (lam3 (a, b, μ)).2)) =
      ∑ μ ∈ lamSet N L, ∑ b ∈ range (L + 1),
        (p (a, b, μ) : ℂ) * (F3 ℂ h (a, b, μ)).eval ((l : ℂ) / k) * wFrac ω ωn μ ^ l := by
    intro a
    rw [sum_comm]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun b _ ↦ ?_
    congr 1
    simp only [lam3, wFrac, mul_pow, ← prod_pow, ← pow_mul, mul_comm l]
  simp_rw [e1]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [eval_fracPoly, fracPoly₀, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [eval_finsetSum, sum_mul]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [eval_mul, eval_C]

theorem frac_coincidence {N La L h k : ℕ} (hLa : La + 1 = h) (hk : 0 < k) (p : Idx3 N → ℤ)
    (hp0 : ∃ i ∈ box3 N La L, p i ≠ 0) (ω : Fin N → ℂ) (ωn : ℂ) (hω0 : ∀ r, ω r ≠ 0)
    (hωn0 : ωn ≠ 0)
    (hvan : ∀ l < (L + 1) ^ (N + 1) * (h * (L + 1) + 1),
      ξFrac (box3 N La L) p h k l ω ωn = 0) :
    ∃ μ ∈ lamSet N L, ∃ μ' ∈ lamSet N L, μ ≠ μ' ∧ wFrac ω ωn μ = wFrac ω ωn μ' := by
  classical
  by_contra hcon
  push Not at hcon
  have hinj : Set.InjOn (wFrac ω ωn) (lamSet N L) := fun μ hμ μ' hμ' heq ↦ by
    by_contra hne; exact hcon μ hμ μ' hμ' hne heq
  have hw0 : ∀ μ ∈ lamSet N L, wFrac ω ωn μ ≠ 0 := fun μ _ ↦
    mul_ne_zero (prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hω0 r)) (pow_ne_zero _ hωn0)
  have hP := eq_zero_of_sum_eval_mul_pow_eq_zero (lamSet N L) (wFrac ω ωn) hinj hw0
    (fracPoly p h k La L) (d := h * (L + 1) + 1)
    (fun μ _ ↦ Nat.lt_succ_of_le (natDegree_fracPoly_le p h k La L μ))
    (fun j hj ↦ by
      rw [card_lamSet] at hj
      rw [← ξFrac_eq_sum_lam]
      exact hvan j hj)

  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hzero : ∀ i ∈ box3 N La L, p i = 0 := by
    intro i hi
    obtain ⟨a, b, μ⟩ := i
    obtain ⟨ha, hi2⟩ := mem_box3.mp hi
    obtain ⟨hb, hμ1, hμ2⟩ := mem_box.mp hi2
    have hμ : μ ∈ lamSet N L := mem_lamSet.mpr ⟨hμ1, hμ2⟩
    have hP₀ : fracPoly₀ p h La L μ = 0 := by
      refine Polynomial.funext fun y ↦ ?_
      have := congrArg (fun P ↦ P.eval ((k : ℂ) * y)) (hP μ hμ)
      simp only [eval_zero] at this
      rw [eval_fracPoly, mul_div_cancel_left₀ y hk0] at this
      rw [this, eval_zero]
    have hsum : ∑ b ∈ range (L + 1), ∑ a ∈ range h,
        C ((p (a, b, μ) : ℤ) : ℂ) * taylor (a : ℂ) (binomPoly ℂ h ^ (b + 1)) = 0 := by
      rw [← hP₀, fracPoly₀, hLa, sum_comm]
      rfl
    have hind := binomFamily_indep (K := ℂ) (h := h) (by omega) L
      (fun a b ↦ (p (a, b, μ) : ℂ)) hsum
    have ha' : a < h := by
      have : a ≤ La := ha
      omega
    exact_mod_cast hind a ha' b hb
  obtain ⟨i, hi, hpi⟩ := hp0
  exact hpi (hzero i hi)

theorem int_relation_of_eq {N L k : ℕ} (hk : 0 < k) {ℓ : Fin N → ℂ} {ℓn : ℂ} {Bℓ : ℝ}
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hsmall : ((N : ℝ) + 1) * L * Bℓ < 2 * Real.pi * k)
    {μ μ' : (Fin N → ℕ) × ℕ} (hμ : μ ∈ lamSet N L) (hμ' : μ' ∈ lamSet N L)
    (heq : wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) μ =
      wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) μ') :
    ∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r + (((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn = 0 := by
  set A : ℂ := ∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r + (((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hw : ∀ ν : (Fin N → ℕ) × ℕ,
      wFrac (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) ν =
        Complex.exp ((∑ r, (ν.1 r : ℂ) * ℓ r + ν.2 * ℓn) / k) := by
    intro ν
    simp only [wFrac, ← Complex.exp_nat_mul, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [add_div, sum_div]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by ring
    · ring
  rw [hw, hw] at heq
  have hA : A / k = ((∑ r, (μ.1 r : ℂ) * ℓ r + μ.2 * ℓn) / k) -
      ((∑ r, (μ'.1 r : ℂ) * ℓ r + μ'.2 * ℓn) / k) := by
    rw [← sub_div]
    congr 1
    simp only [A]
    push_cast
    rw [show ∀ x y z w : ℂ, x + y - (z + w) = (x - z) + (y - w) by intros; ring, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun r _ ↦ by ring
    · ring
  have h1 : Complex.exp (A / k) = 1 := by
    rw [hA, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1

  obtain ⟨hμ1, hμ2⟩ := mem_lamSet.mp hμ
  obtain ⟨hμ1', hμ2'⟩ := mem_lamSet.mp hμ'
  have hd : ∀ x y : ℕ, x ≤ L → y ≤ L → ‖((((x : ℤ) - y : ℤ)) : ℂ)‖ ≤ L := by
    intro x y hx hy
    rw [Complex.norm_intCast]
    have : |((x : ℤ) - y : ℤ)| ≤ (L : ℤ) := abs_sub_le_iff.mpr ⟨by omega, by omega⟩
    exact_mod_cast this
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB
  have hAle : ‖A‖ ≤ (N + 1) * L * Bℓ := by
    refine (norm_add_le _ _).trans ?_
    have hs : ‖∑ r, (((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖(((μ.1 r : ℤ) - μ'.1 r : ℤ) : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ :=
            sum_le_sum fun r _ ↦ by
              rw [norm_mul]
              exact mul_le_mul (hd _ _ (hμ1 r) (hμ1' r)) (hℓB r) (norm_nonneg _)
                (Nat.cast_nonneg _)
        _ = N * (L * Bℓ) := by simp
    have hn : ‖(((μ.2 : ℤ) - μ'.2 : ℤ) : ℂ) * ℓn‖ ≤ L * Bℓ := by
      rw [norm_mul]
      exact mul_le_mul (hd _ _ hμ2 hμ2') hℓnB (norm_nonneg _) (Nat.cast_nonneg _)
    nlinarith

  have hAj : A = j * (2 * Real.pi * Complex.I) * k := by
    rw [← hj, div_mul_cancel₀ _ hk0]
  have hnorm : ‖A‖ = |(j : ℝ)| * (2 * Real.pi * k) := by
    rw [hAj, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I,
      Complex.norm_natCast, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hj0 : j = 0 := by
    by_contra hj0
    have h1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
    have hpos : (0 : ℝ) < 2 * Real.pi * k := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have : 2 * Real.pi * k ≤ ‖A‖ := by rw [hnorm]; nlinarith
    linarith
  rw [hAj, hj0]
  simp

theorem exists_int_relation {N La L h k : ℕ} (hLa : La + 1 = h) (hk : 0 < k) (p : Idx3 N → ℤ)
    (hp0 : ∃ i ∈ box3 N La L, p i ≠ 0) {ℓ : Fin N → ℂ} {ℓn : ℂ} {Bℓ : ℝ}
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hsmall : ((N : ℝ) + 1) * L * Bℓ < 2 * Real.pi * k)
    (hvan : ∀ l < (L + 1) ^ (N + 1) * (h * (L + 1) + 1),
      ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) = 0) :
    ∃ (b : Fin N → ℤ) (bn : ℤ), ((∃ r, b r ≠ 0) ∨ bn ≠ 0) ∧ (∀ r, |b r| ≤ L) ∧ |bn| ≤ L ∧
      ∑ r, (b r : ℂ) * ℓ r + (bn : ℂ) * ℓn = 0 := by
  obtain ⟨μ, hμ, μ', hμ', hne, heq⟩ := frac_coincidence hLa hk p hp0 _ _
    (fun r ↦ Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hvan
  obtain ⟨hμ1, hμ2⟩ := mem_lamSet.mp hμ
  obtain ⟨hμ1', hμ2'⟩ := mem_lamSet.mp hμ'
  refine ⟨fun r ↦ (μ.1 r : ℤ) - μ'.1 r, (μ.2 : ℤ) - μ'.2, ?_, fun r ↦ ?_, ?_,
    int_relation_of_eq hk hℓB hℓnB hsmall hμ hμ' heq⟩
  · by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hne (Prod.ext (funext fun r ↦ by have := h1 r; omega) (by omega))
  · have := hμ1 r; have := hμ1' r
    dsimp only; rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Params.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset

namespace Matveev.Baker

noncomputable def C9 (N D M : ℕ) (g cP Ga : ℝ) : ℝ :=
  (M + 1) * log 2 + (N + 1) * log Ga +
    (D : ℝ) ^ (N + 2) * ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) +
    ((N + 3) * g + g * cP + 2)

lemma lrange_ok {N L h : ℕ} (hh : 1 ≤ h) :
    (L + 1) ^ (N + 1) * (h * (L + 1) + 1) ≤ h * ((L + 1) ^ (N + 1) * (L + 2)) := by
  rw [mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  have : h * (L + 2) = h * (L + 1) + h := by ring
  omega

lemma exists_a (n₀ : ℕ) (c₂ c₃ c₄ : ℝ) :
    ∃ a : ℕ, n₀ ≤ a ∧ c₂ < a ∧ c₃ ≤ a ∧ c₄ < a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max c₂ c₃) c₄)
  refine ⟨max n n₀, le_max_right _ _, ?_, ?_, ?_⟩ <;>
  · have : (n : ℝ) ≤ (max n n₀ : ℕ) := by exact_mod_cast le_max_left _ _
    have := le_max_left (max c₂ c₃) c₄
    have := le_max_right (max c₂ c₃) c₄
    have := le_max_left c₂ c₃
    have := le_max_right c₂ c₃
    linarith

set_option maxHeartbeats 1000000 in

theorem params_ok {N D a m Jmax Yc : ℕ} {CK Ga g Bℓ Bd Hα : ℝ}
    (hGa : 1 ≤ Ga) (hg : 0 ≤ g) (hcP : 0 ≤ cP6 N CK Ga)
    (hm : m = 4 * D + 5) (hJ : Jmax = a * (m - 1))
    (hYc : Yc = (2 ^ (a * (mexp N m - 2 * m)) + 1) ^ (N + 1) *
      (2 ^ (a * (mexp N m - 2 * m)) + 2))
    (ha1 : mexp N m * (2 * N + 3) + 2 ≤ a)
    (ha2 : 2 * (18 * ((D : ℝ) + 1) + Q6 D N CK Ga g Bℓ Bd Hα) < a)
    (ha3 : 2 * (7 + (N + 1) * Bℓ) ≤ (a : ℝ))
    (ha4 : C9 N D (mexp N m) g (cP6 N CK Ga) Ga < a) :
    1 ≤ a ∧ 2 ≤ m ∧ 1 ≤ Jmax ∧ Jmax ≤ a * (m - 1) ∧
    (2 * ((D : ℝ) + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα < m * a * log 2) ∧
    ((Yc : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) * 2 ^ (a * (Jmax + 1))) ∧
    (Z9 N ((D * (2 ^ (a * mexp N m) * D) ^ (N + 1) : ℕ) : ℝ) (a * mexp N m : ℕ)
          (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N CK Ga) Ga +
        (N + 3) * g + g * ((2 ^ (a * mexp N m) : ℕ) : ℝ) * cP6 N CK Ga + 2 <
      (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * mexp N m - Jmax) : ℕ) : ℝ) *
        (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ)) ∧
    (((N : ℝ) + 1) * ((2 ^ (a * (mexp N m - 2 * m)) : ℕ) : ℝ) * Bℓ <
      2 * Real.pi * ((2 ^ (a * mexp N m) : ℕ) : ℝ)) := by
  have hMm : mexp N m = 8 * (N + 1) * m := rfl
  obtain ⟨M, hM⟩ : ∃ M, M = mexp N m := ⟨_, rfl⟩
  rw [← hM] at hYc ha1 ha4 ⊢
  have hm2 : 2 ≤ m := by omega
  have hM2m : 2 * m ≤ M := by rw [hM, hMm]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have ha : 1 ≤ a := by omega
  have hJa : a ≤ Jmax := by rw [hJ]; exact Nat.le_mul_of_pos_right a (by omega)
  have hJ1 : 1 ≤ Jmax := ha.trans hJa
  have hl2 := log_two_lt_one
  have hl2' : 1 / 2 ≤ log (2 : ℝ) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith
  have hlG : 0 ≤ log Ga := log_nonneg hGa
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have haX : (a : ℝ) / 2 ≤ a * log 2 := by
    have : (a : ℝ) * (1 / 2) ≤ a * log 2 := mul_le_mul_of_nonneg_left (by linarith) ha0
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmaX : (a : ℝ) * log 2 ≤ m * a * log 2 := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hm1

  have HN1 : 2 * ((D : ℝ) + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα <
      m * a * log 2 := by
    rw [hm]; push_cast
    have h1 : 0 ≤ (D : ℝ) * (a * log 2) := by positivity
    have h2 : (D : ℝ) * log 2 ≤ D := mul_le_of_le_one_right (Nat.cast_nonneg _) hl2.le
    linarith

  have hbr : 1 ≤ (m : ℝ) * a * log 2 - 6 * log 2 - (N + 1) * Bℓ := by linarith

  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 : ℝ) ^ (a * M) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = (2 : ℝ) ^ (a * (M - 2 * m)) := ⟨_, rfl⟩
  have hkc : ((2 ^ (a * M) : ℕ) : ℝ) = W := by rw [hW]; push_cast; rfl
  have hLc : ((2 ^ (a * (M - 2 * m)) : ℕ) : ℝ) = Lr := by rw [hLr]; push_cast; rfl
  have hWL : W = Lr * 2 ^ (a * (2 * m)) := by
    rw [hW, hLr, ← pow_add, ← mul_add, Nat.sub_add_cancel hM2m]
  have h2a : (2 : ℝ) ^ a ≤ 2 ^ (a * (2 * m)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right a (by omega))
  have h4 : (4 : ℝ) ≤ 2 ^ (a * (2 * m)) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a * (2 * m)) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hLr1 : 1 ≤ Lr := by rw [hLr]; exact one_le_pow₀ (by norm_num)
  have hL2W : Lr + 2 ≤ W := by
    rw [hWL]; nlinarith
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have ha2a : (a : ℝ) < 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
  have haW : (a : ℝ) ≤ W := by
    rw [hW]
    exact ha2a.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right a hM1))

  have hYr : (Yc : ℝ) = (Lr + 1) ^ (N + 1) * (Lr + 2) := by
    rw [hYc, ← hLc]; push_cast; ring
  have hY0 : (0 : ℝ) ≤ Yc := Nat.cast_nonneg _
  have hYW : (Yc : ℝ) ≤ W ^ (N + 2) := by
    rw [hYr, pow_succ W]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) hL2W (by linarith)
      (by positivity)
  refine ⟨ha, hm2, hJ1, hJ.le, HN1, ?_, ?_, ?_⟩
  ·
    rw [hkc]
    have hMN : M * (N + 1) ≤ Jmax + 1 := by
      have : M * (N + 1) ≤ M * (2 * N + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc (Yc : ℝ) ≤ W ^ (N + 2) := hYW
      _ = W * 2 ^ (a * (M * (N + 1))) := by
          rw [hW, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ W * 2 ^ (a * (Jmax + 1)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hMN)) hW0.le
  ·
    rw [hkc, hLc]
    have hDp : ((D * (2 ^ (a * M) * D) ^ (N + 1) : ℕ) : ℝ) = (D : ℝ) ^ (N + 2) * W ^ (N + 1) := by
      rw [hW]; push_cast; ring
    rw [hDp]
    set e : ℝ := ((a * M : ℕ) : ℝ) with he
    set cP := cP6 N CK Ga with hcPdef
    set Y : ℝ := (Yc : ℝ) with hY
    have heW : e ≤ M * W := by
      rw [he]; push_cast; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left haW (Nat.cast_nonneg _)
    have he0 : 0 ≤ e := Nat.cast_nonneg _
    set V : ℝ := W ^ (2 * N + 4) with hV
    have hWk : ∀ i j : ℕ, i ≤ j → W ^ i ≤ W ^ j := fun i j hij ↦ pow_le_pow_right₀ hW1 hij
    have hV3 : W ^ (N + 1) * W ^ (N + 3) = V := by rw [hV, ← pow_add]; ring_nf
    have hW2V : W ^ 2 ≤ V := hWk _ _ (by omega)
    have hW3V : W ^ (N + 3) ≤ V := hWk _ _ (by omega)
    have h1V : 1 ≤ V := one_le_pow₀ hW1
    have hWN3 : W ≤ W ^ (N + 3) := by simpa using hWk 1 (N + 3) (by omega)
    have h1N3 : 1 ≤ W ^ (N + 3) := one_le_pow₀ hW1
    have hWN2 : W ≤ W ^ (N + 2) := by simpa using hWk 1 (N + 2) (by omega)
    have h1N2 : 1 ≤ W ^ (N + 2) := one_le_pow₀ hW1
    have hYL : Y * Lr ≤ W ^ (N + 3) := by
      calc Y * Lr ≤ W ^ (N + 2) * W := mul_le_mul hYW (by linarith) (by linarith) (by positivity)
        _ = W ^ (N + 3) := by ring
    have hYk : Y / W ≤ W ^ (N + 2) := (div_le_self hY0 hW1).trans hYW
    have hYk0 : 0 ≤ Y / W := div_nonneg hY0 hW0.le

    have t1 : (Lr + 1) * ((e + 1) * log 2) ≤ (M + 1) * log 2 * V := by
      have : (Lr + 1) * (e + 1) ≤ (M + 1) * V := by
        calc (Lr + 1) * (e + 1) ≤ W * ((M + 1) * W) :=
              mul_le_mul (by linarith) (by linarith [show ((M : ℝ) + 1) * W = M * W + W by ring])
                (by linarith) (by linarith)
          _ = (M + 1) * W ^ 2 := by ring
          _ ≤ (M + 1) * V := mul_le_mul_of_nonneg_left hW2V (by positivity)
      have hl0 : 0 ≤ log (2 : ℝ) := log_two_pos'.le
      calc (Lr + 1) * ((e + 1) * log 2) = ((Lr + 1) * (e + 1)) * log 2 := by ring
        _ ≤ ((M + 1) * V) * log 2 := mul_le_mul_of_nonneg_right this hl0
        _ = _ := by ring
    have t2 : (N + 1) * (Y * Lr) * log Ga ≤ (N + 1) * log Ga * V := by
      have : Y * Lr ≤ V := hYL.trans hW3V
      have : (N + 1) * (Y * Lr) ≤ (N + 1) * V := mul_le_mul_of_nonneg_left this (by positivity)
      calc (N + 1) * (Y * Lr) * log Ga ≤ ((N + 1) * V) * log Ga :=
            mul_le_mul_of_nonneg_right this hlG
        _ = _ := by ring
    have s1 : (N + 3) * g ≤ (N + 3) * g * W ^ (N + 3) :=
      le_mul_of_one_le_right (by positivity) h1N3
    have s2 : g * W * cP ≤ g * cP * W ^ (N + 3) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hWN3 (by positivity)
    have s3 : (Lr + 1) * (log 2 * (e + 5 + Y / W)) ≤ (M + 6) * log 2 * W ^ (N + 3) := by
      have hS : e + 5 + Y / W ≤ (M + 6) * W ^ (N + 2) := by
        have : (M : ℝ) * W ≤ M * W ^ (N + 2) := mul_le_mul_of_nonneg_left hWN2 (by positivity)
        linarith
      have hl0 : 0 ≤ log (2 : ℝ) := log_two_pos'.le
      calc (Lr + 1) * (log 2 * (e + 5 + Y / W)) ≤ W * (log 2 * ((M + 6) * W ^ (N + 2))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hS hl0) (by positivity)
              (by linarith)
        _ = (M + 6) * log 2 * W ^ (N + 3) := by ring
    have s4 : (N + 1) * (Y * Lr) * log Ga ≤ (N + 1) * log Ga * W ^ (N + 3) := by
      have : (N + 1) * (Y * Lr) ≤ (N + 1) * W ^ (N + 3) :=
        mul_le_mul_of_nonneg_left hYL (by positivity)
      calc (N + 1) * (Y * Lr) * log Ga ≤ ((N + 1) * W ^ (N + 3)) * log Ga :=
            mul_le_mul_of_nonneg_right this hlG
        _ = _ := by ring
    have t3 : (D : ℝ) ^ (N + 2) * W ^ (N + 1) * ((N + 3) * g + g * W * cP +
        (Lr + 1) * (log 2 * (e + 5 + Y / W)) + (N + 1) * (Y * Lr) * log Ga) ≤
        (D : ℝ) ^ (N + 2) * ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * V := by
      rw [← hV3]
      have hX : (N + 3) * g + g * W * cP + (Lr + 1) * (log 2 * (e + 5 + Y / W)) +
          (N + 1) * (Y * Lr) * log Ga ≤
          ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * W ^ (N + 3) := by
        linear_combination s1 + s2 + s3 + s4
      have hP : 0 ≤ (D : ℝ) ^ (N + 2) * W ^ (N + 1) := by positivity
      calc _ ≤ (D : ℝ) ^ (N + 2) * W ^ (N + 1) *
            (((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * W ^ (N + 3)) :=
            mul_le_mul_of_nonneg_left hX hP
        _ = _ := by ring
    have t4 : (N + 3) * g + g * W * cP + 2 ≤ ((N + 3) * g + g * cP + 2) * V := by
      have : g * W * cP ≤ g * cP * V := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (hWN3.trans hW3V) (by positivity)
      have h' : (N + 3) * g + 2 ≤ ((N + 3) * g + 2) * V :=
        le_mul_of_one_le_right (by positivity) h1V
      linear_combination this + h'
    have hLHS : Z9 N ((D : ℝ) ^ (N + 2) * W ^ (N + 1)) e Lr Y W g cP Ga +
        (N + 3) * g + g * W * cP + 2 ≤ C9 N D M g cP Ga * V := by
      unfold Z9 C9
      linear_combination t1 + t2 + t3 + t4

    have hexp : a * M * (2 * N + 4) + a ≤ a * Jmax + (a * M - Jmax) := by
      have hJM : Jmax ≤ a * M := by rw [hJ]; exact Nat.mul_le_mul_left _ (by omega)
      have hsplit : a * Jmax = Jmax + (a - 1) * Jmax := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega]
        ring
      have hbig : a * (M * (2 * N + 3) + 1) ≤ (a - 1) * Jmax := by
        rw [mul_comm a]
        exact Nat.mul_le_mul (by omega) hJa
      have hid : a * M * (2 * N + 4) + a = a * M + a * (M * (2 * N + 3) + 1) := by ring
      omega
    have hR : 2 ^ a * V ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add, hV, hW, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      rw [show a * M * (2 * N + 4) + a = a + a * M * (2 * N + 4) by ring] at hexp
      exact hexp
    have hV0 : 0 < V := by linarith
    have hRpos : 0 ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := by positivity
    calc _ ≤ C9 N D M g cP Ga * V := hLHS
      _ < 2 ^ a * V := mul_lt_mul_of_pos_right (ha4.trans ha2a) hV0
      _ ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := hR
      _ ≤ _ := le_mul_of_one_le_right hRpos hbr
  ·
    rw [hkc, hLc]
    have hNB : ((N : ℝ) + 1) * Bℓ < 2 ^ a := by linarith
    have hLr0 : 0 < Lr := by linarith
    calc ((N : ℝ) + 1) * Lr * Bℓ = Lr * (((N : ℝ) + 1) * Bℓ) := by ring
      _ < Lr * 2 ^ a := mul_lt_mul_of_pos_left hNB hLr0
      _ ≤ Lr * 2 ^ (a * (2 * m)) := mul_le_mul_of_nonneg_left h2a hLr0.le
      _ = W := hWL.symm
      _ ≤ 2 * Real.pi * W := le_mul_of_one_le_left hW0.le (by linarith [Real.two_le_pi])

end Matveev.Baker

end
