import Conjectures.Goldbach.Ogp02GowersShort.Tighten
import Conjectures.Goldbach.Ogp02GowersShort.CRT

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem choose_length {R : ℝ} {N p : ℕ} (hr : 2 ≤ R) (hn : R^p ≤ N) :
    ∃ H : ℕ, 0 < H ∧ R^p*H ≤ N ∧ (N:ℝ) ≤ R^(p+1)*H := by
  have hp : 0 < R := by linarith
  let H := ⌊(N:ℝ)/R^p⌋₊
  have h₀ : 1 ≤ (N:ℝ)/R^p := (one_le_div (by positivity)).mpr hn
  have hh : 1 ≤ H := Nat.floor_pos.mpr h₀
  have hh' : (1:ℝ) ≤ H := by exact_mod_cast hh
  have h₁ : (H:ℝ) ≤ (N:ℝ)/R^p := Nat.floor_le (by positivity)
  have h₂ : (N:ℝ)/R^p < H+1 := Nat.lt_floor_add_one _
  refine ⟨H,hh,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp h₁
  · rw [pow_succ,mul_assoc,mul_comm _ (R*H),← div_le_iff₀ (by positivity)]
    exact h₂.le.trans (by nlinarith)

theorem small_err {A B N k J : ℕ} {F : ℝ} (ha : (16:ℝ) ≤ A)
    (hab : (N:ℝ) ≤ 16*(A*B:ℝ)) (hN : (A:ℝ)^J ≤ N) (hJ : k + 4 ≤ J)
    (hB : 0 < B) (hF : F ≤ (A:ℝ)^k) :
    F/(A*B:ℝ) < 1/2 := by
  have h₁ : 0 < (A:ℝ) := by linarith
  have h₂ : (A:ℝ)^(k+4) ≤ N :=
    (pow_le_pow_right₀ (by linarith) hJ).trans hN
  rw [pow_add] at h₂
  have h₃ : (32:ℝ) < (A:ℝ)^4 := by
    have : (16:ℝ)^4 ≤ (A:ℝ)^4 := by gcongr
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_lt_mul_of_pos_left h₃ (by positivity : (0:ℝ) < (A:ℝ)^k)]

theorem small_enough {A B N J l : ℕ} {T : ℝ} (ha : (16:ℝ) ≤ A) (hB : 0 < B)
    (hab : (N:ℝ) ≤ 16*(A*B:ℝ)) (hN : (A:ℝ)^J ≤ N)
    (hJ : 2 * (2*(2^l)+4) * 6 + 5 ≤ J) (ht : T ≤ A) :
    (smallScale l A)^6 * (T / (A*B:ℝ)) < 1/2 := by
  have hA : 0 < (A:ℝ) := by linarith
  rw [← mul_div_assoc]
  have hle : 2*(A:ℝ) ≤ (A:ℝ)^2 := by nlinarith
  have h : (smallScale l A)^6 ≤ (A:ℝ)^(2 * (2*(2^l)+4) * 6) := by
    unfold smallScale
    rw [pow_mul (A:ℝ),pow_mul (A:ℝ)]
    gcongr
  refine small_err (k:=2 * (2*(2^l)+4) * 6 + 1) ha hab hN (by omega) hB ?_
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (smallScale l A)^6)).trans
    (mul_le_mul_of_nonneg_right h hA.le)

theorem atom_length {A B N H : ℕ} {R T : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hab : (N:ℝ) ≤ 16*(A*B:ℝ)) (hr : 16 ≤ R) (ht : T ≤ R)
    (hh : R^8 * H ≤ N) :
    32 * (R^4 * (T/(A*B:ℝ))) * H ≤ 1 := by
  have hR : 0 < R := by linarith
  have h₁ : 512*R^5 ≤ R^8 := by
    have hl : (16:ℝ)^3 ≤ R^3 := by gcongr
    linarith [mul_le_mul_of_nonneg_right (show 512 ≤ R^3 by linarith)
      (by positivity : 0 ≤ R^5)]
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R^4 * H)]

theorem crt_enough {A B N H l J : ℕ} {E : ℝ} (ha : E ≤ A) (he : 16 ≤ E)
    (hl : (2:ℝ)^l ≤ E) (hB : 0 < B) (hab : (N:ℝ) ≤ 16*(A*B:ℝ))
    (hN : (A:ℝ)^J ≤ N) (hJ : 2*(2^l)+8 ≤ J)
    (hh : E^4*H ≤ N) : crtLoss l A H (1/B) < 1/E := by
  have hA : (16:ℝ) ≤ A := he.trans ha
  have ha₀ : 0 < (A:ℝ) := by linarith
  have he₀ : 0 < E := by linarith
  have he₁ : 1 + (2:ℝ)^l ≤ (A:ℝ)^2 := by nlinarith
  have he₂ : (2*A:ℝ)^(2^l) ≤ (A:ℝ)^(2*(2^l)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have he₃ : E * ((1 + (2:ℝ)^l) * (2*A:ℝ)^(2^l)) * A ≤ (A:ℝ)^(2*(2^l)+4) := by
    rw [pow_add,show (A:ℝ)^(2*(2^l)) * A^4 =
      A * ((A:ℝ)^2 * (A:ℝ)^(2*(2^l))) * A by ring]
    gcongr
  have he₄ := small_err hA hab hN (by omega) hB he₃
  have he₅ : E*H/(A*B:ℝ) < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have ht : 64*E ≤ E^4 := by
      have h₆ : (16:ℝ)^3 ≤ E^3 := by gcongr
      linarith [mul_le_mul_of_nonneg_left (show 64 ≤ E^3 by linarith) he₀.le]
    linarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) H),
      show (0:ℝ) < A*B by positivity]
  rw [lt_div_iff₀ he₀]
  have heq : crtLoss l A H (1/B) * E =
      E * ((1 + (2:ℝ)^l) * (2*A:ℝ)^(2^l)) * A/(A*B:ℝ) + E*H/(A*B:ℝ) := by
    unfold crtLoss
    field_simp
  rw [heq]
  linarith

end OGPWindow.High
