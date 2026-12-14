import Conjectures.Goldbach.Ogp02GowersShort.CharacterLines
import Conjectures.Goldbach.Ogp02GowersShort.Major

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

open OGPWindow.Arc

theorem phase_conj (t : ℝ) : addPhase (-t) = star (addPhase t) := by
  simp only [addPhase,Complex.star_def,← Complex.exp_conj,Complex.ofReal_neg,
    mul_neg,neg_mul,map_mul,Complex.conj_ofReal,Complex.conj_I]

theorem phase_nat_pow (t : ℝ) (b : ℕ) : addPhase (t*b) = (addPhase t)^b := by
  induction b with
  | zero => simp [addPhase]
  | succ b ih => rw [Nat.cast_succ,mul_add,mul_one,phase_add,ih,pow_succ]

theorem round_phase (t : ℝ) :
    4*|t - round t| ≤ ‖addPhase t - 1‖ := by
  let u := t - round t
  have hx : addPhase t = addPhase u := by
    have he : t = u + round t := (sub_add_cancel t _).symm
    exact (congrArg addPhase he).trans (by rw [phase_add,phase_int,mul_one])
  have hur : |u| ≤ 1/2 := abs_sub_round t
  have hp := Real.pi_pos
  have hπ : |Real.pi * u| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left hur hp.le]
  have hs := Real.mul_abs_le_abs_sin hπ
  rw [abs_mul,abs_of_pos hp,← mul_assoc,div_mul_cancel₀ _ hp.ne'] at hs
  rw [hx,addPhase,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * u / 2 = Real.pi*u by ring]
  change 4*|u| ≤ _
  linarith

theorem geom_near {B : ℕ} {D t : ℝ} (hb : 0 < B) (hd : 0 < D)
    (h : 1/D ≤ ‖𝔼 b ∈ range B, addPhase (t*b)‖) :
    near t (D/B) := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  let S := ∑ b ∈ range B, (addPhase t)^b
  have hu : ‖S‖ * ‖addPhase t - 1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold S
    rw [geom_sum_mul]
    simpa [norm_pow,phase_norm,one_add_one_eq_two] using norm_sub_le ((addPhase t)^B) (1:ℂ)
  simp only [phase_nat_pow,expect_eq_sum_div_card,card_range,norm_div,Complex.norm_natCast] at h
  have hh : (B:ℝ)/D ≤ ‖S‖ := by
    rw [le_div_iff₀ hB] at h
    simpa only [S,one_div,mul_comm (D⁻¹),← div_eq_mul_inv] using h
  have hhi : (B:ℝ)/D * (4*|t-round t|) ≤ 2 :=
    (mul_le_mul hh (round_phase t) (by positivity) (norm_nonneg S)).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hhi
  exact ⟨round t,by rw [le_div_iff₀ hB]; linarith⟩

theorem near_multiple {t e : ℝ} (h : near t e) (n : ℕ) :
    ‖addPhase (t*n)-1‖ ≤ 16 * e * n := by
  obtain ⟨p,hp⟩ := h
  have hh := phase_diff ((p*n:ℤ):ℝ) ((t-(p:ℝ))*n)
  rw [phase_int,Int.cast_mul,Int.cast_natCast,
    show (p:ℝ)*n + (t-p)*n = t*n by ring,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hh
  refine hh.trans ?_
  rw [← mul_assoc]
  gcongr

variable {N : ℕ} [NeZero N]

theorem character_rep (k : ZMod N) (n : ℕ) :
    character k n = addPhase (fraction k * n) := by
  have h : k*n = (((k.val:ℤ) * n:ℤ) : ZMod N) := by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [character,h,ZMod.stdAddChar_coe,addPhase,fraction]
  congr 1
  push_cast
  ring

theorem dilate_rep (k : ZMod N) (a b : ℕ) :
    character ((a:ZMod N)*k) b = addPhase (a * fraction k * b) := by
  have h := character_rep k (a*b)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  rw [show (a:ℝ) * fraction k * b = fraction k * (a*b) by ring,← h]
  unfold character
  ring_nf

end OGPWindow.High
