import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace OddCenterTable32Pos

-- Rows give two generators modulo squares, an optional square root of minus one,
-- and residue representations with a square root and three exponent bits.
private def rows : List (ℕ × ℕ × ℕ × List ℕ) := [
  (1, 1, 0, []),
  (1, 1, 0, []),
  (1, 1, 1, []),
  (1, 1, 0, [0, 16]),
  (1, 1, 0, [0, 24]),
  (1, 1, 3, []),
  (1, 1, 0, [0, 40, 0]),
  (1, 1, 0, [0, 48, 32, 41]),
  (3, 1, 0, [0, 56, 0, 58]),
  (1, 1, 0, [0, 64, 41, 0, 56]),
  (1, 1, 7, []),
  (1, 1, 0, [0, 80, 65, 48, 72, 56]),
  (5, 1, 0, [0, 88, 0, 0, 0, 90]),
  (1, 1, 8, []),
  (1, 1, 0, [0, 104, 0, 73, 0, 89, 0]),
  (2, 1, 0, [0, 112, 114, 0, 104, 0, 0, 107]),
  (3, 1, 0, [0, 120, 0, 122, 0, 107, 0, 105]),
  (1, 1, 13, []),
  (1, 1, 0, [0, 136, 0, 0, 0, 89, 0, 104, 0]),
  (1, 1, 0, [0, 144, 105, 121, 136, 80, 112, 88, 97, 128]),
  (3, 1, 0, [0, 152, 0, 154, 0, 0, 0, 138, 0, 136]),
  (2, 1, 0, [0, 160, 162, 0, 152, 137, 0, 0, 154, 0, 139]),
  (1, 1, 0, [0, 168, 0, 136, 0, 120, 0, 105, 0, 152, 0]),
  (1, 1, 0, [0, 176, 144, 128, 168, 121, 96, 153, 104, 160, 137, 113]),
  (5, 7, 0, [0, 184, 0, 0, 0, 186, 0, 188, 0, 0, 0, 190]),
  (1, 1, 18, []),
  (1, 1, 21, []),
  (1, 1, 0, [0, 208, 177, 0, 200, 161, 0, 112, 137, 0, 152, 185, 0, 128]),
  (5, 1, 0, [0, 216, 0, 185, 0, 218, 0, 0, 0, 200, 0, 203, 0, 186]),
  (1, 1, 17, []),
  (7, 1, 0, [0, 232, 0, 0, 0, 0, 0, 234, 0, 0, 0, 185, 0, 186, 0]),
  (1, 1, 0, [0, 240, 184, 161, 232, 200, 209, 168, 128, 224, 136, 153, 177, 193, 144, 217]),
  (3, 1, 0, [0, 248, 0, 250, 0, 235, 0, 217, 0, 232, 0, 218, 0, 203, 0, 201]),
  (5, 1, 0, [0, 256, 201, 0, 248, 258, 0, 227, 225, 0, 203, 0, 0, 251, 234, 0, 232]),
  (1, 1, 21, []),
  (2, 1, 0, [0, 272, 274, 251, 264, 0, 217, 0, 266, 256, 0, 208, 219, 211, 0, 0, 248, 259]),
  (5, 1, 0, [0, 280, 0, 0, 0, 282, 0, 235, 0, 0, 0, 249, 0, 232, 0, 0, 0, 250]),
  (1, 1, 31, []),
  (1, 1, 0, [0, 296, 0, 185, 0, 232, 0, 216, 0, 280, 0, 248, 0, 265, 0, 169, 0, 200, 0]),
  (2, 1, 0, [0, 304, 306, 0, 296, 234, 0, 283, 298, 0, 256, 274, 0, 0, 273, 0, 280, 233, 0, 259]),
  (3, 7, 0, [0, 312, 0, 314, 0, 0, 0, 316, 0, 296, 0, 303, 0, 299, 0, 0, 0, 301, 0, 319]),
  (1, 1, 32, []),
  (11, 1, 0, [0, 328, 0, 0, 0, 249, 0, 0, 0, 0, 0, 330, 0, 251, 0, 0, 0, 297, 0, 299, 0]),
  (1, 1, 0, [0, 336, 217, 241, 328, 273, 288, 297, 257, 320, 224, 176, 209, 184, 264, 248, 312, 192, 305, 233, 201, 280]),
  (3, 1, 0, [0, 344, 0, 346, 0, 296, 0, 281, 0, 328, 0, 0, 0, 315, 0, 298, 0, 331, 0, 313, 0, 283]),
  (2, 1, 0, [0, 352, 354, 0, 344, 0, 0, 299, 346, 0, 0, 257, 0, 331, 273, 0, 328, 274, 0, 296, 0, 0, 259]),
  (1, 1, 0, [0, 360, 0, 312, 0, 249, 0, 217, 0, 344, 0, 297, 0, 232, 0, 265, 0, 281, 0, 201, 0, 329, 0]),
  (1, 1, 0, [0, 368, 320, 280, 360, 233, 296, 240, 264, 352, 257, 329, 192, 305, 200, 225, 344, 312, 208, 273, 289, 248, 337, 217]),
  (5, 7, 0, [0, 376, 0, 0, 0, 378, 0, 380, 0, 0, 0, 350, 0, 383, 0, 0, 0, 349, 0, 347, 0, 0, 0, 345]),
  (1, 1, 0, [0, 384, 312, 297, 376, 257, 217, 0, 232, 368, 209, 264, 201, 345, 0, 328, 360, 321, 240, 249, 273, 0, 288, 304, 353]),
  (1, 1, 43, []),
  (5, 1, 0, [0, 400, 353, 0, 392, 402, 0, 323, 297, 0, 355, 298, 0, 344, 346, 0, 376, 0, 0, 320, 394, 0, 379, 370, 0, 368]),
  (5, 1, 0, [0, 408, 0, 361, 0, 410, 0, 395, 0, 392, 0, 347, 0, 0, 0, 363, 0, 328, 0, 331, 0, 378, 0, 345, 0, 376]),
  (1, 1, 30, []),
  (1, 1, 0, [0, 424, 0, 0, 0, 377, 0, 328, 0, 0, 0, 249, 0, 344, 0, 0, 0, 281, 0, 296, 0, 0, 0, 233, 0, 392, 0]),
  (2, 1, 0, [0, 432, 434, 371, 424, 0, 385, 330, 426, 416, 0, 0, 387, 346, 304, 0, 408, 394, 418, 393, 0, 345, 0, 411, 329, 0, 368, 307]),
  (3, 5, 0, [0, 440, 0, 442, 0, 444, 0, 0, 0, 424, 0, 429, 0, 412, 0, 446, 0, 415, 0, 410, 0, 0, 0, 430, 0, 408, 0, 426]),
  (5, 1, 0, [0, 448, 353, 0, 440, 450, 0, 392, 401, 0, 355, 418, 0, 379, 377, 0, 424, 402, 0, 0, 442, 0, 395, 426, 0, 416, 330, 0, 328]),
  (1, 1, 41, []),
  (1, 1, 0, [0, 464, 289, 384, 456, 408, 337, 320, 369, 448, 417, 353, 296, 313, 281, 240, 440, 248, 393, 360, 344, 256, 400, 425, 273, 432, 376, 264, 304, 328]),
  (7, 13, 0, [0, 472, 0, 0, 0, 0, 0, 474, 0, 0, 0, 425, 0, 476, 0, 0, 0, 427, 0, 430, 0, 0, 0, 429, 0, 0, 0, 0, 0, 479]),
  (1, 1, 50, []),
  (1, 1, 0, [0, 488, 0, 409, 0, 296, 0, 328, 0, 472, 0, 345, 0, 441, 0, 281, 0, 393, 0, 424, 0, 361, 0, 377, 0, 456, 0, 265, 0, 313, 0]),
  (2, 1, 0, [0, 496, 498, 0, 488, 417, 0, 0, 490, 0, 419, 426, 0, 467, 0, 0, 472, 353, 0, 347, 401, 0, 344, 402, 0, 464, 425, 0, 0, 354, 0, 475]),
  (3, 1, 0, [0, 504, 0, 506, 0, 411, 0, 425, 0, 488, 0, 474, 0, 443, 0, 457, 0, 440, 0, 458, 0, 427, 0, 409, 0, 472, 0, 490, 0, 395, 0, 393])
]


private def firstGen (d : ℕ) : ℕ := (rows[d]?.getD (1, 1, 0, [])).1
private def secondGen (d : ℕ) : ℕ := (rows[d]?.getD (1, 1, 0, [])).2.1
private def negRoot (d : ℕ) : ℕ := (rows[d]?.getD (1, 1, 0, [])).2.2.1
private def code (d a : ℕ) : ℕ := ((rows[d]?.getD (1, 1, 0, [])).2.2.2[a]?).getD 0

private def liftResidue (d a : ℕ) : ℕ :=
  let j := code d a
  (j / 8)^2 * (d-1)^(Nat.mod j 2) * (firstGen d)^(Nat.mod (j / 2) 2) * (secondGen d)^(Nat.mod (j / 4) 2)

private def residues (d : ℕ) : Finset ℕ := (Finset.Ico 1 d).filter (fun a => 2*a < d)

private def sign (d : ℕ) (b c : Bool) (a : ℕ) : ℤ :=
  if Nat.Coprime a d then
    let j := code d a
    (-1 : ℤ)^(Nat.mod j 2) * (if b then (-1 : ℤ) else 1)^(Nat.mod (j / 2) 2) *
      (if c then (-1 : ℤ) else 1)^(Nat.mod (j / 4) 2)
  else 0

set_option maxHeartbeats 20000000 in
private theorem cover (d : ℕ) (hd : 2 ≤ d) (h64 : d ≤ 64) :
    if negRoot d = 0 then
      Nat.Coprime (firstGen d) d ∧ Nat.Coprime (secondGen d) d ∧
        ∀ a : Fin 65, a.val ∈ residues d → Nat.Coprime a.val d →
          Nat.Coprime (code d a.val / 8) d ∧ liftResidue d a.val % d = a.val
    else Nat.Coprime (negRoot d) d ∧ ((negRoot d)^2+1) % d = 0 := by
  interval_cases d <;> decide +kernel

private lemma ofReal_re {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hr : ∀ a : ZMod d, (χ a).im = 0) (a : ZMod d) : ((χ a).re : ℂ) = χ a := by
  apply Complex.ext <;> simp [hr]

private lemma unit_value {d : ℕ} (χ : DirichletCharacter ℂ d)
    (hr : ∀ a : ZMod d, (χ a).im = 0) {a : ℕ} (ha : a.Coprime d) :
    χ (a : ZMod d) = 1 ∨ χ (a : ZMod d) = -1 := by
  have hn := χ.unit_norm_eq_one (ZMod.unitOfCoprime a ha)
  rw [ZMod.coe_unitOfCoprime, ← ofReal_re χ hr, Complex.norm_real, Real.norm_eq_abs] at hn
  rcases le_or_gt 0 (χ (a : ZMod d)).re with hp | hm
  · rw [abs_of_nonneg hp] at hn
    left
    rw [← ofReal_re χ hr, hn, Complex.ofReal_one]
  · rw [abs_of_neg hm] at hn
    have hre : (χ (a : ZMod d)).re = -1 := by linarith
    right
    rw [← ofReal_re χ hr, hre]
    norm_num

private lemma zmod_neg_one (d : ℕ) (hd : 2 ≤ d) : ((d-1 : ℕ) : ZMod d) = -1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ d), ZMod.natCast_self, Nat.cast_one, zero_sub]

private lemma sign_values (d : ℕ) (hd : 2 ≤ d) (h64 : d ≤ 64)
    (χ : DirichletCharacter ℂ d) (ho : χ (-1 : ZMod d) = -1)
    (hr : ∀ a : ZMod d, (χ a).im = 0) :
    negRoot d = 0 ∧ ∃ b c : Bool,
      (firstGen d = 1 → b = false) ∧ (secondGen d = 1 → c = false) ∧
      ∀ a ∈ residues d, χ (a : ZMod d) = (sign d b c a : ℂ) := by
  have hdata := cover d hd h64
  have hroot : negRoot d = 0 := by
    by_contra hn
    rw [ite_eq_right hn] at hdata
    have h := congrArg (fun n : ℕ => (n : ZMod d)) hdata.2
    rw [ZMod.natCast_mod, Nat.cast_zero, Nat.cast_add, Nat.cast_pow,
      Nat.cast_one, add_eq_zero_iff_eq_neg] at h
    have hv : χ (negRoot d : ZMod d)^2 = (1 : ℂ) := by
      rcases unit_value χ hr hdata.1 with hg | hg <;> rw [hg] <;> norm_num
    rw [← map_pow, h, ho] at hv
    norm_num at hv
  rw [ite_eq_left hroot] at hdata
  have hc1 := unit_value χ hr hdata.1
  have hc2 := unit_value χ hr hdata.2.1
  have encode (g : ℕ) (hg : χ (g : ZMod d) = 1 ∨ χ (g : ZMod d) = -1) :
      ∃ b : Bool, (g = 1 → b = false) ∧
        χ (g : ZMod d) = (if b then (-1 : ℂ) else 1) := by
    rcases hg with hp | hm
    · exact ⟨false, fun _ => rfl, hp⟩
    · refine ⟨true, fun he => ?_, hm⟩
      subst g
      simp only [Nat.cast_one, map_one] at hm
      norm_num at hm
  obtain ⟨b, hb, hbval⟩ := encode _ hc1
  obtain ⟨c, hc, hcval⟩ := encode _ hc2
  refine ⟨hroot, b, c, hb, hc, fun a ha => ?_⟩
  by_cases hu : a.Coprime d
  · have hab := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
    have ht := hdata.2.2 ⟨a, by omega⟩ ha hu
    have he := congrArg (fun n : ℕ => (n : ZMod d)) ht.2
    rw [ZMod.natCast_mod] at he
    have hsq : χ ((code d a / 8 : ℕ) : ZMod d)^2 = 1 := by
      rcases unit_value χ hr ht.1 with hp | hm
      · simp [hp]
      · norm_num [hm]
    rw [← he]
    simp only [liftResidue, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hsq, one_mul,
      zmod_neg_one d hd, ho, hbval, hcval, sign, ite_eq_left hu]
    cases b <;> cases c <;> push_cast <;> rfl
  · rw [MulChar.map_nonunit χ (fun hh => hu ((ZMod.isUnit_iff_coprime a d).mp hh)), sign, ite_eq_right hu]
    norm_cast

private lemma sign_abs_le (d : ℕ) (b c : Bool) (a : ℕ) :
    |(sign d b c a : ℝ)| ≤ 1 := by
  unfold sign
  split
  · cases b <;> cases c <;> push_cast <;> simp [abs_mul, abs_pow]
  · norm_num

private def scale : ℕ := 1000000

private def sqFloor (n : ℕ) : ℕ := Nat.sqrt (scale^2*n)
private def invFloor (n : ℕ) : ℕ := Nat.sqrt (scale^2/n)

private def pairFloor (d k a : ℕ) : ℤ :=
  (invFloor (k*d+a) : ℤ) - (invFloor (k*d+(d-a)) : ℤ)

private def weight (d a : ℕ) : ℤ :=
  (d : ℤ) * (∑ k ∈ Finset.range 32, pairFloor d k a) +
    2 * ((sqFloor (32*d+(d-a)) : ℤ) - (sqFloor (32*d+a) : ℤ))

private def radUpper (d a : ℕ) : ℤ := (d : ℤ) * (pairFloor d 32 a + 1)

private def err (d : ℕ) : ℤ := 32 * (d : ℤ) + 2

set_option maxHeartbeats 25000000 in
private theorem check (d : ℕ) (hd : 2 ≤ d) (h64 : d ≤ 64) :
    negRoot d = 0 → ∀ b c : Bool, (firstGen d = 1 → b = false) →
      (secondGen d = 1 → c = false) →
      (d : ℤ) * (scale : ℤ) ≤ 4 * ∑ a ∈ residues d,
        (sign d b c a * weight d a - err d - radUpper d a) := by
  interval_cases d <;> decide +kernel


noncomputable def delta (d k a : ℕ) : ℝ :=
  (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹

noncomputable def correction (d K a : ℕ) : ℝ :=
  (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))

private lemma sq_bounds (n : ℕ) :
    (sqFloor n : ℝ) ≤ (scale : ℝ) * Real.sqrt n ∧
    (scale : ℝ) * Real.sqrt n ≤ (sqFloor n : ℝ) + 1 := by
  have h₁ : (sqFloor n)^2 ≤ scale^2*n := Nat.sqrt_le' _
  have h₂ : scale^2*n ≤ (sqFloor n + 1)^2 := (Nat.lt_succ_sqrt' _).le
  have h₁' : (sqFloor n : ℝ)^2 ≤ (scale : ℝ)^2*(n : ℝ) := by exact_mod_cast h₁
  have h₂' : (scale : ℝ)^2*(n : ℝ) ≤ ((sqFloor n : ℝ)+1)^2 := by exact_mod_cast h₂
  rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow] at h₁' h₂'
  exact ⟨(sq_le_sq₀ (by positivity) (by positivity)).mp h₁',
    (sq_le_sq₀ (by positivity) (by positivity)).mp h₂'⟩

private lemma inv_bounds {n : ℕ} (hn : 0 < n) :
    (invFloor n : ℝ) ≤ (scale : ℝ) * (Real.sqrt n)⁻¹ ∧
    (scale : ℝ) * (Real.sqrt n)⁻¹ ≤ (invFloor n : ℝ) + 1 := by
  have h₁ : (invFloor n)^2*n ≤ scale^2 := (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le' _)
  have h₂ : scale^2 ≤ (invFloor n + 1)^2*n := ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt' _)).le
  have h₁' : (invFloor n : ℝ)^2*(n : ℝ) ≤ (scale : ℝ)^2 := by exact_mod_cast h₁
  have h₂' : (scale : ℝ)^2 ≤ ((invFloor n : ℝ)+1)^2*(n : ℝ) := by exact_mod_cast h₂
  rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow] at h₁' h₂'
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [← div_eq_mul_inv]
  exact ⟨(le_div_iff₀ hs).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp h₁'),
    (div_le_iff₀ hs).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp h₂')⟩

private lemma delta_error {d a : ℕ} (ha : a ∈ residues d) (k : ℕ) :
    |(scale : ℝ) * delta d k a - (pairFloor d k a : ℝ)| ≤ 1 := by
  have ha' := Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1
  have hf := inv_bounds (n := k*d+a) (by omega)
  have hg := inv_bounds (n := k*d+(d-a)) (by omega)
  rw [abs_le]
  simp only [delta, pairFloor, Int.cast_sub, Int.cast_natCast]
  constructor <;> linarith only [hf.1, hf.2, hg.1, hg.2]

private lemma weight_error {d a : ℕ} (hd : 0 < d) (ha : a ∈ residues d) :
    |((d : ℝ) * (scale : ℝ)) * ((∑ k ∈ Finset.range 32, delta d k a) +
      correction d 32 a) - (weight d a : ℝ)| ≤ (err d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsum : |∑ k ∈ Finset.range 32, ((scale : ℝ) * delta d k a - (pairFloor d k a : ℝ))| ≤ 32 := by
    calc
      _ ≤ ∑ k ∈ Finset.range 32, |(scale : ℝ) * delta d k a - (pairFloor d k a : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range 32, (1 : ℝ) := Finset.sum_le_sum (fun k _ => delta_error ha k)
      _ = 32 := by simp
  let y := 32*d+(d-a)
  let x := 32*d+a
  have hx := sq_bounds x
  have hy := sq_bounds y
  have hroot : |(scale : ℝ) * (Real.sqrt y - Real.sqrt x) -
      ((sqFloor y : ℝ) - (sqFloor x : ℝ))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]
  have heq : ((d : ℝ) * (scale : ℝ)) * ((∑ k ∈ Finset.range 32, delta d k a) +
      correction d 32 a) - (weight d a : ℝ) =
      (d : ℝ) * (∑ k ∈ Finset.range 32, ((scale : ℝ) * delta d k a - (pairFloor d k a : ℝ))) +
        2 * ((scale : ℝ) * (Real.sqrt y - Real.sqrt x) - ((sqFloor y : ℝ) - (sqFloor x : ℝ))) := by
    simp only [weight, correction, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
      Int.cast_sub, Int.cast_natCast, Finset.sum_sub_distrib, ← Finset.mul_sum, x, y]
    field_simp
    ring
  rw [heq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [err, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  linarith only [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) d), hroot]

private lemma radius_bound {d a : ℕ} (ha : a ∈ residues d) :
    ((d : ℝ) * (scale : ℝ)) * delta d 32 a ≤ (radUpper d a : ℝ) := by
  have h := (abs_le.mp (delta_error ha 32)).2
  simp only [radUpper, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)

private lemma approx_bound {d a : ℕ} (hd : 0 < d) (ha : a ∈ residues d) (b c : Bool) :
    ((sign d b c a * weight d a - err d : ℤ) : ℝ) ≤
      ((d : ℝ) * (scale : ℝ)) * ((sign d b c a : ℝ) *
        ((∑ k ∈ Finset.range 32, delta d k a) + correction d 32 a)) := by
  have he := weight_error hd ha
  have h1 : |(sign d b c a : ℝ) * (((d : ℝ) * (scale : ℝ)) *
      ((∑ k ∈ Finset.range 32, delta d k a) + correction d 32 a) - (weight d a : ℝ))| ≤ (err d : ℝ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_abs_le d b c a)).trans he
  have h2 := (abs_le.mp h1).1
  simp only [Int.cast_sub, Int.cast_mul]
  linarith only [sub_nonneg.mpr h2]

private lemma prove_row (d : ℕ) (hd : 0 < d) (h64 : d ≤ 64) (χ : DirichletCharacter ℂ d)
    (ho : χ (-1 : ZMod d) = -1) (hr : ∀ a : ZMod d, (χ a).im = 0) :
    (∑ a ∈ residues d, delta d 32 a) + 1/4 ≤ (∑ a ∈ residues d, χ (a : ZMod d) *
      (((∑ k ∈ Finset.range 32, delta d k a) + correction d 32 a : ℝ) : ℂ)).re := by
  have hd2 : 2 ≤ d := by
    by_contra hd2
    have he : d = 1 := by omega
    subst d
    have hs : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hs, map_one] at ho
    norm_num at ho
  obtain ⟨hroot, b, c, hb, hc, hsign⟩ := sign_values d hd2 h64 χ ho hr
  have hh := check d hd2 h64 hroot b c hb hc
  have hh' : (d : ℝ) * (scale : ℝ) ≤ 4 * ∑ a ∈ residues d,
      ((sign d b c a * weight d a - err d - radUpper d a : ℤ) : ℝ) := by exact_mod_cast hh
  have hterm (a : ℕ) (ha : a ∈ residues d) :
      ((sign d b c a * weight d a - err d - radUpper d a : ℤ) : ℝ) ≤
        ((d : ℝ) * (scale : ℝ)) *
          (((χ (a : ZMod d)) * (((∑ k ∈ Finset.range 32, delta d k a) +
            correction d 32 a : ℝ) : ℂ)).re - delta d 32 a) := by
    have h1 := approx_bound hd ha b c
    have h2 := radius_bound ha
    rw [hsign a ha]
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Int.cast_sub]
    simp only [Int.cast_sub] at h1
    simpa only [mul_sub] using sub_le_sub h1 h2
  have hs := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have hds : 0 < (d : ℝ) * (scale : ℝ) := mul_pos (by exact_mod_cast hd) (by norm_num [scale])
  have h4 := hh'.trans (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4))
  have h4' : (4 * ((d : ℝ) * (scale : ℝ))) * (1/4) ≤ (4 * ((d : ℝ) * (scale : ℝ))) *
      ((∑ a ∈ residues d, (χ (a : ZMod d) *
        (((∑ k ∈ Finset.range 32, delta d k a) + correction d 32 a : ℝ) : ℂ)).re) -
        (∑ a ∈ residues d, delta d 32 a)) := by
    calc
      _ = (d : ℝ) * (scale : ℝ) := by ring
      _ ≤ _ := by simpa only [mul_assoc] using h4
  have hm := (mul_le_mul_iff_of_pos_left (show 0 < 4 * ((d : ℝ) * (scale : ℝ)) by positivity)).mp h4'
  rw [Complex.re_sum]
  linarith only [hm]

end OddCenterTable32Pos

theorem Conjectures.Goldbach.AlpogeOddCenterRealTable32Pos : (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d : ℕ, 0 < d → d ≤ 64 → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 → (∀ a : ZMod d, (χ a).im = 0) →
      radius d 32 + 1/4 ≤ (approximation d 32 χ).re) := by
  classical
  dsimp only
  intro d hd h64 χ _ ho hr
  exact OddCenterTable32Pos.prove_row d hd h64 χ ho hr
