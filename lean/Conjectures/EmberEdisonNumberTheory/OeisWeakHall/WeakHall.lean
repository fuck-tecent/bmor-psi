import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisAbcNaturalConstants.NaturalConstants

/-
SPDX-License-Identifier: MIT
Based on the formalization by Mark Vladimir Prizmic.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/29a7eb0ae0cd519dcfa63a843d899efddb5f7c78/lean/openai_unconditional/MarkPort/WeakHall.lean
Adapted for Goldbach.

MIT License

Copyright (c) 2026 Mark Vladimir Prizmic

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

open Real

namespace Hall

def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * (|x| : ℝ) ^ e

def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e

end Hall

 

namespace WeakHallFromAlpoge

open AbcInequalityRationals AbcInequalityRationals.AbcStatement

 
lemma rad_le_of_primes_dvd {m M : ℕ} (hM : 0 < M)
    (h : ∀ p, p.Prime → p ∣ m → p ∣ M) : naturalRadical m ≤ M := by
  have hsub : m.primeFactors ⊆ M.primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, h p hp.1 hp.2.1, hM.ne'⟩
  unfold naturalRadical
  exact Nat.le_of_dvd hM
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _))



 
lemma abc_gcd {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (hab : NaturalInequalityAt ε K)
    {A B C P : ℕ} (hA : 0 < A) (hB : 0 < B) (hsum : A + B = C) (hP : 0 < P)
    (hPdiv : ∀ p, p.Prime → p ∣ A * C → p ∣ P) :
    (C : ℝ) ≤ K * ((P : ℝ) * B) ^ (1 + ε) := by
  have hC : 0 < C := by omega
  set g := Nat.gcd A C with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  have hgA : g ∣ A := Nat.gcd_dvd_left A C
  have hgC : g ∣ C := Nat.gcd_dvd_right A C
  have hgB : g ∣ B := by
    have : B = C - A := by omega
    rw [this]; exact Nat.dvd_sub hgC hgA
  obtain ⟨a, ha⟩ := hgA
  obtain ⟨b, hb⟩ := hgB
  obtain ⟨c, hc⟩ := hgC
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have habc : a + b = c := by
    have : g * (a + b) = g * c := by rw [mul_add, ← ha, ← hb, ← hc, hsum]
    exact Nat.eq_of_mul_eq_mul_left hg0 this
  have hcop : Nat.Coprime a c := by
    have := Nat.coprime_div_gcd_div_gcd (m := A) (n := C) (by rw [← hg]; exact hg0)
    rw [← hg, ha, hc, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
    exact this
  have hcopab : Nat.Coprime a b := by
    rw [← habc] at hcop
    exact Nat.coprime_add_self_right.mp (by rwa [add_comm] at hcop)
  have key := hab a b c ha0 hb0 hcopab habc
  have hc0 : 0 < c := by omega
  
  have hrad : naturalRadical (a * b * c) ≤ P * b := by
    apply rad_le_of_primes_dvd (Nat.mul_pos hP hb0)
    intro p hp hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
      · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_right (ha ▸ Dvd.dvd.mul_left h2 g) C)) b
      · exact Dvd.dvd.mul_left h2 P
    · exact Dvd.dvd.mul_right (hPdiv p hp (Dvd.dvd.mul_left (hc ▸ Dvd.dvd.mul_left h1 g) A)) b
  have hradR : (naturalRadical (a * b * c) : ℝ) ≤ (P : ℝ) * b := by exact_mod_cast hrad
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have h1 : (c : ℝ) ≤ K * ((P : ℝ) * b) ^ (1 + ε) :=
    key.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hradR (by linarith)) hK)
  have hCR : (C : ℝ) = g * c := by rw [hc]; push_cast; ring
  have hBR : (B : ℝ) = g * b := by rw [hb]; push_cast; ring
  rw [hCR, hBR]
  have hpos : (0 : ℝ) ≤ (P : ℝ) * b := by positivity
  calc (g : ℝ) * c ≤ g * (K * ((P : ℝ) * b) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * ((g : ℝ) * ((P : ℝ) * b) ^ (1 + ε)) := by ring
    _ ≤ K * ((g : ℝ) ^ (1 + ε) * ((P : ℝ) * b) ^ (1 + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hpos _)
        calc (g : ℝ) = (g : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (g : ℝ) ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hgR (by linarith)
    _ = K * ((P : ℝ) * (g * b)) ^ (1 + ε) := by
        rw [← Real.mul_rpow (by positivity) hpos]; ring_nf


 
lemma hall_real {X Y D H K e : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hD : 0 < D) (hK : 0 < K)
    (he : 0 < e) (he6 : e ≤ 1 / 6) (hXH : X ^ (3 : ℕ) ≤ H) (hYH : Y ^ (2 : ℕ) ≤ H)
    (habc : H ≤ K * (X * Y * D) ^ (1 + e)) :
    Real.exp (-(Real.log K) / (1 + e)) * X ^ ((1 : ℝ) / 2 - 3 * e) ≤ D := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have hH0 : 0 < H := lt_of_lt_of_le (pow_pos hX0 3) hXH
  have hXYD : 0 < X * Y * D := by positivity
  
  have lH := Real.log_le_log hH0 habc
  rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos hXYD _).ne', Real.log_rpow hXYD,
    Real.log_mul (by positivity) hD.ne', Real.log_mul hX0.ne' hY0.ne'] at lH
  have lX3 := Real.log_le_log (pow_pos hX0 3) hXH
  have lY2 := Real.log_le_log (pow_pos hY0 2) hYH
  rw [Real.log_pow] at lX3 lY2
  push_cast at lX3 lY2
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  
  have key : (1 + e) * Real.log D ≥ (1 + e) * ((1 / 2 - 3 * e) * Real.log X) - Real.log K := by
    nlinarith [mul_nonneg he.le hlX, mul_nonneg (mul_nonneg he.le he.le) hlX,
      mul_nonneg he.le (sub_nonneg.mpr lX3), mul_nonneg he.le (sub_nonneg.mpr lY2)]
  have key' : Real.log D ≥ -(Real.log K) / (1 + e) + (1 / 2 - 3 * e) * Real.log X := by
    have h1e : 0 < 1 + e := by linarith
    rw [ge_iff_le, div_add' _ _ _ h1e.ne', div_le_iff₀ h1e]
    linarith
  rw [Real.rpow_def_of_pos hX0, ← Real.exp_add, ← Real.exp_log hD]
  apply Real.exp_le_exp.mpr
  linarith

lemma tower_pos (m : ℕ) : 0 < tower 3 m := by
  show 0 < 2 ^ tower 2 m
  positivity


 
theorem weak_hall_of_weak (h : AbcInequalityRationals.WeakStatement) (ε : ℝ) (hε : ε > 0) :
    Hall.HallConjectureExp (2⁻¹ - ε) := by
  obtain ⟨n1, hn1'⟩ := exists_nat_gt (3 / ε)
  rw [div_lt_iff₀ hε] at hn1'
  obtain ⟨n2, hn2'⟩ := exists_nat_gt (6 : ℝ)
  have hn1 : (0 : ℝ) < ((n1 + n2 : ℕ) : ℝ) + 1 := by positivity
  have h3n : 3 < (((n1 + n2 : ℕ) : ℝ) + 1) * ε := by
    push_cast
    have : (0 : ℝ) ≤ (n2 : ℝ) := Nat.cast_nonneg n2
    nlinarith
  have h6n : (6 : ℝ) < ((n1 + n2 : ℕ) : ℝ) + 1 := by
    push_cast
    have : (0 : ℝ) ≤ (n1 : ℝ) := Nat.cast_nonneg n1
    linarith
  clear hn1' hn2'
  generalize n1 + n2 = n at hn1 h3n h6n
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ((n : ℝ) + 1)⁻¹ := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηε : 3 * η ≤ ε := by
    rw [hη, ← div_eq_mul_inv, div_le_iff₀ hn1, mul_comm]
    exact h3n.le
  have hη6 : η ≤ 1 / 6 := by
    rw [hη, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h6n.le
  obtain ⟨T, hTpos, hab⟩ := h n
  have hab' : NaturalInequalityAt η (T : ℕ) := by
    rw [hη, ← one_div]; exact hab
  clear hη hab h3n h6n
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ((T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hKdef] at hab'
  have hK : 0 < K := by rw [hKdef]; exact_mod_cast hTpos
  have hK1 : 1 ≤ K := by rw [hKdef]; exact_mod_cast hTpos
  clear hKdef
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = Real.exp (-(Real.log K) / (1 + η)) := ⟨_, rfl⟩
  have hc0pos : 0 < c0 := by rw [hc0]; exact Real.exp_pos _
  have hc01 : c0 ≤ 1 := by
    rw [hc0, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.log_nonneg hK1]) (by linarith)
  have hcore : ∀ {X Y D H : ℝ}, 1 ≤ X → 1 ≤ Y → 0 < D → X ^ (3 : ℕ) ≤ H → Y ^ (2 : ℕ) ≤ H →
      H ≤ K * (X * Y * D) ^ (1 + η) → c0 * X ^ ((1 : ℝ) / 2 - 3 * η) ≤ D := by
    intro X Y D H hX hY hD hXH hYH habc
    rw [hc0]
    exact hall_real hX hY hD hK hη0 hη6 hXH hYH habc
  clear hc0
  refine ⟨min c0 1 / 2, by positivity, ?_⟩
  intro x y hxy
  have hCle1 : min c0 1 / 2 ≤ 1 / 2 := by
    have := min_le_right c0 1; linarith
  have hCle : min c0 1 / 2 * 2 ≤ c0 := by
    have := min_le_left c0 1; linarith
  
  set e : ℝ := 2⁻¹ - ε with he
  have he3 : e ≤ 3 := by rw [he]; linarith
  
  have hk : y ^ 2 - x ^ 3 ≠ 0 := sub_ne_zero.mpr hxy
  have hk1 : (1 : ℝ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs hk
  rcases lt_trichotomy x 0 with hx | hx | hx
  · 
    have hax : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx.ne
    have hbig : |(x : ℝ)| ^ (3 : ℕ) ≤ ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) := by
      have hx3 : x ^ 3 < 0 := Odd.pow_neg (by decide) hx
      have habs : |y ^ 2 - x ^ 3| = y ^ 2 - x ^ 3 := abs_of_pos (by nlinarith [sq_nonneg y])
      rw [habs, abs_of_neg (show (x : ℝ) < 0 by exact_mod_cast hx)]
      push_cast
      nlinarith [sq_nonneg (y : ℝ)]
    have hpow : |(x : ℝ)| ^ e ≤ |(x : ℝ)| ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hax (by push_cast; linarith)
    have hpos : 0 < |(x : ℝ)| ^ e := Real.rpow_pos_of_pos (by linarith) _
    show ((|y ^ 2 - x ^ 3| : ℤ) : ℝ) > min c0 1 / 2 * |(x : ℝ)| ^ e
    nlinarith
  · 
    subst hx
    have h0 : |((0 : ℤ) : ℝ)| ^ e ≤ 1 := by
      simp only [Int.cast_zero, abs_zero]
      rcases eq_or_ne e 0 with h | h
      · rw [h, Real.rpow_zero]
      · rw [Real.zero_rpow h]; norm_num
    show ((|y ^ 2 - (0 : ℤ) ^ 3| : ℤ) : ℝ) > min c0 1 / 2 * |((0 : ℤ) : ℝ)| ^ e
    have hC0 : 0 < min c0 1 / 2 := by positivity
    have hmul : min c0 1 / 2 * |((0 : ℤ) : ℝ)| ^ e ≤ min c0 1 / 2 := by
      have := mul_le_mul_of_nonneg_left h0 hC0.le
      rwa [mul_one] at this
    exact lt_of_le_of_lt hmul (lt_of_le_of_lt hCle1 (lt_of_lt_of_le (by norm_num) hk1))
  · 
    obtain ⟨X, rfl⟩ : ∃ X : ℕ, x = X := ⟨x.toNat, (Int.toNat_of_nonneg hx.le).symm⟩
    have hX1 : 1 ≤ X := by exact_mod_cast hx
    have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have habsx : |((X : ℤ) : ℝ)| = (X : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    show ((|y ^ 2 - (X : ℤ) ^ 3| : ℤ) : ℝ) > min c0 1 / 2 * |((X : ℤ) : ℝ)| ^ e
    rw [habsx]
    have hpos : 0 < (X : ℝ) ^ e := Real.rpow_pos_of_pos (by linarith) _
    
    have hexp : (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * η) ≥ (X : ℝ) ^ e := by
      apply Real.rpow_le_rpow_of_exponent_le hXR
      rw [he]; linarith
    suffices hmain : c0 * (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * η) ≤ ((|y ^ 2 - (X : ℤ) ^ 3| : ℤ) : ℝ) by
      nlinarith
    
    set Y : ℕ := y.natAbs with hYdef
    have hy2 : y ^ 2 = (Y : ℤ) ^ 2 := by rw [hYdef, Int.natCast_natAbs, sq_abs]
    rcases Nat.eq_zero_or_pos Y with hY0 | hYpos
    · 
      have hy0 : y ^ 2 = 0 := by rw [hy2, hY0]; simp
      rw [hy0, zero_sub, abs_neg]
      have hX3 : ((|(X : ℤ) ^ 3| : ℤ) : ℝ) = (X : ℝ) ^ (3 : ℕ) := by
        rw [abs_of_nonneg (by positivity)]; push_cast; ring
      rw [hX3]
      have hpw : (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * η) ≤ (X : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hXR (by push_cast; linarith)
      have hp0 : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - 3 * η) := (Real.rpow_pos_of_pos (by linarith) _).le
      nlinarith
    · have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hYpos
      rw [hy2]
      rcases lt_or_gt_of_ne (show Y ^ 2 ≠ X ^ 3 by
        intro hEq; apply hxy; rw [hy2]; exact_mod_cast hEq) with hlt | hgt
      · 
        set D : ℕ := X ^ 3 - Y ^ 2 with hD
        have hDpos : 0 < D := by omega
        have hsum : Y ^ 2 + D = X ^ 3 := by omega
        have habs : ((|(Y : ℤ) ^ 2 - (X : ℤ) ^ 3| : ℤ) : ℝ) = (D : ℝ) := by
          have : (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 = -(D : ℤ) := by
            have := congrArg (Nat.cast : ℕ → ℤ) hsum; push_cast at this; linarith
          rw [this, abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
        rw [habs]
        have hA := abc_gcd hη0.le hK.le hab' (A := Y ^ 2) (B := D) (C := X ^ 3) (P := X * Y)
          (by positivity) hDpos hsum (by positivity) (by
            intro p hp hdvd
            rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
            · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h1) X
            · exact Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h1) Y)
        push_cast at hA
        exact hcore (H := (X : ℝ) ^ 3) hXR hYR (by exact_mod_cast hDpos) le_rfl
          (by exact_mod_cast (show Y ^ 2 ≤ X ^ 3 by omega)) (by linarith [hA])
      · 
        set D : ℕ := Y ^ 2 - X ^ 3 with hD
        have hDpos : 0 < D := by omega
        have hsum : X ^ 3 + D = Y ^ 2 := by omega
        have habs : ((|(Y : ℤ) ^ 2 - (X : ℤ) ^ 3| : ℤ) : ℝ) = (D : ℝ) := by
          have : (Y : ℤ) ^ 2 - (X : ℤ) ^ 3 = (D : ℤ) := by
            have := congrArg (Nat.cast : ℕ → ℤ) hsum; push_cast at this; linarith
          rw [this, abs_of_nonneg (by positivity)]; push_cast; ring
        rw [habs]
        have hA := abc_gcd hη0.le hK.le hab' (A := X ^ 3) (B := D) (C := Y ^ 2) (P := X * Y)
          (by positivity) hDpos hsum (by positivity) (by
            intro p hp hdvd
            rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | h1
            · exact Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h1) Y
            · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h1) X)
        push_cast at hA
        exact hcore (H := (Y : ℝ) ^ 2) hXR hYR (by exact_mod_cast hDpos)
          (by exact_mod_cast (show X ^ 3 ≤ Y ^ 2 by omega)) le_rfl (by linarith [hA])

end WeakHallFromAlpoge
