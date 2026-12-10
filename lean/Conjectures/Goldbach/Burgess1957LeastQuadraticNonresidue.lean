import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones

open Filter Finset
open scoped Topology

namespace BurgessNonresidue

abbrev PrefixBound (C : ℝ) : Prop := ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
    ‖(∑ k ∈ range (X+1), (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q)) -
      (if χ = 1 then (X : ℂ) else 0)‖ ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ)))^2

/-- If the first X positive integers were squares modulo p, their quadratic
character sum would agree with the principal character sum term by term. -/
theorem exists_short {C : ℝ} (bound : PrefixBound C) {p X : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hX : 2 ≤ X) (hXp : X < p)
    (hgap : 2 * (C * Real.sqrt (X : ℝ) * (Real.log (2 * (p : ℝ) * (X : ℝ)))^2) < X) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧ ¬ IsSquare (n : ZMod p) := by
  classical
  by_contra! hall
  let χ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (by simp)
  have hχ : χ ≠ 1 := by
    intro he
    have hh := congrArg (fun f : DirichletCharacter ℂ p => f a) he
    have hn := quadraticChar_neg_one_iff_not_isSquare.mpr ha
    have hbad : (-1 : ℂ) = 1 := by
      simpa [χ, MulChar.ringHomComp_apply, hn, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)] using hh
    norm_num at hbad
  let S := fun (f : DirichletCharacter ℂ p) =>
    ∑ k ∈ range (X+1), (ArithmeticFunction.vonMangoldt k : ℂ) * f (k : ZMod p)
  have heq : S χ = S 1 := by
    apply sum_congr rfl
    intro k hk
    have hkX := mem_range.mp hk
    by_cases hk0 : k = 0
    · subst k; simp
    have hkpos : 1 ≤ k := by omega
    have hkne : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hkpos (by omega)
    have hs := (quadraticChar_one_iff_isSquare hkne).mpr (hall k hkpos (by omega))
    simp [χ, MulChar.ringHomComp_apply, hs, MulChar.one_apply (isUnit_iff_ne_zero.mpr hkne)]
  have h1 := bound p 1 X hX
  have h2 := bound p χ X hX
  change ‖S 1 - (if (1 : DirichletCharacter ℂ p) = 1 then (X : ℂ) else 0)‖ ≤ _ at h1
  change ‖S χ - (if χ = 1 then (X : ℂ) else 0)‖ ≤ _ at h2
  simp only [ite_true] at h1
  simp only [hχ, ite_false, sub_zero, heq] at h2
  have h := norm_sub_le_norm_sub_add_norm_sub (X : ℂ) (S 1) 0
  rw [sub_zero, sub_zero, norm_sub_rev (X : ℂ), Complex.norm_natCast] at h
  linarith

private theorem nonsquare_mod {p n : ℕ} (hn : ¬ IsSquare (n : ZMod p)) (x : ℕ) :
    (x ^ 2) % p ≠ n % p := by
  intro he
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he
  push_cast at hc
  exact hn (hc ▸ IsSquare.sq (x : ZMod p))

theorem least_bound {C : ℝ} (hC : 0 < C) (bound : PrefixBound C) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : ℕ, 3 ≤ p → p.Prime →
      ∃ n : ℕ, 1 ≤ n ∧ n < p ∧
        (n : ℝ) ≤ K * (p : ℝ)^(1/(4*Real.sqrt (Real.exp 1)) + ε) ∧
        ∀ x : ℕ, (x ^ 2) % p ≠ n % p := by
  classical
  let d : ℝ := 1/32
  have hd : 0 < d := by norm_num [d]
  have hlogs := (isLittleO_log_rpow_rpow_atTop 2 hd).bound (show 0 < (36*C)⁻¹ by positivity)
  have hgrows := (tendsto_rpow_atTop hd).eventually_ge_atTop 4
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlogs.and hgrows)
  let K := max 3 T
  have hK : 1 ≤ K := (by dsimp [K]; exact le_trans (by norm_num) (le_max_left _ _))
  refine ⟨K, by linarith, ?_⟩
  intro p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hp3 : 3 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  have hB : 2*d ≤ 1/(4*Real.sqrt (Real.exp 1)) + ε := by
    have he := Real.exp_one_lt_three
    have hr := Real.sq_sqrt (Real.exp_pos 1).le
    have hrpos := Real.sqrt_pos.mpr (Real.exp_pos 1)
    have hh : 2*d ≤ 1/(4*Real.sqrt (Real.exp 1)) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp [d]
      nlinarith
    linarith
  have hbig : 1 ≤ (p : ℝ)^(1/(4*Real.sqrt (Real.exp 1)) + ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  by_cases hsmall : (p : ℝ) < K
  · have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    have hv : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
    have hn : ¬IsSquare (a.val : ZMod p) := by rwa [hv]
    have hne : a.val ≠ 0 := by intro h; simp [h] at hn
    refine ⟨a.val, by omega, a.val_lt, ?_, nonsquare_mod hn⟩
    have hval : (a.val : ℝ) ≤ p := by exact_mod_cast a.val_lt.le
    exact (hval.trans hsmall.le).trans (le_mul_of_one_le_right (by linarith) hbig)
  have hTp : T ≤ (p:ℝ) := (le_max_right 3 T).trans (le_of_not_gt hsmall)
  obtain ⟨hlog, hfour⟩ := hT p hTp
  have hpD := Real.rpow_pos_of_pos hpos d
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log p)),
    abs_of_pos hpD] at hlog
  have hscaled : 36*C*(Real.log p)^2 ≤ (p:ℝ)^d := by
    have hstep : (Real.log p)^2 ≤ (p:ℝ)^d / (36*C) := by simpa [div_eq_inv_mul] using hlog
    linarith [(le_div_iff₀ (by positivity : 0 < 36*C)).mp hstep]
  let m := ⌊(p:ℝ)^d⌋₊
  have hm4 : 4 ≤ m := Nat.le_floor (by simpa using hfour)
  have hmlo : (p:ℝ)^d < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hmhi : (m:ℝ) ≤ (p:ℝ)^d := Nat.floor_le hpD.le
  have hmpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsize : ((m^2:ℕ):ℝ) ≤ (p:ℝ)^(2*d) := by
    push_cast
    rw [two_mul, Real.rpow_add hpos, pow_two]
    gcongr
  have hstrict : (p:ℝ)^(2*d) < (p:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < (p:ℝ))
      (show 2*d < 1 by norm_num [d])
  have hmp : m^2 < p := by exact_mod_cast (hsize.trans_lt hstrict)
  have hlarge : 2 ≤ m^2 := by nlinarith
  have hlogle : Real.log (2*(p:ℝ)*(m^2:ℕ)) ≤ 3*Real.log p := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hpos.ne']
    linarith [Real.log_le_log (by norm_num : 0 < (2:ℝ)) (show (2:ℝ) ≤ p by linarith),
      Real.log_le_log (by positivity : 0 < ((m^2:ℕ):ℝ)) (show ((m^2:ℕ):ℝ) ≤ p by exact_mod_cast hmp.le)]
  have hnon : 0 ≤ Real.log (2*(p:ℝ)*(m^2:ℕ)) := Real.log_nonneg (by
    have : (2:ℝ) ≤ (m^2:ℕ) := by exact_mod_cast hlarge
    nlinarith)
  have hsq := pow_le_pow_left₀ hnon hlogle 2
  have hcost : 2 * (C * Real.sqrt ((m^2:ℕ):ℝ) * (Real.log (2*(p:ℝ)*(m^2:ℕ)))^2) < ((m^2:ℕ):ℝ) := by
    have hm : 2*C*(Real.log (2*(p:ℝ)*(m^2:ℕ)))^2 < (m:ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hsq hC.le, (show (4:ℝ) ≤ m by exact_mod_cast hm4)]
    simpa only [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)] using
      (show 2 * (C * (m:ℝ) * (Real.log (2*(p:ℝ)*(m^2:ℕ)))^2) < (m:ℝ)^2 by
        nlinarith [mul_lt_mul_of_pos_right hm hmpos])
  obtain ⟨n, hn, hnm, hns⟩ := exists_short bound hp hlarge hmp hcost
  refine ⟨n, hn, hnm.trans_lt hmp, ?_, nonsquare_mod hns⟩
  exact ((show (n:ℝ) ≤ (m^2:ℕ) by exact_mod_cast hnm).trans hsize).trans
    ((Real.rpow_le_rpow_of_exponent_le (by linarith) hB).trans (le_mul_of_one_le_left (by positivity) hK))

end BurgessNonresidue

theorem Conjectures.Goldbach.Burgess1957LeastQuadraticNonresidue : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C_nr : ℝ, 0 < C_nr ∧
    ∀ p : ℕ, 3 ≤ p → p.Prime →
      ∃ n : ℕ,
        1 ≤ n ∧ n < p ∧
        (n : ℝ) ≤
          C_nr * ((p : ℝ) ^ ((1 : ℝ) / (4 * Real.sqrt (Real.exp 1)) + ε)) ∧
        (∀ x : ℕ, (x ^ 2) % p ≠ n % p)) := by
  obtain ⟨C, hC, hb⟩ := GoldbachGRHCharacter.twistedMangoldtPrefix LFunction_eq_zero_re
  apply BurgessNonresidue.least_bound hC
  intro q _ χ X hX
  have hsum := hb q χ X hX
  by_cases heq : χ = 1 <;> simpa only [heq, ite_true, ite_false] using hsum
