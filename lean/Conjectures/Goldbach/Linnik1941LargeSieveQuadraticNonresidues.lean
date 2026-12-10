import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.Goldbach.Burgess1957LeastQuadraticNonresidue

namespace Conjectures.Goldbach.Linnik1941LargeSieveQuadraticNonresiduesAux

open Filter Finset
open scoped Topology

theorem small_nonres {C : ℝ} (hC : 0 < C) (bound : BurgessNonresidue.PrefixBound C)
    (d : ℝ) (hd : 0 < d) (hd2 : 2 * d < 1) :
    ∃ T : ℝ, ∀ p : ℕ, 3 ≤ p → p.Prime → T ≤ (p : ℝ) →
      ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ (p : ℝ) ^ (2 * d) ∧ ¬ IsSquare (n : ZMod p) := by
  have hlogs := (isLittleO_log_rpow_rpow_atTop 2 hd).bound (show 0 < (36*C)⁻¹ by positivity)
  have hgrows := (tendsto_rpow_atTop hd).eventually_ge_atTop 4
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlogs.and hgrows)
  refine ⟨T, ?_⟩
  intro p hp hprime hTp
  haveI : Fact p.Prime := ⟨hprime⟩
  have hp3 : 3 ≤ (p : ℝ) := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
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
      hd2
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
  obtain ⟨n, hn, hnm, hns⟩ := BurgessNonresidue.exists_short bound hp hlarge hmp hcost
  exact ⟨n, hn, (show (n:ℝ) ≤ (m^2:ℕ) by exact_mod_cast hnm).trans hsize, hns⟩

theorem main {C : ℝ} (hC : 0 < C) (bound : BurgessNonresidue.PrefixBound C)
    (ε : ℝ) (hε : 0 < ε)
    (inst : DecidablePred (fun p : ℕ => Nat.Prime p ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (p : ℝ) ^ ε → ∃ x : ℕ, (x ^ 2) % p = n % p)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ N : ℕ, 16 ≤ N →
        ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (p : ℝ) ^ ε → ∃ x : ℕ, (x ^ 2) % p = n % p) inst
            (Finset.Icc 3 N)).card : ℝ) ≤ K * Real.log (Real.log (N : ℝ)) := by
  obtain ⟨d, hd, hd2, hdε⟩ : ∃ d : ℝ, 0 < d ∧ 2 * d < 1 ∧ 2 * d ≤ ε := by
    refine ⟨min ε (1 / 2) / 2, by have := lt_min hε (by norm_num : (0 : ℝ) < 1 / 2); linarith,
      ?_, ?_⟩
    · have := min_le_right ε (1 / 2)
      linarith
    · have := min_le_left ε (1 / 2)
      linarith
  obtain ⟨T, hT⟩ := small_nonres hC bound d hd hd2
  have hl16 : 1 < Real.log 16 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
  have hLL : 0 < Real.log (Real.log 16) := Real.log_pos hl16
  refine ⟨((⌈T⌉₊ : ℝ) + 1) / Real.log (Real.log 16), by positivity, ?_⟩
  intro N hN
  have hsub : @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (p : ℝ) ^ ε → ∃ x : ℕ, (x ^ 2) % p = n % p) inst
        (Finset.Icc 3 N) ⊆ Finset.range ⌈T⌉₊ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp3, _⟩, hprime, hall⟩ := hp
    rw [Finset.mem_range, Nat.lt_ceil]
    by_contra hnot
    obtain ⟨n, hn1, hnle, hns⟩ := hT p hp3 hprime (not_lt.mp hnot)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
    obtain ⟨x, hx⟩ := hall n hn1 (hnle.trans (Real.rpow_le_rpow_of_exponent_le hp1 hdε))
    apply hns
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hx
    push_cast at hc
    have hsq : IsSquare ((x : ZMod p) ^ 2) := IsSquare.sq (x : ZMod p)
    rw [hc] at hsq
    exact hsq
  have hcard : ((@Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (p : ℝ) ^ ε → ∃ x : ℕ, (x ^ 2) % p = n % p) inst
        (Finset.Icc 3 N)).card : ℝ) ≤ (⌈T⌉₊ : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmono : Real.log (Real.log 16) ≤ Real.log (Real.log (N : ℝ)) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) hN16)
  have hK0 : 0 ≤ ((⌈T⌉₊ : ℝ) + 1) / Real.log (Real.log 16) := by positivity
  have h1 : ((⌈T⌉₊ : ℝ) + 1) / Real.log (Real.log 16) * Real.log (Real.log 16) =
      (⌈T⌉₊ : ℝ) + 1 := div_mul_cancel₀ _ hLL.ne'
  have h2 := mul_le_mul_of_nonneg_left hmono hK0
  linarith

end Conjectures.Goldbach.Linnik1941LargeSieveQuadraticNonresiduesAux

theorem Conjectures.Goldbach.Linnik1941LargeSieveQuadraticNonresidues : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 16 ≤ N →
      (((Finset.Icc 3 N).filter (fun p : ℕ =>
        Nat.Prime p ∧
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (p : ℝ) ^ ε →
          ∃ x : ℕ, (x ^ 2) % p = n % p)).card : ℝ) ≤
        C * Real.log (Real.log (N : ℝ))) := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := GoldbachGRHCharacter.twistedMangoldtPrefix LFunction_eq_zero_re
  refine Conjectures.Goldbach.Linnik1941LargeSieveQuadraticNonresiduesAux.main hC ?_ ε hε _
  intro q _ χ X hX
  have hsum := hb q χ X hX
  by_cases heq : χ = 1 <;> simpa only [heq, ite_true, ite_false] using hsum
