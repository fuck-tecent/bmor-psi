import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.WaringUniformDensities
import Conjectures.Goldbach.HardyLittlewood1922WaringAsymptoticMajorMinor.Residues

open Finset Filter
open AnalyticNumberTheory.AdditiveNumberTheory

namespace WaringBounds

private theorem padFour {q k s : ℕ} [NeZero q] (hk : 0 < k) (hs : 4 ≤ s)
    (a : ZMod q) (h : ∃ x : Fin 4 → ZMod q, ∑ i, x i ^ k = a) :
    0 < waringLocalCount k s a := by
  have he : ∃ x : Fin s → ZMod q, ∑ i, x i ^ k = a := by
    induction s, hs using Nat.le_induction with
    | base => exact h
    | succ s _ ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨Fin.cons 0 x, by simp [Fin.sum_univ_succ, hk.ne', hx]⟩
  obtain ⟨x, hx⟩ := he
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

private theorem transportLocal {q Q k s : ℕ} [NeZero q] [NeZero Q] (h : q = Q)
    (rep : ∀ a : ZMod Q, 0 < waringLocalCount k s a) (a : ZMod q) :
    0 < waringLocalCount k s a := by
  subst Q
  exact rep a

private theorem fourMul {k : ℕ} (hk : 4 ≤ k) : 4*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem lower {k s : ℕ} (hk : 2 ≤ k) (hs : 2 ^ k < s) :
    ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ ‖waringSingularSeries k s n‖ := by
  by_cases hbig : 4 ≤ k
  · obtain ⟨b, hb, h⟩ := exists_pos_le_waringSingularSeries_re_of_four_mul
      (by omega : 0 < k) ((fourMul hbig).trans hs.le)
    exact ⟨b, hb, fun n => (h n).trans (Complex.re_le_norm _)⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ((Nat.zero_le _).trans_lt hs))
  have hlow : k = 2 ∨ k = 3 := by omega
  have hks : 2*k < t+1 := by rcases hlow with rfl | rfl <;> norm_num at hs ⊢ <;> omega
  have ht : 4 ≤ t := by rcases hlow with rfl | rfl <;> norm_num at hs <;> omega
  apply exists_pos_le_norm_waringSingularSeries_of_local (by omega : 0 < k) hks
  intro p
  have : Fact p.val.Prime := ⟨p.prop⟩
  by_cases hd : p.val ∣ k
  · let q := p.val ^ waringHenselLevel p.val k
    have hq : 0 < (q : ℝ) := by exact_mod_cast pow_pos p.prop.pos _
    refine ⟨1 / (q : ℝ)^t, by positivity, fun n => ?_⟩
    apply le_trans _ (Complex.re_le_norm _)
    apply waringLocalFactor_re_ge_of_henselLevel (by omega : 0 < k) hks
    rcases hlow with rfl | rfl
    · have hp : p.val = 2 := (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left p.prop.ne_one
      have he : p.val ^ waringHenselLevel p.val 2 = 8 := by
        rw [hp]
        norm_num [waringHenselLevel, Nat.Prime.factorization_self Nat.prime_two]
      exact transportLocal he (fun a => padFour (by decide : 0 < 2) ht a (WaringResidues.mod8 a)) _
    · have hp : p.val = 3 := (Nat.dvd_prime Nat.prime_three).mp hd |>.resolve_left p.prop.ne_one
      have he : p.val ^ waringHenselLevel p.val 3 = 27 := by
        rw [hp]
        norm_num [waringHenselLevel, Nat.Prime.factorization_self Nat.prime_three]
      exact transportLocal he (fun a => padFour (by decide : 0 < 3) ht a (WaringResidues.mod27 a)) _
  · have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    refine ⟨1 / (p.val : ℝ)^t, one_div_pos.mpr (pow_pos hp t), fun n => ?_⟩
    exact (waringLocalFactor_re_ge_of_coprime (by omega : 0 < k) hks
      (p.prop.coprime_iff_not_dvd.mpr hd) n).trans (Complex.re_le_norm _)

private theorem count_eq (k s n : ℕ) (hk : 0 < k) :
    Nat.card {x : Fin s → ℕ // ∑ i, x i ^ k = n} = waringCount k s n := by
  classical
  have hP := (Nat.lt_succ_self n).trans_le (Nat.le_self_pow hk.ne' (n+1))
  let e : {x : Fin s → ℕ // ∑ i, x i ^ k = n} ≃ ↥(waringTuples k s n n) :=
    Equiv.subtypeEquivRight (fun x => (mem_waringTuples_iff hP x).symm)
  simpa [waringCount] using Nat.card_congr e

theorem twoSided {k s : ℕ} (hk : 2 ≤ k) (hs : 2^k < s) :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n →
      let r : ℝ := (Nat.card {x : Fin s → ℕ // ∑ i, x i ^ k = n} : ℝ)
      c1 * (n : ℝ)^((s : ℝ)/k - 1) ≤ r ∧ r ≤ c2 * (n : ℝ)^((s : ℝ)/k - 1) := by
  have hkr : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsr : 0 < (s : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hs
  have hks : 2*k < s := by
    by_cases h : 4 ≤ k
    · exact lt_of_le_of_lt (by have := fourMul h; omega) hs
    · have : k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl <;> norm_num at hs ⊢ <;> omega
  let c := Real.Gamma (1 / k + 1) ^ s / Real.Gamma ((s : ℝ)/k)
  have hc : 0 < c := div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)
    (Real.Gamma_pos_of_pos (div_pos hsr hkr))
  obtain ⟨b, hb, hlo⟩ := lower hk hs
  obtain ⟨v, hv, hmajor⟩ := waringSeries_majorant (by omega : 1 ≤ k) hks
  let U := ∑' q, v q
  have hupper (n : ℕ) : ‖waringSingularSeries k s n‖ ≤ U := by
    exact (norm_tsum_le_tsum_norm (summable_norm_waringSingularTerm (by omega) hks n)).trans
      ((summable_norm_waringSingularTerm (by omega) hks n).tsum_le_tsum (fun q => hmajor q n) hv)
  have hU : 0 < U := hb.trans_le ((hlo 0).trans (hupper 0))
  have herr := (waringCount_asymptotic hk hs).bound (show 0 < b*c/2 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp herr
  refine ⟨b*c/2, U*c + b*c/2, by positivity, by positivity, max 1 N, le_max_left _ _, ?_⟩
  intro n hn
  dsimp only
  rw [count_eq k s n (by omega)]
  let X := (n : ℝ)^((s : ℝ)/k - 1)
  have hn' : 1 ≤ n := (le_max_left _ _).trans hn
  have hX : 0 < X := Real.rpow_pos_of_pos (by exact_mod_cast hn') _
  let Z := waringSingularSeries k s n * ((c*X : ℝ) : ℂ)
  have hz : ‖Z‖ = ‖waringSingularSeries k s n‖ * (c*X) := by
    simp only [Z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hX]
  have he : ‖(waringCount k s n : ℂ) - Z‖ ≤ b*c/2 * X := by
    have he' := hN n ((le_max_right _ _).trans hn)
    change ‖(waringCount k s n : ℂ) - Z‖ ≤ b*c/2 * ‖(X : ℂ)‖ at he'
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX] using he'
  have h₁ := norm_sub_norm_le Z (waringCount k s n : ℂ)
  have h₂ := norm_sub_norm_le (waringCount k s n : ℂ) Z
  rw [norm_sub_rev] at h₁
  rw [hz, Complex.norm_natCast] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right (hlo n) (mul_pos hc hX).le
  have h₄ := mul_le_mul_of_nonneg_right (hupper n) (mul_pos hc hX).le
  change b*c/2*X ≤ _ ∧ _ ≤ (U*c + b*c/2)*X
  constructor <;> linarith

end WaringBounds
