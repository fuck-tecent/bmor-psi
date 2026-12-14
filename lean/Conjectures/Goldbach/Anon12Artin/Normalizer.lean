import Conjectures.Goldbach.Anon12Artin.Selberg

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset

noncomputable section

def odds (density : ℕ → ℝ) (q : ℕ) := density q / (1-density q)

lemma odds_pos {density : ℕ → ℝ} {q : ℕ} (hq : 0 < density q ∧ density q < 1) :
    0 < odds density q := div_pos hq.1 (sub_pos.mpr hq.2)

def total (density : ℕ → ℝ) (S : Finset ℕ) := ∏ q ∈ S, (1+odds density q)

lemma log_moment {density : ℕ → ℝ} {S : Finset ℕ}
    (hs : ∀ q ∈ S, 0 < density q ∧ density q < 1) :
    (∑ part ∈ S.powerset, (∏ q ∈ part, odds density q) * (∑ q ∈ part, Real.log q)) =
      total density S * ∑ q ∈ S, density q * Real.log q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hi := ih fun q hq => hs q (mem_insert_of_mem hq)
    have hpos := sub_pos.mpr (hs p (mem_insert_self _ _)).2
    have hrec : odds density p = (1+odds density p) * density p := by
      unfold odds
      field_simp
      ring
    have hexpand : (∑ part ∈ S.powerset,
        (∏ q ∈ insert p part, odds density q) * (∑ q ∈ insert p part, Real.log q)) =
        odds density p * (Real.log p * total density S +
          (∑ part ∈ S.powerset, (∏ q ∈ part, odds density q) * (∑ q ∈ part, Real.log q))) := by
      rw [total, prod_one_add, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun part hpart => ?_
      have hnot : p ∉ part := fun h => hp ((mem_powerset.mp hpart) h)
      rw [prod_insert hnot, sum_insert hnot]
      ring
    rw [sum_powerset_insert hp, hexpand, hi, sum_insert hp,
      show total density (insert p S) = (1+odds density p) * total density S from prod_insert hp]
    linear_combination (Real.log p * total density S) * hrec

lemma log_part {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) :
    Real.log ((∏ q ∈ S, q : ℕ) : ℝ) = ∑ q ∈ S, Real.log q := by
  rw [Nat.cast_prod, Real.log_prod (fun q hq => Nat.cast_ne_zero.mpr (hs q hq).ne_zero)]

lemma retained {density : ℕ → ℝ} {S : Finset ℕ} {U : ℕ}
    (hs : ∀ q ∈ S, q.Prime ∧ 0 < density q ∧ density q < 1) :
    (∑ part ∈ S.powerset, if (∏ q ∈ part, q) ≤ U then ∏ q ∈ part, odds density q else 0) ≤
    normalizer U S density := by
  let keep := S.powerset.filter fun part => (∏ q ∈ part, q) ≤ U
  let code := fun part : Finset ℕ => ∏ q ∈ part, q
  have hc {part : Finset ℕ} (h : part ∈ keep) : (code part).primeFactors = part := by
    have hsub := mem_powerset.mp (mem_filter.mp h).1
    exact Nat.primeFactors_prod fun q hq => (hs q (hsub hq)).1
  have hinj : Set.InjOn code keep := by
    intro first hfirst second hsecond heq
    exact (hc hfirst).symm.trans ((congrArg Nat.primeFactors heq).trans (hc hsecond))
  have hprod : (∏ q ∈ S, q) ≠ 0 := (prod_pos fun q hq => (hs q hq).1.pos).ne'
  have hsub : keep.image code ⊆ divisors U S := by
    intro d hd
    obtain ⟨part, hpart, rfl⟩ := mem_image.mp hd
    obtain ⟨hset, hsize⟩ := mem_filter.mp hpart
    exact mem_divisors.mpr ⟨Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset part S _ (mem_powerset.mp hset), hprod⟩, hsize⟩
  rw [← sum_filter]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun d => ∏ q ∈ d.primeFactors,
    odds density q) hsub ?_)
  · rw [sum_image hinj]
    exact le_of_eq (sum_congr rfl fun part hpart => by rw [hc hpart])
  · intro d hd _
    have hfac := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_divisors.mp hd).1) hprod
    rw [Nat.primeFactors_prod (fun q hq => (hs q hq).1)] at hfac
    exact prod_nonneg fun q hq => (odds_pos (hs q (hfac hq)).2).le

lemma normalizer_lower {density : ℕ → ℝ} {S : Finset ℕ} {U : ℕ} (hu : 1 < U)
    (hs : ∀ q ∈ S, q.Prime ∧ 0 < density q ∧ density q < 1)
    (hlog : 2 * (∑ q ∈ S, density q * Real.log q) ≤ Real.log U) :
    Real.exp (∑ q ∈ S, density q) / 2 ≤ normalizer U S density := by
  have hlu := Real.log_pos (show (1 : ℝ) < U by exact_mod_cast hu)
  have htotal : 0 < total density S :=
    prod_pos fun q hq => add_pos zero_lt_one (odds_pos (hs q hq).2)
  have hexp : Real.exp (∑ q ∈ S, density q) ≤ total density S := by
    rw [Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro q hq
    have hp := sub_pos.mpr (hs q hq).2.2
    have he : 1 + odds density q = (1-density q)⁻¹ := by unfold odds; field_simp; ring
    rw [he, ← neg_neg (density q), Real.exp_neg, neg_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) hp).mpr (by linarith [Real.add_one_le_exp (-density q)])
  have hcut : total density S * Real.log U ≤
      normalizer U S density * Real.log U + total density S * ∑ q ∈ S, density q * Real.log q := by
    rw [← log_moment (fun q hq => (hs q hq).2)]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (retained hs) hlu.le) le_rfl)
    rw [total, prod_one_add, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun part hpart => ?_
    have hsub := mem_powerset.mp hpart
    have hweight : 0 ≤ ∏ q ∈ part, odds density q :=
      prod_nonneg fun q hq => (odds_pos (hs q (hsub hq)).2).le
    split
    · exact le_add_of_nonneg_right (mul_nonneg hweight (sum_nonneg fun q hq =>
        Real.log_nonneg (by exact_mod_cast (hs q (hsub hq)).1.one_le)))
    · rename_i hlarge
      rw [zero_mul, zero_add, ← log_part (fun q hq => (hs q (hsub hq)).1)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (Nat.cast_le.mpr (le_of_not_ge hlarge))) hweight
  apply le_of_mul_le_mul_right _ hlu
  linarith only [hcut, mul_le_mul_of_nonneg_right hexp hlu.le,
    mul_le_mul_of_nonneg_left hlog htotal.le]

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
