import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1FundAnalytic

/-!
`Part1ModClean`: Divisor bounds, squareful-part exceptional-set bound, and clean coprime-squarefree
modulus factorization `q = d' * r'` (`Squarefree r'`, `d'.Coprime r'`, `d₀ ≤ d' ≤ d₀ * powPart q`)
for Part 1 (`Maynard 2025 III Cor. 1.4`).
-/

namespace MaynardPascadi.Part1ModClean

open Finset Filter Set Real
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Pointwise and averaged divisor bounds -/

/-- Elementary pointwise divisor bound `τ(n) ≤ C_ε * n ^ ε` for every `ε > 0` and `n ≥ 1`. -/
theorem card_divisors_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set P_cut : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  set M_ε : ℝ := max 1 (2 / (ε * Real.log 2) + 2)
  have hM_ge1 : (1 : ℝ) ≤ M_ε := le_max_left _ _
  have hM_pos : (0 : ℝ) < M_ε := lt_of_lt_of_le zero_lt_one hM_ge1
  refine ⟨M_ε ^ P_cut, pow_pos hM_pos _, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Write `τ(n) = ∏ p ∈ n.primeFactors, (n.factorization p + 1)` and `n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p)`.
  have hτ_eq : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    have h1 : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
      Nat.card_divisors hn0
    exact_mod_cast h1
  have hn_eq : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (ε * (n.factorization p : ℝ))) := by
    have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
      have h2 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
        (Nat.prod_factorization_pow_eq_self hn0).symm
      exact_mod_cast h2
    have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) →
        (∏ x ∈ s, f x) ^ ε = ∏ x ∈ s, (f x) ^ ε := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (hf a (Finset.mem_insert_self a s))
            (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
          ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]
    rw [h1, hprod_rpow _ _ (fun _ _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  -- Bound each prime factor ratio `(e + 1) / p^{ε e}`: `≤ 1` if `p > P_cut`, else `≤ M_ε`.
  have hper_p : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (ε * (n.factorization p : ℝ))) ≤
        if p ≤ P_cut then M_ε else 1 := by
    intro p hp
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    set e := n.factorization p
    have hden_pos : (0 : ℝ) < (p : ℝ) ^ (ε * (e : ℝ)) := by positivity
    rw [div_le_iff₀ hden_pos]
    by_cases hle : p ≤ P_cut
    · rw [if_pos hle]
      have h2pow : (2 : ℝ) ^ (ε * (e : ℝ)) ≤ (p : ℝ) ^ (ε * (e : ℝ)) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hexp : 1 + ε * (e : ℝ) * Real.log 2 ≤ (2 : ℝ) ^ (ε * (e : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [Real.add_one_le_exp (Real.log 2 * (ε * (e : ℝ)))]
      have hM_ge : 2 / (ε * Real.log 2) + 2 ≤ M_ε := le_max_right _ _
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hlin : ((e + 1 : ℕ) : ℝ) ≤ M_ε * (1 + ε * (e : ℝ) * Real.log 2) := by
        push_cast
        have h1 : (e : ℝ) ≤ (2 / (ε * Real.log 2)) * (ε * (e : ℝ) * Real.log 2) := by
          field_simp [hε.ne', hlog2.ne']; linarith
        have h2 : (1 : ℝ) ≤ M_ε * 1 := by linarith only [hM_ge1]
        have h3 : (2 / (ε * Real.log 2)) * (ε * (e : ℝ) * Real.log 2) ≤ M_ε * (ε * (e : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hM_ge]) (by positivity)
        linarith only [h1, h2, h3, (show M_ε * (1 + ε * (e : ℝ) * Real.log 2) =
          M_ε * 1 + M_ε * (ε * (e : ℝ) * Real.log 2) by ring)]
      exact hlin.trans (mul_le_mul_of_nonneg_left (hexp.trans h2pow) hM_pos.le)
    · rw [if_neg hle, one_mul]
      push_neg at hle
      have hp_ge : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hle.le : (P_cut : ℝ) ≤ (p : ℝ))
      have hp_eps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hp_ge hε.le
      have hpow : (2 : ℝ) ^ e ≤ (p : ℝ) ^ (ε * (e : ℝ)) := by
        calc (2 : ℝ) ^ e ≤ ((p : ℝ) ^ ε) ^ e := pow_le_pow_left₀ (by norm_num) hp_eps e
          _ = (p : ℝ) ^ (ε * (e : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      have he_le : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        have hnat : e + 1 ≤ 2 ^ e := by
          induction e with
          | zero => norm_num
          | succ k ih =>
            rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
        exact_mod_cast hnat
      exact he_le.trans hpow
  -- Multiply across `p ∈ n.primeFactors`:
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ ε), hτ_eq, hn_eq, ← Finset.prod_div_distrib]
  have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ), (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) →
      ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
        (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (ε * (n.factorization p : ℝ)))
      ≤ ∏ p ∈ n.primeFactors, (if p ≤ P_cut then M_ε else 1) :=
        hprod_le _ _ _ (fun _ _ => by positivity) hper_p
    _ = ∏ _p ∈ n.primeFactors.filter (· ≤ P_cut), M_ε := by rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = M_ε ^ (n.primeFactors.filter (· ≤ P_cut)).card := by rw [Finset.prod_const]
    _ ≤ M_ε ^ P_cut := by
        refine pow_le_pow_right₀ hM_ge1 ?_
        have hsub : n.primeFactors.filter (· ≤ P_cut) ⊆ Finset.Icc 1 P_cut := fun p hp =>
          Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos,
            (Finset.mem_filter.mp hp).2⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])

/-- Elementary harmonic series bound `∑_{d ∈ Icc 1 Q} 1 / d ≤ log Q + 1` for `Q ≥ 1`. -/
theorem sum_inv_Icc_le_log_add_one {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ))) ≤ Real.log (Q : ℝ) + 1 := by
  induction Q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        rw [Real.log_div hkpos.ne' hk1pos.ne', Real.log_div hk1pos.ne' hkpos.ne'] at *
        have heq : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk1pos.ne']; ring
        linarith only [h1, heq]
      linarith only [hih, hstep]

/-- Average divisor bound `∑_{q ∈ Icc 1 Q} τ(q) ≤ Q * (log Q + 1)` for `Q ≥ 1`. -/
theorem sum_divisors_Icc_le {Q : ℕ} (hQ : 1 ≤ Q) :
    (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ)) ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
  have hswap : (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ)) =
      ∑ d ∈ Finset.Icc 1 Q, (((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card : ℝ) := by
    have h1 : ∀ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) =
        ∑ d ∈ Finset.Icc 1 Q, if d ∣ q then (1 : ℝ) else 0 := fun q hq => by
      have hqpos : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hqle : q ≤ Q := (Finset.mem_Icc.mp hq).2
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdq, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdq hqpos, (Nat.le_of_dvd hqpos hdq).trans hqle⟩, hdq⟩
      · rintro ⟨_, hdq⟩; exact ⟨hdq, by omega⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hswap]
  have hper_d : ∀ d ∈ Finset.Icc 1 Q,
      (((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card : ℝ) ≤ (Q : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hsub : (Finset.Icc 1 Q).filter (fun q => d ∣ q) ⊆ (Finset.Icc 1 (Q / d)).image (fun k => d * k) := by
      intro q hq
      obtain ⟨hqI, hdq⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_image.mpr ⟨q / d, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 hdq) hd1,
        Nat.div_le_div_right (Finset.mem_Icc.mp hqI).2⟩, Nat.mul_div_cancel' hdq⟩
    have hc : ((Finset.Icc 1 Q).filter (fun q => d ∣ q)).card ≤ Q / d :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    exact (by exact_mod_cast hc : _ ≤ ((Q / d : ℕ) : ℝ)).trans (Nat.cast_div_le (m := Q) (n := d) (α := ℝ))
  calc _ ≤ ∑ d ∈ Finset.Icc 1 Q, ((Q : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper_d
    _ = (Q : ℝ) * ∑ d ∈ Finset.Icc 1 Q, (1 / (d : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one hQ) (Nat.cast_nonneg _)

/-! ### 2. Squareful part `powPart q` and clean coprime-squarefree modulus factorization -/

/-- Squareful part of `q`: product of all prime powers `p ^ v_p(q)` with `v_p(q) ≥ 2`. -/
def powPart (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => 2 ≤ q.factorization p), p ^ (q.factorization p)

lemma powPart_pos (q : ℕ) : 1 ≤ powPart q := by
  unfold powPart
  exact Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _

lemma powPart_dvd {q : ℕ} (hq : 1 ≤ q) : powPart q ∣ q := by
  have hq0 : q ≠ 0 := by omega
  have hprod : ∏ p ∈ q.primeFactors, p ^ (q.factorization p) = q :=
    Nat.prod_factorization_pow_eq_self hq0
  conv_rhs => rw [← hprod]
  unfold powPart
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

/-- Every squareful part `powPart q` can be written as `a ^ 2 * b ^ 3` with `1 ≤ a, b`. -/
lemma powPart_eq_sq_mul_cube (q : ℕ) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ powPart q = a ^ 2 * b ^ 3 := by
  set S := q.primeFactors.filter (fun p => 2 ≤ q.factorization p)
  refine ⟨∏ p ∈ S, p ^ ((q.factorization p - 3 * (q.factorization p % 2)) / 2),
          ∏ p ∈ S, p ^ (q.factorization p % 2),
          Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _,
          Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  unfold powPart
  refine Finset.prod_congr rfl fun p hp => ?_
  have he : 2 ≤ q.factorization p := (Finset.mem_filter.mp hp).2
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1; omega

/-- Telescoping bound on multiples of squares `a^2` with `a > L`:
`∑_{a ∈ Icc (L + 1) M} ⌊Q / a^2⌋ ≤ Q / L` for `1 ≤ L`. -/
lemma sum_div_sq_tail_le (Q L M : ℕ) (hL : 1 ≤ L) :
    (∑ a ∈ Finset.Icc (L + 1) M, ((Q / a ^ 2 : ℕ) : ℝ)) ≤ (Q : ℝ) / (L : ℝ) := by
  have hper : ∀ a ∈ Finset.Icc (L + 1) M,
      ((Q / a ^ 2 : ℕ) : ℝ) ≤ (Q : ℝ) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := by
    intro a ha
    have ha2 : 2 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
    have ha1pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
    have hdiff : 1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ) = 1 / (((a - 1 : ℕ) : ℝ) * (a : ℝ)) := by
      have hcast : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast (show a - 1 + 1 = a by omega)
      field_simp [hapos.ne', ha1pos.ne']; linarith only [hcast]
    have hle : 1 / ((a : ℝ) ^ 2) ≤ 1 / (((a - 1 : ℕ) : ℝ) * (a : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : ((a - 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show a - 1 ≤ a by omega)
      nlinarith only [this, hapos]
    calc ((Q / a ^ 2 : ℕ) : ℝ) ≤ (Q : ℝ) / ((a ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (Q : ℝ) * (1 / ((a : ℝ) ^ 2)) := by push_cast; ring
      _ ≤ (Q : ℝ) * (1 / (((a - 1 : ℕ) : ℝ) * (a : ℝ))) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = (Q : ℝ) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := by rw [hdiff]
  calc _ ≤ ∑ a ∈ Finset.Icc (L + 1) M, (Q : ℝ) * (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := Finset.sum_le_sum hper
    _ = (Q : ℝ) * ∑ a ∈ Finset.Icc (L + 1) M, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (Q : ℝ) * (1 / (L : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases hLM : M ≤ L
        · have hemp : Finset.Icc (L + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty]; positivity
        · push_neg at hLM
          -- Telescoping sum `∑_{a = L + 1}^M (1/(a-1) - 1/a) = 1/L - 1/M ≤ 1/L`!
          have htele : ∀ n : ℕ, L ≤ n →
              (∑ a ∈ Finset.Icc (L + 1) n, (1 / ((a - 1 : ℕ) : ℝ) - 1 / (a : ℝ))) = 1 / (L : ℝ) - 1 / (n : ℝ) := by
            intro n hn
            induction n with
            | zero => omega
            | succ k ih =>
              by_cases hk : k < L
              · have heq : k + 1 = L := by omega
                rw [heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
              · have hsplit : Finset.Icc (L + 1) (k + 1) = insert (k + 1) (Finset.Icc (L + 1) k) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]
                ring
          rw [htele M hLM.le]
          have : 0 ≤ 1 / (M : ℝ) := by positivity
          linarith only [this]
    _ = (Q : ℝ) / (L : ℝ) := by ring

/-- Number of `q ∈ Icc 1 Q` with `powPart q > Y` is at most `4 * Q / Y ^ (1/6)` for `Y ≥ 1`. -/
theorem card_powPart_gt_le {Q : ℕ} {Y : ℝ} (hQ : 1 ≤ Q) (hY : 64 ≤ Y) :
    (((Finset.Icc 1 Q).filter (fun q => Y < (powPart q : ℝ))).card : ℝ) ≤
      4 * (Q : ℝ) / Y ^ ((1 : ℝ) / 6) := by
  set L : ℕ := ⌊Y ^ ((1 : ℝ) / 6)⌋₊
  have hY6_ge2 : (2 : ℝ) ≤ Y ^ ((1 : ℝ) / 6) := by
    have h1 : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ = 64 ^ ((1 : ℝ) / 6) := by rw [h1]
      _ ≤ Y ^ ((1 : ℝ) / 6) := Real.rpow_le_rpow (by norm_num) hY (by norm_num)
  have hL2 : 2 ≤ L := Nat.le_floor hY6_ge2
  have hL_ge : Y ^ ((1 : ℝ) / 6) / 2 ≤ (L : ℝ) := by
    linarith only [Nat.lt_floor_add_one (Y ^ ((1 : ℝ) / 6)), hY6_ge2]
  -- Every `q ∈ Icc 1 Q` with `powPart q > Y` has SOME `a ∈ Icc (L + 1) Q` with `a^2 ∣ q`!
  have hsub : (Finset.Icc 1 Q).filter (fun q => Y < (powPart q : ℝ)) ⊆
      (Finset.Icc (L + 1) Q).biUnion (fun a => (Finset.Icc 1 Q).filter (fun q => a ^ 2 ∣ q)) := by
    intro q hq
    obtain ⟨hqI, hYlt⟩ := Finset.mem_filter.mp hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqI).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
    obtain ⟨a, b, ha1, hb1, hab⟩ := powPart_eq_sq_mul_cube q
    have ha2_dvd : a ^ 2 ∣ q := dvd_trans ⟨b ^ 3, hab⟩ (powPart_dvd hq1)
    have hb2_dvd : b ^ 2 ∣ q := dvd_trans ⟨a ^ 2 * b, by rw [hab]; ring⟩ (powPart_dvd hq1)
    have hgt : L < a ∨ L < b := by
      by_contra hboth; push_neg at hboth
      have haR : (a : ℝ) ≤ Y ^ ((1 : ℝ) / 6) := (by exact_mod_cast hboth.1 : (a : ℝ) ≤ (L : ℝ)).trans (Nat.floor_le (by positivity))
      have hbR : (b : ℝ) ≤ Y ^ ((1 : ℝ) / 6) := (by exact_mod_cast hboth.2 : (b : ℝ) ≤ (L : ℝ)).trans (Nat.floor_le (by positivity))
      have hprod : (powPart q : ℝ) ≤ Y ^ ((5 : ℝ) / 6) := by
        rw [hab]; push_cast
        calc (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ (Y ^ ((1 : ℝ) / 6)) ^ 2 * (Y ^ ((1 : ℝ) / 6)) ^ 3 :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) haR 2) (pow_le_pow_left₀ (Nat.cast_nonneg _) hbR 3) (by positivity) (by positivity)
          _ = Y ^ ((5 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
                ← Real.rpow_add (by linarith)]; congr 1; push_cast; norm_num
      have h56 : Y ^ ((5 : ℝ) / 6) ≤ Y :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one Y)
      linarith only [hYlt, hprod, h56]
    rcases hgt with haL | hbL
    · refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_filter.mpr ⟨hqI, ha2_dvd⟩⟩
      exact (Nat.le_self_pow (by norm_num) a).trans ((Nat.le_of_dvd hq1 ha2_dvd).trans hqQ)
    · refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_filter.mpr ⟨hqI, hb2_dvd⟩⟩
      exact (Nat.le_self_pow (by norm_num) b).trans ((Nat.le_of_dvd hq1 hb2_dvd).trans hqQ)
  have hcard_a : ∀ a ∈ Finset.Icc (L + 1) Q,
      ((Finset.Icc 1 Q).filter (fun q => a ^ 2 ∣ q)).card ≤ Q / a ^ 2 := fun a ha => by
    have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
    have ha_pos : 1 ≤ a ^ 2 := by nlinarith
    have hsub_a : (Finset.Icc 1 Q).filter (fun q => a ^ 2 ∣ q) ⊆ (Finset.Icc 1 (Q / a ^ 2)).image (fun k => a ^ 2 * k) := by
      intro q hq
      obtain ⟨hqI, hdvd⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_image.mpr ⟨q / a ^ 2, Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 hdvd) ha_pos,
          Nat.div_le_div_right (Finset.mem_Icc.mp hqI).2⟩, Nat.mul_div_cancel' hdvd⟩
    exact (Finset.card_le_card hsub_a).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
  have hc_nat : ((Finset.Icc 1 Q).filter (fun q => Y < (powPart q : ℝ))).card ≤
      ∑ a ∈ Finset.Icc (L + 1) Q, Q / a ^ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard_a))
  calc (((Finset.Icc 1 Q).filter (fun q => Y < (powPart q : ℝ))).card : ℝ)
      ≤ ∑ a ∈ Finset.Icc (L + 1) Q, ((Q / a ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc_nat
    _ ≤ (Q : ℝ) / (L : ℝ) := sum_div_sq_tail_le Q L Q (by omega)
    _ ≤ (Q : ℝ) / (Y ^ ((1 : ℝ) / 6) / 2) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hL_ge
    _ = 2 * (Q : ℝ) / Y ^ ((1 : ℝ) / 6) := by ring
    _ ≤ 4 * (Q : ℝ) / Y ^ ((1 : ℝ) / 6) := by
        have : 0 ≤ (Q : ℝ) / Y ^ ((1 : ℝ) / 6) := by positivity
        linarith only [this, (show 2 * (Q : ℝ) / Y ^ ((1 : ℝ) / 6) = 2 * ((Q : ℝ) / Y ^ ((1 : ℝ) / 6)) by ring),
          (show 4 * (Q : ℝ) / Y ^ ((1 : ℝ) / 6) = 4 * ((Q : ℝ) / Y ^ ((1 : ℝ) / 6)) by ring)]

/-- Given `q ≥ 1` and a divisor `d₀ ∣ q`, absorb all prime powers dividing `d₀` AND all squareful
prime powers (`v_p(q) ≥ 2`) into `cleanD q d₀`, leaving a coprime squarefree cofactor `cleanR q d₀`. -/
def cleanD (q d₀ : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => p ∣ d₀ ∨ 2 ≤ q.factorization p), p ^ (q.factorization p)

def cleanR (q d₀ : ℕ) : ℕ := q / cleanD q d₀

/-- Exact structural properties of `q = cleanD q d₀ * cleanR q d₀`:
coprime, `Squarefree (cleanR q d₀)`, `d₀ ∣ cleanD q d₀`, `cleanD q d₀ ∣ d₀ * powPart q`,
and divisor-count monotonicity! -/
theorem cleanD_cleanR_props {q d₀ : ℕ} (hq : 1 ≤ q) (hd₀ : d₀ ∣ q) :
    let d' := cleanD q d₀
    let r' := cleanR q d₀
    1 ≤ d' ∧ 1 ≤ r' ∧ d' * r' = q ∧ d'.Coprime r' ∧ Squarefree r' ∧
    d₀ ∣ d' ∧ d' ∣ d₀ * powPart q ∧
    d'.divisors.card ≤ q.divisors.card ∧ r'.divisors.card ≤ q.divisors.card := by
  dsimp only
  have hq0 : q ≠ 0 := by omega
  have hd0_pos : 1 ≤ d₀ := Nat.pos_of_dvd_of_pos hd₀ hq
  have hd0_ne0 : d₀ ≠ 0 := by omega
  set S_D := q.primeFactors.filter (fun p => p ∣ d₀ ∨ 2 ≤ q.factorization p)
  set S_R := q.primeFactors.filter (fun p => ¬ (p ∣ d₀ ∨ 2 ≤ q.factorization p))
  have hd'_pos : 1 ≤ cleanD q d₀ :=
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _
  have hq_prod : ∏ p ∈ q.primeFactors, p ^ (q.factorization p) = q :=
    Nat.prod_factorization_pow_eq_self hq0
  have hsplit_q : cleanD q d₀ * (∏ p ∈ S_R, p ^ (q.factorization p)) = q := by
    unfold cleanD
    rw [Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ d₀ ∨ 2 ≤ q.factorization p)]
    exact hq_prod
  have hr'_eq : cleanR q d₀ = ∏ p ∈ S_R, p ^ (q.factorization p) := by
    have hdiv : q / cleanD q d₀ = (cleanD q d₀ * ∏ p ∈ S_R, p ^ (q.factorization p)) / cleanD q d₀ :=
      congrArg (· / cleanD q d₀) hsplit_q.symm
    rw [cleanR, hdiv, Nat.mul_div_cancel_left _ hd'_pos]
  have hmul : cleanD q d₀ * cleanR q d₀ = q := by rw [hr'_eq]; exact hsplit_q
  have hr'_pos : 1 ≤ cleanR q d₀ := by
    rw [hr'_eq]
    exact Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _
  have hcop : (cleanD q d₀).Coprime (cleanR q d₀) := by
    rw [hr'_eq]; unfold cleanD
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun r hr => ?_
    have hp_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hr_pr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).1).1
    have hne : p ≠ r := fun heq => by
      subst heq; exact (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hp).2
    exact ((Nat.coprime_primes hp_pr hr_pr).mpr hne).pow _ _
  have hsqf : Squarefree (cleanR q d₀) := by
    rw [hr'_eq]
    have hprod1 : ∏ p ∈ S_R, p ^ (q.factorization p) = ∏ p ∈ S_R, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_not := (Finset.mem_filter.mp hp).2
      have hpos : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp_mem).1 hq0 (Nat.mem_primeFactors.mp hp_mem).2.1
      have heq1 : q.factorization p = 1 := by omega
      rw [heq1, pow_one]
    rw [hprod1]
    -- Product of distinct primes is squarefree!
    have hsub_pr : ∀ p ∈ S_R, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    have hsqf_prod : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_pr := hT a (Finset.mem_insert_self a s)
        have hs_sqf := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop_as : a.Coprime (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_pr (hT p (Finset.mem_insert_of_mem hp))).mpr (fun heq => ha (heq ▸ hp))
        exact (Nat.squarefree_mul hcop_as).mpr ⟨ha_pr.squarefree, hs_sqf⟩
    exact hsqf_prod S_R hsub_pr
  have hd0_dvd_d' : d₀ ∣ cleanD q d₀ := by
    have hd0_prod : ∏ p ∈ d₀.primeFactors, p ^ (d₀.factorization p) = d₀ :=
      Nat.prod_factorization_pow_eq_self hd0_ne0
    conv_lhs => rw [← hd0_prod]
    unfold cleanD
    have hsub : d₀.primeFactors ⊆ S_D := fun p hp => by
      obtain ⟨hpr, hpd0, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpd0.trans hd₀, hq0⟩, Or.inl hpd0⟩
    refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hd0_ne0 hq0).mpr hd₀ p)
  have hd'_dvd_mul : cleanD q d₀ ∣ d₀ * powPart q := by
    -- Split `S_D` into `v_p(q) ≥ 2` (product = `powPart q`) and `v_p(q) = 1 ∧ p ∣ d₀` (product divides `d₀`)!
    unfold cleanD
    rw [← Finset.prod_filter_mul_prod_filter_not S_D (fun p => 2 ≤ q.factorization p)]
    have hpart1 : (∏ p ∈ S_D.filter (fun p => 2 ≤ q.factorization p), p ^ (q.factorization p)) = powPart q := by
      unfold powPart; congr 1; ext p; simp only [Finset.mem_filter, S_D]; tauto
    have hpart2 : (∏ p ∈ S_D.filter (fun p => ¬ 2 ≤ q.factorization p), p ^ (q.factorization p)) ∣ d₀ := by
      set S1 := S_D.filter (fun p => ¬ 2 ≤ q.factorization p)
      have h1 : ∏ p ∈ S1, p ^ (q.factorization p) = ∏ p ∈ S1, p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hnot2 := (Finset.mem_filter.mp hp).2
        have hpos : 1 ≤ q.factorization p := Nat.Prime.factorization_pos_of_dvd
          (Nat.mem_primeFactors.mp hmem).1 hq0 (Nat.mem_primeFactors.mp hmem).2.1
        have heq1 : q.factorization p = 1 := by omega
        rw [heq1, pow_one]
      rw [h1]
      have hsub1 : S1 ⊆ d₀.primeFactors := fun p hp => by
        obtain ⟨hSD, hnot2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqp, hor⟩ := Finset.mem_filter.mp hSD
        have hpd0 : p ∣ d₀ := hor.resolve_right hnot2
        exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hqp).1, hpd0, hd0_ne0⟩
      have hd0_prod : ∏ p ∈ d₀.primeFactors, p ^ (d₀.factorization p) = d₀ :=
        Nat.prod_factorization_pow_eq_self hd0_ne0
      conv_rhs => rw [← hd0_prod]
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub1)
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hpos : 1 ≤ d₀.factorization p := Nat.Prime.factorization_pos_of_dvd
        (Nat.mem_primeFactors.mp (hsub1 hp)).1 hd0_ne0 (Nat.mem_primeFactors.mp (hsub1 hp)).2.1
      simpa using Nat.pow_dvd_pow p hpos
    rw [hpart1, mul_comm]; exact Nat.mul_dvd_mul_right hpart2 (powPart q)
  have hdiv_d' : (cleanD q d₀).divisors.card ≤ q.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hq0 ⟨cleanR q d₀, hmul.symm⟩)
  have hdiv_r' : (cleanR q d₀).divisors.card ≤ q.divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd hq0 ⟨cleanD q d₀, by rw [mul_comm]; exact hmul.symm⟩)
  exact ⟨hd'_pos, hr'_pos, hmul, hcop, hsqf, hd0_dvd_d', hd'_dvd_mul, hdiv_d', hdiv_r'⟩

/-- Exceptional-set cardinality bound for bad moduli `B_bad`:
`powPart q > (log x)^{6 A + 24}` or `τ(q) > (log x)^{A + 4}` has size `≤ (1 / 4) * Q / (log x)^A`. -/
theorem card_bad_moduli_le (A : ℝ) (hA : 0 < A) :
    ∃ x₀ : ℝ, 10000 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ x →
      let B_bad := (Finset.Icc 1 Q).filter (fun q =>
        (Real.log x) ^ (6 * A + 24) < (powPart q : ℝ) ∨
        (Real.log x) ^ (A + 4) < (q.divisors.card : ℝ))
      (B_bad.card : ℝ) ≤ (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by
  refine ⟨Real.exp 100, by
    have he : (2.71 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h10 : (10000 : ℝ) ≤ Real.exp 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (10000 : ℝ) ≤ (2.71 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
    exact h10.trans (Real.exp_le_exp.mpr (by norm_num)), ?_⟩
  intro x hx Q hQ hQx
  dsimp only
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : (100 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx
  have hlog_pos : (0 : ℝ) < Real.log x := by linarith
  set B1 := (Finset.Icc 1 Q).filter (fun q => (Real.log x) ^ (6 * A + 24) < (powPart q : ℝ))
  set B2 := (Finset.Icc 1 Q).filter (fun q => (Real.log x) ^ (A + 4) < (q.divisors.card : ℝ))
  have hsub : (Finset.Icc 1 Q).filter (fun q =>
      (Real.log x) ^ (6 * A + 24) < (powPart q : ℝ) ∨ (Real.log x) ^ (A + 4) < (q.divisors.card : ℝ)) ⊆ B1 ∪ B2 := by
    intro q hq
    obtain ⟨hqI, hor⟩ := Finset.mem_filter.mp hq
    rcases hor with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqI, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqI, h2⟩)
  have hB1 : (B1.card : ℝ) ≤ (1 / 8 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by
    have hY64 : (64 : ℝ) ≤ (Real.log x) ^ (6 * A + 24) := by
      calc (64 : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ (Real.log x) ^ (6 * A + 24) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h1 := card_powPart_gt_le hQ hY64
    have hpow : ((Real.log x) ^ (6 * A + 24)) ^ ((1 : ℝ) / 6) = (Real.log x) ^ (A + 4) := by
      rw [← Real.rpow_mul hlog_pos.le]; congr 1; ring
    rw [hpow] at h1
    refine h1.trans ?_
    have hsplit : (Real.log x) ^ (A + 4) = (Real.log x) ^ A * (Real.log x) ^ (4 : ℝ) := Real.rpow_add hlog_pos A 4
    have h4 : (32 : ℝ) ≤ (Real.log x) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have : (100 : ℝ) ^ 4 ≤ (Real.log x) ^ 4 := pow_le_pow_left₀ (by norm_num) hlogx 4
      linarith only [this]
    rw [hsplit, div_mul_eq_div_div, div_le_iff₀ (by positivity)]
    have hQnn : 0 ≤ (Q : ℝ) / (Real.log x) ^ A := by positivity
    have h2 : 4 * ((Q : ℝ) / (Real.log x) ^ A) ≤ (1 / 8 : ℝ) * ((Q : ℝ) / (Real.log x) ^ A) * (Real.log x) ^ (4 : ℝ) := by
      nlinarith only [h4, hQnn]
    linarith only [h2, (show 4 * (Q : ℝ) / (Real.log x) ^ A = 4 * ((Q : ℝ) / (Real.log x) ^ A) by ring),
      (show (1 / 8 : ℝ) * (Q : ℝ) / (Real.log x) ^ A * (Real.log x) ^ (4 : ℝ) =
        (1 / 8 : ℝ) * ((Q : ℝ) / (Real.log x) ^ A) * (Real.log x) ^ (4 : ℝ) by ring)]
  have hB2 : (B2.card : ℝ) ≤ (1 / 8 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by
    have hmarkov : (B2.card : ℝ) * (Real.log x) ^ (A + 4) ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
      calc (B2.card : ℝ) * (Real.log x) ^ (A + 4)
          = ∑ _q ∈ B2, (Real.log x) ^ (A + 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ B2, (q.divisors.card : ℝ) := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        _ ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := sum_divisors_Icc_le hQ
    have hlogQ : Real.log (Q : ℝ) + 1 ≤ 2 * Real.log x := by
      have h1 : Real.log (Q : ℝ) ≤ Real.log x := Real.log_le_log (Nat.cast_pos.mpr hQ) hQx
      linarith only [h1, hlogx]
    have h2 : (B2.card : ℝ) ≤ 2 * (Q : ℝ) * Real.log x / (Real.log x) ^ (A + 4) := by
      rw [le_div_iff₀ (by positivity)]
      exact (hmarkov.trans (mul_le_mul_of_nonneg_left hlogQ (Nat.cast_nonneg Q))).trans_eq (by ring)
    refine h2.trans ?_
    have hsplit : (Real.log x) ^ (A + 4) = (Real.log x) ^ A * (Real.log x) ^ (4 : ℝ) := Real.rpow_add hlog_pos A 4
    have h3 : (16 : ℝ) * Real.log x ≤ (Real.log x) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : (10000 : ℝ) ≤ (Real.log x) ^ 2 := by nlinarith only [hlogx]
      have hcub : (16 : ℝ) ≤ (Real.log x) ^ 3 := by nlinarith only [hsq, hlogx]
      nlinarith only [hcub, hlog_pos]
    rw [hsplit, div_mul_eq_div_div, div_le_iff₀ (by positivity)]
    have hQnn : 0 ≤ (Q : ℝ) / (Real.log x) ^ A := by positivity
    have h4 : 2 * (Q : ℝ) * Real.log x / (Real.log x) ^ A = ((Q : ℝ) / (Real.log x) ^ A) * (2 * Real.log x) := by ring
    have h5 : (1 / 8 : ℝ) * (Q : ℝ) / (Real.log x) ^ A * (Real.log x) ^ (4 : ℝ) =
        ((Q : ℝ) / (Real.log x) ^ A) * ((1 / 8 : ℝ) * (Real.log x) ^ (4 : ℝ)) := by ring
    rw [h4, h5]; exact mul_le_mul_of_nonneg_left (by linarith only [h3]) hQnn
  have hc : (((Finset.Icc 1 Q).filter (fun q =>
      (Real.log x) ^ (6 * A + 24) < (powPart q : ℝ) ∨ (Real.log x) ^ (A + 4) < (q.divisors.card : ℝ))).card : ℝ) ≤
      (B1.card : ℝ) + (B2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le B1 B2)
  have hsum : (1 / 8 : ℝ) * (Q : ℝ) / (Real.log x) ^ A + (1 / 8 : ℝ) * (Q : ℝ) / (Real.log x) ^ A =
      (1 / 4 : ℝ) * (Q : ℝ) / (Real.log x) ^ A := by ring
  linarith only [hc, hB1, hB2, hsum]

end
end MaynardPascadi.Part1ModClean
