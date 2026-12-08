import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical

namespace KcOMS

noncomputable section

lemma card_primeFactors_le_cardFactors (d : ℕ) :
    d.primeFactors.card ≤ ArithmeticFunction.cardFactors d := by
  rw [ArithmeticFunction.cardFactors_apply]
  exact List.toFinset_card_le _

lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_nonneg (s₁ := t a) (s₂ := s'.biUnion t) (f := f) (fun x _ => hf x)
    linarith

/-! ### Part 1: Mertens' second theorem via RhSchoenfeldPsi + MertensAbelBridge -/

lemma riemannZeta_ne_zero_of_half_lt_re :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hs1 hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have hlt : s.re < 1 := lt_of_not_ge h1
    have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
      rw [DirichletCharacter.LFunction_modOne_eq]; exact hz
    have hhalf := LFunction_eq_zero_re 1 (1 : DirichletCharacter ℂ 1) s (by linarith) hlt hL
    linarith

lemma log_le_twenty_rpow (t : ℝ) (ht : 0 < t) :
    Real.log t ≤ t ^ (1 / 20 : ℝ) * 20 := by
  have h := Real.log_le_rpow_div ht.le (by norm_num : (0 : ℝ) < 1 / 20)
  have hinv : ((1 / 20 : ℝ))⁻¹ = 20 := by field_simp
  rw [div_eq_mul_inv, hinv] at h
  exact h

lemma theta_err_le (t : ℝ) (ht : 100 ≤ t) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ 92 * t ^ (3 / 5 : ℝ) := by
  have hx2 : (2 : ℝ) ≤ t := by linarith
  have ht73 : (73.2 : ℝ) ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlg : 0 ≤ Real.log t := Real.log_nonneg ht1
  have h3 := Conjectures.Goldbach.ExplicitPsiSubTheta t hx2
  dsimp only at h3
  obtain ⟨hps, hth⟩ := h3
  have hsch := Conjectures.Goldbach.RhSchoenfeldPsi riemannZeta_ne_zero_of_half_lt_re t ht73
  have htri : |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t +
        Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
    have t1 := abs_sub_le (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) t
    rw [abs_sub_comm (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ))
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n),
      abs_of_nonneg hps] at t1
    linarith
  have hlog_le : Real.log t ≤ 20 * t ^ (1 / 20 : ℝ) := by linarith [log_le_twenty_rpow t ht0]
  have hlog2_le : (Real.log t) ^ 2 ≤ 400 * t ^ (1 / 10 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlg hlog_le 2
    have h2 : (20 * t ^ (1 / 20 : ℝ)) ^ 2 = 400 * t ^ (1 / 10 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ (1 / 20 : ℝ)) 2, ← Real.rpow_mul ht0.le]
      norm_num
    linarith
  have hsqrt : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have hterm1 : Real.log 4 * Real.sqrt t ≤ 2 * t ^ (3 / 5 : ℝ) := by
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hp : t ^ (1 / 2 : ℝ) ≤ t ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    rw [hsqrt]
    exact mul_le_mul hlog4 hp (Real.rpow_nonneg ht0.le _) (by norm_num)
  have hterm2 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 40 * t ^ (3 / 5 : ℝ) := by
    have h1 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 2 * t ^ (1 / 3 : ℝ) * (20 * t ^ (1 / 20 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 : 2 * t ^ (1 / 3 : ℝ) * (20 * t ^ (1 / 20 : ℝ)) = 40 * t ^ (1 / 3 + 1 / 20 : ℝ) := by
      rw [Real.rpow_add ht0]; ring
    have h3 : t ^ (1 / 3 + 1 / 20 : ℝ) ≤ t ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 40 by norm_num)]
  have hterm3 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ 50 * t ^ (3 / 5 : ℝ) := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h8pi : (8 : ℝ) ≤ 8 * Real.pi := by linarith
    have hnum : Real.sqrt t * (Real.log t) ^ 2 ≤ 400 * t ^ (3 / 5 : ℝ) := by
      rw [hsqrt]
      calc
        t ^ (1 / 2 : ℝ) * (Real.log t) ^ 2
          ≤ t ^ (1 / 2 : ℝ) * (400 * t ^ (1 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog2_le (Real.rpow_nonneg ht0.le _)
        _ = 400 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 10 : ℝ)) := by ring
        _ = 400 * t ^ (3 / 5 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
    rw [div_le_iff₀ (by positivity : 0 < 8 * Real.pi)]
    have h400 : 400 * t ^ (3 / 5 : ℝ) ≤ 50 * t ^ (3 / 5 : ℝ) * (8 * Real.pi) := by
      have hnn : 0 ≤ 50 * t ^ (3 / 5 : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left h8pi hnn
      linarith
    linarith
  linarith

lemma mertens_interval {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 650 := by
  have ha2 : (2 : ℝ) ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hloga : (1 : ℝ) ≤ Real.log a := by
    have : Real.exp 1 ≤ a := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  have hlogb : (1 : ℝ) ≤ Real.log b := hloga.trans (Real.log_le_log ha0 hab)
  let E : ℝ → ℝ := fun t => 92 * t ^ (3 / 5 : ℝ)
  have hE : ContinuousOn E (Set.Icc a b) :=
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 5)).const_mul 92).continuousOn.mono
      (Set.subset_univ _)
  have hbr := Conjectures.Goldbach.MertensAbelBridge a b E ha2 hab hE
    (fun t ht => theta_err_le t (ha.trans ht.1))
  have hend : ∀ t : ℝ, 100 ≤ t → E t / (t * Real.log t) ≤ 92 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have hlogt : 1 ≤ Real.log t := by
      have : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have hpow : t ^ (3 / 5 : ℝ) ≤ t := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (3 / 5 : ℝ) ≤ 1)
    rw [div_le_iff₀ (mul_pos ht0 (by linarith))]
    dsimp [E]
    have : t ≤ t * Real.log t := le_mul_of_one_le_right ht0.le hlogt
    nlinarith
  have hpt : ∀ t ∈ Set.Icc a b,
      E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ 184 * t ^ (-(7 / 5 : ℝ)) := by
    intro t ht
    have ht100 : 100 ≤ t := ha.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlogt : 1 ≤ Real.log t := hloga.trans (Real.log_le_log ha0 ht.1)
    have hsq : Real.log t + 1 ≤ 2 * (Real.log t) ^ 2 := by nlinarith
    have hrp : t ^ (-(7 / 5 : ℝ)) * t ^ 2 = t ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
    rw [div_le_iff₀ (by positivity : 0 < t ^ 2 * (Real.log t) ^ 2)]
    dsimp [E]
    calc
      92 * t ^ (3 / 5 : ℝ) * (Real.log t + 1)
        ≤ 92 * t ^ (3 / 5 : ℝ) * (2 * (Real.log t) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 184 * (t ^ (-(7 / 5 : ℝ)) * t ^ 2) * (Real.log t) ^ 2 := by rw [hrp]; ring
      _ = 184 * t ^ (-(7 / 5 : ℝ)) * (t ^ 2 * (Real.log t) ^ 2) := by ring
  have hint_le : ∫ t in a..b, E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) ≤ 460 := by
    have hcont1 : ContinuousOn (fun t : ℝ => E t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) (Set.Icc a b) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (by linarith [hloga.trans (Real.log_le_log ha0 ht.1)] : 0 < Real.log t).ne'
      have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hlogt)
      exact ((hE t ht).mul ((Real.continuousAt_log ht0).continuousWithinAt.add continuousWithinAt_const)).div
        ((continuousAt_id.pow 2).continuousWithinAt.mul ((Real.continuousAt_log ht0).pow 2).continuousWithinAt) hden
    have hcont2 : ContinuousOn (fun t : ℝ => 184 * t ^ (-(7 / 5 : ℝ))) (Set.Icc a b) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0))).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hab
      (hcont1.intervalIntegrable_of_Icc (μ := volume) hab) (hcont2.intervalIntegrable_of_Icc (μ := volume) hab) hpt
    have hprim : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => -460 * u ^ (-(2 / 5 : ℝ))) (184 * t ^ (-(7 / 5 : ℝ))) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hd := (Real.hasDerivAt_rpow_const (p := -(2 / 5 : ℝ)) (x := t) (Or.inl ht0)).const_mul (-460 : ℝ)
      convert hd using 1
      norm_num; ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont2.intervalIntegrable_of_Icc (μ := volume) hab)
    rw [heval] at hmono
    have ha_le1 : a ^ (-(2 / 5 : ℝ)) ≤ 1 := by
      simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ a) (by norm_num : (-(2 / 5 : ℝ)) ≤ 0)
    have hb_nn : 0 ≤ b ^ (-(2 / 5 : ℝ)) := Real.rpow_nonneg hb0.le _
    linarith
  have he1 := hend b (ha.trans hab)
  have he2 := hend a ha
  linarith

lemma mertens_prefix {y : ℝ} (hy : 100 ≤ y) :
    |(∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| ≤ 800 := by
  have hint := mertens_interval (a := 100) (b := y) le_rfl hy
  have h100_fl : ⌊(100 : ℝ)⌋₊ = 100 := by norm_num
  have hsplit : Finset.Icc 1 ⌊y⌋₊ = Finset.Icc 1 100 ∪ Finset.Ioc 100 ⌊y⌋₊ := by
    have h100le : 100 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; exact hy)
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 100) (Finset.Ioc 100 ⌊y⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.filter_union,
    Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [h100_fl] at hint
  have hsmall_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsmall_le : ∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 100 := by
    calc
      ∑ p ∈ (Finset.Icc 1 100).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 1 100).filter Nat.Prime, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
          exact div_le_one_of_le₀ hp1 (by positivity)
      _ = (((Finset.Icc 1 100).filter Nat.Prime).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((Finset.Icc 1 100).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = 100 := by rw [Nat.card_Icc]; norm_num
  have hll100_nn : 0 ≤ Real.log (Real.log 100) := by
    have : Real.exp 1 ≤ (100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h1 : 1 ≤ Real.log 100 := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    exact Real.log_nonneg h1
  have hll100_le : Real.log (Real.log 100) ≤ 10 := by
    have h1 : Real.log 100 ≤ 100 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
    have h2 : Real.log 100 ≤ Real.exp 10 := by
      have : (1 : ℝ) + 10 + 10 ^ 2 / 2 ≤ Real.exp 10 := by
        have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3; norm_num at h3
        linarith
      have h4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4; norm_num at h4
      linarith
    have hpos : 0 < Real.log 100 := Real.log_pos (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log hpos h2
  rw [abs_le] at hint ⊢
  constructor <;> linarith

lemma sum_inv_sq_primes_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
  by_cases hne : S.Nonempty
  · let M := S.sup id
    have hsub : S ⊆ Finset.Icc 2 M := by
      intro p hp
      exact Finset.mem_Icc.mpr ⟨(hS p hp).two_le, Finset.le_sup (f := id) hp⟩
    have htele : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hU : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
        rw [hU, Finset.sum_insert hnot]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have heq : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1) ^ 2 =
              1 / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) := by field_simp; ring
          have hnn : 0 ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1) ^ 2) := by positivity
          linarith
        linarith
    have hM1 : 1 ≤ M := by
      obtain ⟨p, hp⟩ := hne
      exact le_trans (hS p hp).one_le (Finset.le_sup (f := id) hp)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hsub (fun _ _ _ => by positivity)
    have h2 := htele M hM1
    have hMnn : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma sum_inv_primeFactors_le (b : ℕ) (hb0 : 0 < b) {x : ℝ} (hx : Real.exp 100 ≤ x) (hbx : (b : ℝ) ≤ x) :
    ∑ p ∈ b.primeFactors, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (Real.log x)) + 805 := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx
  have hL100 : 100 ≤ Real.log x := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 100) hx
  have hLpos : 0 < Real.log x := by linarith
  have h2L100 : 100 ≤ 2 * Real.log x := by linarith
  let S1 := b.primeFactors.filter (fun p => p ≤ ⌊2 * Real.log x⌋₊)
  let S2 := b.primeFactors.filter (fun p => ¬ p ≤ ⌊2 * Real.log x⌋₊)
  rw [← Finset.sum_filter_add_sum_filter_not b.primeFactors (fun p => p ≤ ⌊2 * Real.log x⌋₊)]
  have h1 : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (2 * Real.log x)) + 800 := by
    have hsub : S1 ⊆ (Finset.Icc 1 ⌊2 * Real.log x⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpf, hle⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩
    have hm := (abs_le.mp (mertens_prefix h2L100)).2
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub (fun _ _ _ => by positivity)
    linarith
  have hll2 : Real.log (Real.log (2 * Real.log x)) ≤ Real.log (Real.log (Real.log x)) + 1 := by
    have h1' : Real.log (2 * Real.log x) = Real.log 2 + Real.log (Real.log x) :=
      Real.log_mul (by norm_num) hLpos.ne'
    have hL2_ge : (1 : ℝ) ≤ Real.log (Real.log x) := by
      have : Real.exp 1 ≤ Real.log x := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hle : Real.log (2 * Real.log x) ≤ Real.exp 1 * Real.log (Real.log x) := by
      have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [h1']; nlinarith
    have hpos : 0 < Real.log (2 * Real.log x) := by rw [h1']; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hres := Real.log_le_log hpos hle
    rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp] at hres
    linarith
  have hcard_pf : (b.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
    have h2pow : 2 ^ b.primeFactors.card ≤ b := by
      have h1' : 2 ^ b.primeFactors.card = ∏ _p ∈ b.primeFactors, 2 := by rw [Finset.prod_const]
      have h2' : ∏ _p ∈ b.primeFactors, 2 ≤ ∏ p ∈ b.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      have h3' : ∏ p ∈ b.primeFactors, p ≤ b := Nat.le_of_dvd hb0 (Nat.prod_primeFactors_dvd b)
      omega
    have h2R : (2 : ℝ) ^ b.primeFactors.card ≤ x := le_trans (by exact_mod_cast h2pow) hbx
    have hlog := Real.log_le_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have h2 : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ 1 := by
    calc
      ∑ p ∈ S2, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S2, (1 / (2 * Real.log x)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : ¬ p ≤ ⌊2 * Real.log x⌋₊ := (Finset.mem_filter.mp hp).2
          have hpge : 2 * Real.log x ≤ (p : ℝ) := by
            have := Nat.lt_floor_add_one (2 * Real.log x)
            have : ⌊2 * Real.log x⌋₊ + 1 ≤ p := by omega
            have hR : ((⌊2 * Real.log x⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast this
            push_cast at hR; linarith
          exact one_div_le_one_div_of_le (by positivity) hpge
      _ = (S2.card : ℝ) / (2 * Real.log x) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (b.primeFactors.card : ℝ) / (2 * Real.log x) := by
          gcongr; exact Finset.filter_subset _ _
      _ ≤ (2 * Real.log x) / (2 * Real.log x) := div_le_div_of_nonneg_right hcard_pf (by positivity)
      _ = 1 := div_self (by positivity)
  linarith

/-! ### Part 2: Elementary symmetric sums & divisor-sum combinatorics -/

def elemSym (m : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ A ∈ S.powersetCard m, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)

lemma elemSym_nonneg (m : ℕ) (S : Finset ℕ) : 0 ≤ elemSym m S :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity

lemma elemSym_zero (S : Finset ℕ) : elemSym 0 S = 1 := by
  unfold elemSym; simp

lemma elemSym_one (S : Finset ℕ) : elemSym 1 S = ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  unfold elemSym
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

lemma elemSym_mono {m : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) : elemSym m S ≤ elemSym m T :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hST)
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)

lemma elemSym_succ_identity (m : ℕ) (S : Finset ℕ) :
    ((m + 1 : ℕ) : ℝ) * elemSym (m + 1) S =
      ∑ p ∈ S, ((1 : ℝ) / (p : ℝ)) * elemSym m (S.erase p) := by
  unfold elemSym
  have h1 : ∀ A ∈ S.powersetCard (m + 1),
      ((m + 1 : ℕ) : ℝ) * (∏ q ∈ A, (1 : ℝ) / (q : ℝ)) =
        ∑ p ∈ A, ((1 : ℝ) / (p : ℝ)) * (∏ q ∈ A.erase p, (1 : ℝ) / (q : ℝ)) := by
    intro A hA
    have hcard : A.card = m + 1 := (Finset.mem_powersetCard.mp hA).2
    calc
      ((m + 1 : ℕ) : ℝ) * (∏ q ∈ A, (1 : ℝ) / (q : ℝ))
        = ∑ _p ∈ A, ∏ q ∈ A, (1 : ℝ) / (q : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ∑ p ∈ A, ((1 : ℝ) / (p : ℝ)) * (∏ q ∈ A.erase p, (1 : ℝ) / (q : ℝ)) :=
          Finset.sum_congr rfl fun p hp => (Finset.mul_prod_erase A (fun q => (1 : ℝ) / (q : ℝ)) hp).symm
  rw [Finset.mul_sum, Finset.sum_congr rfl h1]
  have h2 : ∑ A ∈ S.powersetCard (m + 1), ∑ p ∈ A, ((1 : ℝ) / (p : ℝ)) * (∏ q ∈ A.erase p, (1 : ℝ) / (q : ℝ)) =
      ∑ A ∈ S.powersetCard (m + 1), ∑ p ∈ S,
        if p ∈ A then ((1 : ℝ) / (p : ℝ)) * (∏ q ∈ A.erase p, (1 : ℝ) / (q : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter]; exact ⟨fun hp => ⟨hAS hp, hp⟩, fun ⟨_, hp⟩ => hp⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun A _ => A.erase p) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨hAp, hpA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAS, hcard⟩ := Finset.mem_powersetCard.mp hAp
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hAS, ?_⟩
    rw [Finset.card_erase_of_mem hpA, hcard]; omega
  · intro A1 hA1 A2 hA2 heq
    have hp1 : p ∈ A1 := (Finset.mem_filter.mp hA1).2
    have hp2 : p ∈ A2 := (Finset.mem_filter.mp hA2).2
    rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]
  · intro B hB
    obtain ⟨hBS, hcard⟩ := Finset.mem_powersetCard.mp hB
    have hpB : p ∉ B := fun h => (Finset.mem_erase.mp (hBS h)).1 rfl
    refine ⟨insert p B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self p B⟩,
      Finset.erase_insert hpB⟩
    · exact Finset.insert_subset hp (hBS.trans (Finset.erase_subset p S))
    · rw [Finset.card_insert_of_notMem hpB, hcard]
  · intro _ _; rfl

lemma elemSym_erase_eq (m : ℕ) (S : Finset ℕ) (p : ℕ) (hp : p ∈ S) :
    elemSym (m + 1) S = elemSym (m + 1) (S.erase p) + ((1 : ℝ) / (p : ℝ)) * elemSym m (S.erase p) := by
  unfold elemSym
  rw [← Finset.sum_filter_add_sum_filter_not (S.powersetCard (m + 1)) (fun A => p ∉ A)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hAS, hc⟩, hpA⟩
      exact ⟨fun q hq => Finset.mem_erase.mpr ⟨fun h => hpA (h ▸ hq), hAS hq⟩, hc⟩
    · rintro ⟨hAe, hc⟩
      exact ⟨⟨hAe.trans (Finset.erase_subset p S), hc⟩, fun h => (Finset.mem_erase.mp (hAe h)).1 rfl⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun A _ => A.erase p) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAp, hnot⟩ := Finset.mem_filter.mp hA
      have hpA : p ∈ A := by tauto
      obtain ⟨hAS, hc⟩ := Finset.mem_powersetCard.mp hAp
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase p hAS, by rw [Finset.card_erase_of_mem hpA, hc]; omega⟩
    · intro A1 hA1 A2 hA2 heq
      have hp1 : p ∈ A1 := by have := (Finset.mem_filter.mp hA1).2; tauto
      have hp2 : p ∈ A2 := by have := (Finset.mem_filter.mp hA2).2; tauto
      rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, heq]
    · intro B hB
      obtain ⟨hBS, hc⟩ := Finset.mem_powersetCard.mp hB
      have hpB : p ∉ B := fun h => (Finset.mem_erase.mp (hBS h)).1 rfl
      refine ⟨insert p B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨
        Finset.insert_subset hp (hBS.trans (Finset.erase_subset p S)),
        by rw [Finset.card_insert_of_notMem hpB, hc]⟩, by simp⟩, Finset.erase_insert hpB⟩
    · intro A hA
      have hpA : p ∈ A := by have := (Finset.mem_filter.mp hA).2; tauto
      exact (Finset.mul_prod_erase A (fun q => (1 : ℝ) / (q : ℝ)) hpA).symm

lemma elemSym_le_pow (m : ℕ) (S : Finset ℕ) :
    elemSym m S ≤ (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ) := by
  induction m with
  | zero => simp [elemSym_zero]
  | succ m ih =>
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep := elemSym_succ_identity m S
    have hle : ∑ p ∈ S, ((1 : ℝ) / (p : ℝ)) * elemSym m (S.erase p) ≤
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) * elemSym m S := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (elemSym_mono (Finset.erase_subset p S)) (by positivity)
    have h1 : ((m + 1 : ℕ) : ℝ) * elemSym (m + 1) S ≤
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) * ((∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ)) := by
      rw [hstep]
      exact hle.trans (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (m.factorial : ℝ))
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    have hrw : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) * ((∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ)) * (m.factorial : ℝ) =
        (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ (m + 1) := by
      rw [pow_succ']; field_simp [hfac]
    linarith [show elemSym (m + 1) S * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * elemSym (m + 1) S * (m.factorial : ℝ) by ring]

lemma pow_sub_elemSym_le (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ m / (m.factorial : ℝ) - elemSym m S ≤
      if m ≤ 1 then 0 else 2 * (m : ℝ) * (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) ^ (m - 2) := by
  let A := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hsq2 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := sum_inv_sq_primes_le S hS
  induction m with
  | zero => simp [elemSym_zero]
  | succ m ih =>
    cases m with
    | zero => simp [elemSym_one]
    | succ k =>
      simp only [show ¬ (k + 2 ≤ 1) by omega, ite_false]
      have hid := elemSym_succ_identity (k + 1) S
      have hge : ((k + 2 : ℕ) : ℝ) * elemSym (k + 2) S ≥
          A * elemSym (k + 1) S - 2 * elemSym k S := by
        rw [hid]
        have hpt : ∀ p ∈ S, ((1 : ℝ) / (p : ℝ)) * elemSym (k + 1) (S.erase p) ≥
            ((1 : ℝ) / (p : ℝ)) * elemSym (k + 1) S - ((1 : ℝ) / (p : ℝ) ^ 2) * elemSym k S := by
          intro p hp
          have heq := elemSym_erase_eq k S p hp
          have hmono := elemSym_mono (m := k) (Finset.erase_subset p S)
          have h1 : elemSym (k + 1) (S.erase p) ≥ elemSym (k + 1) S - ((1 : ℝ) / (p : ℝ)) * elemSym k S := by
            have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
            linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
          linarith [show (1 : ℝ) / (p : ℝ) * (elemSym (k + 1) S - 1 / (p : ℝ) * elemSym k S) =
            1 / (p : ℝ) * elemSym (k + 1) S - 1 / (p : ℝ) ^ 2 * elemSym k S by ring]
        have hsum := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
        have h2 := mul_le_mul_of_nonneg_right hsq2 (elemSym_nonneg k S)
        linarith
      have hek : elemSym k S ≤ A ^ k :=
        (elemSym_le_pow k S).trans (div_le_self (pow_nonneg hA0 k) (by exact_mod_cast Nat.factorial_pos k))
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hfac_rw : A ^ (k + 2) / ((k + 2).factorial : ℝ) =
          (A * (A ^ (k + 1) / ((k + 1).factorial : ℝ))) / ((k + 2 : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
        have h1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hk2_pos.ne', h1]
      have hdiv : A ^ (k + 2) / ((k + 2).factorial : ℝ) - elemSym (k + 2) S ≤
          (A * (A ^ (k + 1) / ((k + 1).factorial : ℝ) - elemSym (k + 1) S) + 2 * elemSym k S) /
            ((k + 2 : ℕ) : ℝ) := by
        rw [hfac_rw, le_div_iff₀ hk2_pos]
        have h1 : A * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) / ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) =
            A * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) := div_mul_cancel₀ _ hk2_pos.ne'
        have hmul_eq : (A * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) / ((k + 2 : ℕ) : ℝ) - elemSym (k + 2) S) *
            ((k + 2 : ℕ) : ℝ) =
            A * (A ^ (k + 1) / ((k + 1).factorial : ℝ)) - ((k + 2 : ℕ) : ℝ) * elemSym (k + 2) S := by
          rw [sub_mul, h1]; ring
        linarith
      refine hdiv.trans ?_
      rw [div_le_iff₀ hk2_pos]
      cases k with
      | zero =>
        simp only [Nat.zero_add, le_refl, ite_true, Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat, Nat.factorial_one, Nat.cast_one, div_one, pow_one, elemSym_zero] at ih ⊢
        have h1 : A * (A - elemSym 1 S) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA0 (by simpa [A] using ih)
        push_cast; linarith
      | succ j =>
        simp only [show ¬ (j + 2 ≤ 1) by omega, ite_false] at ih
        have hsub : j + 2 - 2 = j := by omega
        have hsub2 : j + 1 + 2 - 2 = j + 1 := by omega
        rw [hsub] at ih
        rw [hsub2]
        have h1 : A * (A ^ (j + 2) / ((j + 2).factorial : ℝ) - elemSym (j + 2) S) ≤
            A * (2 * ((j + 2 : ℕ) : ℝ) * A ^ j) := mul_le_mul_of_nonneg_left ih hA0
        have h2 : A * (2 * ((j + 2 : ℕ) : ℝ) * A ^ j) = 2 * ((j + 2 : ℕ) : ℝ) * A ^ (j + 1) := by
          rw [pow_succ']; ring
        have h3 : 2 * elemSym (j + 1) S ≤ 2 * A ^ (j + 1) := by linarith
        have h4 : 2 * ((j + 2 : ℕ) : ℝ) + 2 ≤ 2 * ((j + 3 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hApow : 0 ≤ A ^ (j + 1) := pow_nonneg hA0 _
        nlinarith

lemma elemSym_union_split {S1 S2 : Finset ℕ} (hdisj : Disjoint S1 S2) (m i : ℕ) (hi : i ≤ m) :
    ∑ A ∈ ((S1 ∪ S2).powersetCard m).filter (fun A => (A.filter (fun p => p ∈ S1)).card = i),
      ∏ p ∈ A, (1 : ℝ) / (p : ℝ) = elemSym i S1 * elemSym (m - i) S2 := by
  unfold elemSym
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    obtain ⟨hAS1, hcA⟩ := Finset.mem_powersetCard.mp hA
    obtain ⟨hBS2, hcB⟩ := Finset.mem_powersetCard.mp hB
    have hAB : Disjoint A B := hdisj.mono hAS1 hBS2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset_union hAS1 hBS2, ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hAB, hcA, hcB]; omega
    · have hfilt : (A ∪ B).filter (fun x => x ∈ S1) = A := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hx1⟩
          · exact hxA
          · exact False.elim (Finset.disjoint_left.mp hdisj hx1 (hBS2 hxB))
        · intro hxA; exact ⟨Or.inl hxA, hAS1 hxA⟩
      rw [hfilt, hcA]
  · rintro ⟨A1, B1⟩ hp1 ⟨A2, B2⟩ hp2 heq
    obtain ⟨hA1, hB1⟩ := Finset.mem_product.mp hp1
    obtain ⟨hA2, hB2⟩ := Finset.mem_product.mp hp2
    have hA1S := (Finset.mem_powersetCard.mp hA1).1
    have hB1S := (Finset.mem_powersetCard.mp hB1).1
    have hA2S := (Finset.mem_powersetCard.mp hA2).1
    have hB2S := (Finset.mem_powersetCard.mp hB2).1
    have h1 : A1 = A2 := by
      ext x; constructor <;> intro hx
      · have hmem : x ∈ A2 ∪ B2 := heq ▸ Finset.mem_union_left B1 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hA1S hx) (hB2S h))
      · have hmem : x ∈ A1 ∪ B1 := heq.symm ▸ Finset.mem_union_left B2 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hA2S hx) (hB1S h))
    have h2 : B1 = B2 := by
      ext x; constructor <;> intro hx
      · have hmem : x ∈ A2 ∪ B2 := heq ▸ Finset.mem_union_right A1 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hA2S h) (hB1S hx))
        · exact h
      · have hmem : x ∈ A1 ∪ B1 := heq.symm ▸ Finset.mem_union_right A2 hx
        rcases Finset.mem_union.mp hmem with h | h
        · exact False.elim (Finset.disjoint_left.mp hdisj (hA1S h) (hB2S hx))
        · exact h
    exact Prod.ext h1 h2
  · intro C hC
    obtain ⟨hCp, hc1⟩ := Finset.mem_filter.mp hC
    obtain ⟨hCS, hcC⟩ := Finset.mem_powersetCard.mp hCp
    let A := C.filter (fun x => x ∈ S1)
    let B := C.filter (fun x => x ∉ S1)
    have hAB_u : A ∪ B = C := Finset.filter_union_filter_not_eq (fun x => x ∈ S1) C
    have hAB_d : Disjoint A B := Finset.disjoint_filter_filter_not C C (fun x => x ∈ S1)
    have hcB : B.card = m - i := by
      have := Finset.card_union_of_disjoint hAB_d
      rw [hAB_u, hcC, hc1] at this; omega
    have hBS2 : B ⊆ S2 := by
      intro x hx
      obtain ⟨hxC, hx1⟩ := Finset.mem_filter.mp hx
      rcases Finset.mem_union.mp (hCS hxC) with h | h
      · exact False.elim (hx1 h)
      · exact h
    refine ⟨(A, B), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_filter.mp hx).2, hc1⟩,
      Finset.mem_powersetCard.mpr ⟨hBS2, hcB⟩⟩, hAB_u⟩
  · rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hAB : Disjoint A B := hdisj.mono (Finset.mem_powersetCard.mp hA).1 (Finset.mem_powersetCard.mp hB).1
    exact (Finset.prod_union hAB).symm

/-! ### Part 3: General cardFactors upper bounds (non-squarefree, rho-1, large factor, close pair) -/

lemma sum_cardFactors_le (m N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ∑ d ∈ (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
        ∀ p ∈ d.primeFactors, p ∈ P), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ m := by
  induction m with
  | zero =>
    have hsub : (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = 0 ∧
        ∀ p ∈ d.primeFactors, p ∈ P) ⊆ {0, 1} := by
      intro d hd
      have hcf := (Finset.mem_filter.mp hd).2.1
      by_cases h0 : d = 0
      · simp [h0]
      · by_cases h1 : d = 1
        · simp [h1]
        · exfalso
          have hp := Nat.minFac_prime h1
          have hdvd := Nat.minFac_dvd d
          have hpos : 0 < ArithmeticFunction.cardFactors d := by
            rw [ArithmeticFunction.cardFactors_apply]
            exact List.length_pos_of_mem (Nat.mem_primeFactorsList h0 |>.mpr ⟨hp, hdvd⟩)
          omega
    calc
      ∑ d ∈ (Finset.range (N + 1)).filter _, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ 0 := by simp
  | succ m ih =>
    let S := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m + 1 ∧
        ∀ p ∈ d.primeFactors, p ∈ P)
    let Sm := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
        ∀ p ∈ d.primeFactors, p ∈ P)
    have hcov : S ⊆ P.biUnion (fun p => Sm.image (fun d' => p * d')) := by
      intro d hd
      obtain ⟨hdR, hcf, hpf⟩ := Finset.mem_filter.mp hd
      have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf
      have hd1 : d ≠ 1 := fun h => by subst h; simp at hcf
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpdvd : p ∣ d := Nat.minFac_dvd d
      have hpP : p ∈ P := hpf p (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hd0⟩)
      let d' := d / p
      have hmul : p * d' = d := Nat.mul_div_cancel' hpdvd
      have hd'0 : d' ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
      have hd'R : d' ∈ Finset.range (N + 1) := by
        rw [Finset.mem_range] at hdR ⊢
        exact lt_of_le_of_lt (Nat.div_le_self d p) hdR
      have hcf' : ArithmeticFunction.cardFactors d' = m := by
        have h := ArithmeticFunction.cardFactors_mul hp.ne_zero hd'0
        rw [hmul, ArithmeticFunction.cardFactors_apply_prime hp] at h
        omega
      have hpf' : ∀ q ∈ d'.primeFactors, q ∈ P := by
        intro q hq
        obtain ⟨hqpr, hqd', _⟩ := Nat.mem_primeFactors.mp hq
        exact hpf q (Nat.mem_primeFactors.mpr ⟨hqpr, hqd'.trans (Nat.div_dvd_of_dvd hpdvd), hd0⟩)
      exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_image.mpr ⟨d', Finset.mem_filter.mpr ⟨hd'R, hcf', hpf'⟩, hmul⟩⟩
    calc
      ∑ d ∈ S, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ P.biUnion (fun p => Sm.image (fun d' => p * d')), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ P, ∑ d ∈ Sm.image (fun d' => p * d'), (1 : ℝ) / (d : ℝ) :=
          sum_biUnion_le_nonneg (fun _ => by positivity)
      _ = ∑ p ∈ P, ∑ d' ∈ Sm, ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (d' : ℝ)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (hP p hp).pos h)]
          refine Finset.sum_congr rfl fun d' _ => by rw [Nat.cast_mul]; ring
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m + 1) := (pow_succ' _ m).symm

lemma sum_cardFactors_with_factor_le (m N : ℕ) (P Q : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hQP : Q ⊆ P) (hm : 1 ≤ m) :
    ∑ d ∈ (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
        (∀ p ∈ d.primeFactors, p ∈ P) ∧ (∃ p ∈ Q, p ∣ d)), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 1) := by
  let S := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
      (∀ p ∈ d.primeFactors, p ∈ P) ∧ (∃ p ∈ Q, p ∣ d))
  let Sm := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m - 1 ∧
      ∀ p ∈ d.primeFactors, p ∈ P)
  have hcov : S ⊆ Q.biUnion (fun p => Sm.image (fun d' => p * d')) := by
    intro d hd
    obtain ⟨hdR, hcf, hpf, p, hpQ, hpdvd⟩ := Finset.mem_filter.mp hd
    have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
    have hp : Nat.Prime p := hP p (hQP hpQ)
    let d' := d / p
    have hmul : p * d' = d := Nat.mul_div_cancel' hpdvd
    have hd'0 : d' ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
    have hd'R : d' ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range] at hdR ⊢; exact lt_of_le_of_lt (Nat.div_le_self d p) hdR
    have hcf' : ArithmeticFunction.cardFactors d' = m - 1 := by
      have h := ArithmeticFunction.cardFactors_mul hp.ne_zero hd'0
      rw [hmul, ArithmeticFunction.cardFactors_apply_prime hp] at h; omega
    have hpf' : ∀ q ∈ d'.primeFactors, q ∈ P := by
      intro q hq
      obtain ⟨hqpr, hqd', _⟩ := Nat.mem_primeFactors.mp hq
      exact hpf q (Nat.mem_primeFactors.mpr ⟨hqpr, hqd'.trans (Nat.div_dvd_of_dvd hpdvd), hd0⟩)
    exact Finset.mem_biUnion.mpr ⟨p, hpQ, Finset.mem_image.mpr ⟨d', Finset.mem_filter.mpr ⟨hd'R, hcf', hpf'⟩, hmul⟩⟩
  calc
    ∑ d ∈ S, (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ Q.biUnion (fun p => Sm.image (fun d' => p * d')), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Q, ∑ d ∈ Sm.image (fun d' => p * d'), (1 : ℝ) / (d : ℝ) :=
        sum_biUnion_le_nonneg (fun _ => by positivity)
    _ = (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) * (∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ)) := by
        have h1 : ∀ p ∈ Q, ∑ d ∈ Sm.image (fun d' => p * d'), (1 : ℝ) / (d : ℝ) =
            ((1 : ℝ) / (p : ℝ)) * ∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ) := by
          intro p hp
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (hP p (hQP hp)).pos h),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun d' _ => by rw [Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    _ ≤ (∑ p ∈ Q, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (sum_cardFactors_le (m - 1) N P hP) (Finset.sum_nonneg fun _ _ => by positivity)

lemma sum_cardFactors_nonsqfree_le (m N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hm : 2 ≤ m) :
    ∑ d ∈ (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
        (∀ p ∈ d.primeFactors, p ∈ P) ∧ ¬ Squarefree d), (1 : ℝ) / (d : ℝ) ≤
      2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 2) := by
  let S := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
      (∀ p ∈ d.primeFactors, p ∈ P) ∧ ¬ Squarefree d)
  let Sm := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m - 2 ∧
      ∀ p ∈ d.primeFactors, p ∈ P)
  have hcov : S ⊆ P.biUnion (fun p => Sm.image (fun d' => p * p * d')) := by
    intro d hd
    obtain ⟨hdR, hcf, hpf, hnsq⟩ := Finset.mem_filter.mp hd
    have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p, hp, hpp⟩ := hnsq
    have hpP : p ∈ P := hpf p (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p p).trans hpp, hd0⟩)
    let d' := d / (p * p)
    have hmul : p * p * d' = d := Nat.mul_div_cancel' hpp
    have hd'0 : d' ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
    have hd'R : d' ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range] at hdR ⊢; exact lt_of_le_of_lt (Nat.div_le_self d (p * p)) hdR
    have hcf' : ArithmeticFunction.cardFactors d' = m - 2 := by
      have h1 := ArithmeticFunction.cardFactors_mul (mul_ne_zero hp.ne_zero hp.ne_zero) hd'0
      have h2 := ArithmeticFunction.cardFactors_mul hp.ne_zero hp.ne_zero
      rw [hmul, h2, ArithmeticFunction.cardFactors_apply_prime hp] at h1; omega
    have hpf' : ∀ q ∈ d'.primeFactors, q ∈ P := by
      intro q hq
      obtain ⟨hqpr, hqd', _⟩ := Nat.mem_primeFactors.mp hq
      exact hpf q (Nat.mem_primeFactors.mpr ⟨hqpr, hqd'.trans (Nat.div_dvd_of_dvd hpp), hd0⟩)
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_image.mpr ⟨d', Finset.mem_filter.mpr ⟨hd'R, hcf', hpf'⟩, hmul⟩⟩
  calc
    ∑ d ∈ S, (1 : ℝ) / (d : ℝ)
      ≤ ∑ d ∈ P.biUnion (fun p => Sm.image (fun d' => p * p * d')), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ P, ∑ d ∈ Sm.image (fun d' => p * p * d'), (1 : ℝ) / (d : ℝ) :=
        sum_biUnion_le_nonneg (fun _ => by positivity)
    _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) * (∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ)) := by
        have h1 : ∀ p ∈ P, ∑ d ∈ Sm.image (fun d' => p * p * d'), (1 : ℝ) / (d : ℝ) =
            ((1 : ℝ) / (p : ℝ) ^ 2) * ∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ) := by
          intro p hp
          have hpp_pos : 0 < p * p := mul_pos (hP p hp).pos (hP p hp).pos
          rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpp_pos h), Finset.mul_sum]
          refine Finset.sum_congr rfl fun d' _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    _ ≤ 2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 2) :=
        mul_le_mul (sum_inv_sq_primes_le P hP) (sum_cardFactors_le (m - 2) N P hP)
          (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

def rhoFn (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

lemma rhoFn_ge_one (d : ℕ) : 1 ≤ rhoFn d := by
  unfold rhoFn
  have h1 : (1 : ℝ) = ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
  rw [h1]
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [one_le_div (by linarith)]
  linarith

lemma rhoFn_le_two_pow (d : ℕ) : rhoFn d ≤ (2 : ℝ) ^ d.primeFactors.card := by
  unfold rhoFn
  calc
    ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
      ≤ ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
          exact div_nonneg (by linarith) (by linarith)
        · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
          rw [div_le_iff₀ (by linarith)]; linarith
    _ = (2 : ℝ) ^ (d.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
    _ ≤ (2 : ℝ) ^ d.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)

lemma rhoFn_sub_one_le (d : ℕ) :
    rhoFn d - 1 ≤ (2 : ℝ) ^ d.primeFactors.card * ∑ p ∈ d.primeFactors, (3 : ℝ) / (p : ℝ) := by
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, 2 < p) →
      (∏ p ∈ s, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1 ≤ (2 : ℝ) ^ s.card * ∑ p ∈ s, (3 : ℝ) / (p : ℝ) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _; simp
    · intro a s' ha ih hs
      have ha3 : 3 ≤ a := hs a (Finset.mem_insert_self a s')
      have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
      have ih' := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      have ha_ge : 1 ≤ ((a : ℝ) - 1) / ((a : ℝ) - 2) := by rw [one_le_div (by linarith)]; linarith
      have ha_le : ((a : ℝ) - 1) / ((a : ℝ) - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have ha_sub : ((a : ℝ) - 1) / ((a : ℝ) - 2) - 1 ≤ 3 / (a : ℝ) := by
        have heq : ((a : ℝ) - 1) / ((a : ℝ) - 2) - 1 = 1 / ((a : ℝ) - 2) := by field_simp [show (a : ℝ) - 2 ≠ 0 by linarith]; ring
        rw [heq, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have hP_ge : 1 ≤ ∏ p ∈ s', ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        have h1 : (1 : ℝ) = ∏ _p ∈ s', (1 : ℝ) := by simp
        rw [h1]
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p (Finset.mem_insert_of_mem hp))
        rw [one_le_div (by linarith)]; linarith
      have hP_le : ∏ p ∈ s', ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ s'.card := by
        calc
          ∏ p ∈ s', ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ ∏ _p ∈ s', (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
            · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p (Finset.mem_insert_of_mem hp))
              exact div_nonneg (by linarith) (by linarith)
            · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p (Finset.mem_insert_of_mem hp))
              rw [div_le_iff₀ (by linarith)]; linarith
          _ = (2 : ℝ) ^ s'.card := by rw [Finset.prod_const]
      have hid : (((a : ℝ) - 1) / ((a : ℝ) - 2)) * (∏ p ∈ s', ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1 =
          (((a : ℝ) - 1) / ((a : ℝ) - 2)) * ((∏ p ∈ s', ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) +
            ((((a : ℝ) - 1) / ((a : ℝ) - 2)) - 1) := by ring
      rw [hid, pow_succ']
      have h1 : (((a : ℝ) - 1) / ((a : ℝ) - 2)) * ((∏ p ∈ s', ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1) ≤
          2 * ((2 : ℝ) ^ s'.card * ∑ p ∈ s', (3 : ℝ) / (p : ℝ)) :=
        mul_le_mul ha_le ih' (by linarith) (by norm_num)
      have h2 : (((a : ℝ) - 1) / ((a : ℝ) - 2) - 1) ≤ (2 * (2 : ℝ) ^ s'.card) * (3 / (a : ℝ)) := by
        have h2pow : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ s'.card := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ s'.card := one_le_pow₀ (by norm_num)
          linarith
        exact ha_sub.trans (le_mul_of_one_le_left (by positivity) h2pow)
      linarith
  have h1 := hprod (d.primeFactors.filter (fun p => 2 < p)) (fun p hp => (Finset.mem_filter.mp hp).2)
  have h2 : (2 : ℝ) ^ (d.primeFactors.filter (fun p => 2 < p)).card ≤ (2 : ℝ) ^ d.primeFactors.card :=
    pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
  have h3 : ∑ p ∈ d.primeFactors.filter (fun p => 2 < p), (3 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ d.primeFactors, (3 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  exact h1.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))

lemma sum_rho_sub_one_le (m N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hm : 1 ≤ m) :
    ∑ d ∈ (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
        ∀ p ∈ d.primeFactors, p ∈ P), (rhoFn d - 1) / (d : ℝ) ≤
      6 * (2 : ℝ) ^ m * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 1) := by
  let S := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m ∧
      ∀ p ∈ d.primeFactors, p ∈ P)
  let Sm := (Finset.range (N + 1)).filter (fun d => ArithmeticFunction.cardFactors d = m - 1 ∧
      ∀ p ∈ d.primeFactors, p ∈ P)
  have hpt : ∀ d ∈ S, (rhoFn d - 1) / (d : ℝ) ≤
      3 * (2 : ℝ) ^ m * ∑ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * (d : ℝ)) := by
    intro d hd
    have hcf := (Finset.mem_filter.mp hd).2.1
    have hcard : d.primeFactors.card ≤ m := by
      rw [← hcf]; exact card_primeFactors_le_cardFactors d
    have h2 : (2 : ℝ) ^ d.primeFactors.card ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hcard
    have h1 := (rhoFn_sub_one_le d).trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun _ _ => by positivity))
    have hdiv := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d)
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hswap : ∑ d ∈ S, ∑ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * (d : ℝ)) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) * ∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ) := by
    have hrew : ∑ d ∈ S, ∑ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * (d : ℝ)) =
        ∑ d ∈ S, ∑ p ∈ P, if p ∣ d then (1 : ℝ) / ((p : ℝ) * (d : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hcf := (Finset.mem_filter.mp hd).2.1
      have hpf := (Finset.mem_filter.mp hd).2.2
      have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨fun ⟨hp, hpd, _⟩ => ⟨hpf p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩), hpd⟩,
        fun ⟨hpP, hpd⟩ => ⟨hP p hpP, hpd, hd0⟩⟩
    rw [hrew, Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hinj : Set.InjOn (fun d => d / p) ((S.filter (fun d => p ∣ d)) : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hd1)).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_coe.mp hd2)).2
      dsimp only at heq; rw [← h1, ← h2, heq]
    have hsub : (S.filter (fun d => p ∣ d)).image (fun d => d / p) ⊆ Sm := by
      intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
      obtain ⟨hdS, hpdvd⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdR, hcf, hpf⟩ := Finset.mem_filter.mp hdS
      have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
      have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpdvd
      have hd'0 : d / p ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self d p) (Finset.mem_range.mp hdR)), ?_, ?_⟩
      · have h := ArithmeticFunction.cardFactors_mul (hP p hp).ne_zero hd'0
        rw [hmul, ArithmeticFunction.cardFactors_apply_prime (hP p hp)] at h; omega
      · intro q hq
        obtain ⟨hqpr, hqd', _⟩ := Nat.mem_primeFactors.mp hq
        exact hpf q (Nat.mem_primeFactors.mpr ⟨hqpr, hqd'.trans (Nat.div_dvd_of_dvd hpdvd), hd0⟩)
    calc
      ∑ d ∈ S.filter (fun d => p ∣ d), (1 : ℝ) / ((p : ℝ) * (d : ℝ))
        = ∑ d ∈ S.filter (fun d => p ∣ d), ((1 : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / ((d / p : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hmul : ((p : ℝ) * ((d / p : ℕ) : ℝ)) = (d : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
          rw [← hmul]; ring
      _ = ∑ d' ∈ (S.filter (fun d => p ∣ d)).image (fun d => d / p), ((1 : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (d' : ℝ)) :=
          (Finset.sum_image (f := fun d' : ℕ => ((1 : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (d' : ℝ))) hinj).symm
      _ ≤ ∑ d' ∈ Sm, ((1 : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (d' : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  calc
    ∑ d ∈ S, (rhoFn d - 1) / (d : ℝ)
      ≤ ∑ d ∈ S, (3 * (2 : ℝ) ^ m * ∑ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * (d : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = 3 * (2 : ℝ) ^ m * ∑ d ∈ S, ∑ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * (d : ℝ)) :=
        (Finset.mul_sum ..).symm
    _ ≤ 3 * (2 : ℝ) ^ m * ((∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) * ∑ d' ∈ Sm, (1 : ℝ) / (d' : ℝ)) :=
        mul_le_mul_of_nonneg_left hswap (by positivity)
    _ ≤ 3 * (2 : ℝ) ^ m * (2 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 1)) := by
        gcongr
        · exact sum_inv_sq_primes_le P hP
        · exact sum_cardFactors_le (m - 1) N P hP
    _ = 6 * (2 : ℝ) ^ m * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (m - 1) := by ring

lemma sum_close_pairs_W_le (m : ℕ) (W : Finset ℕ) (hW : ∀ p ∈ W, Nat.Prime p ∧ 100 ≤ (p : ℝ))
    (hm : 2 ≤ m) :
    ∑ A ∈ (W.powersetCard m).filter (fun A : Finset ℕ =>
        ∃ p : ℕ, p ∈ A ∧ ∃ p' : ℕ, p' ∈ A ∧ p < p' ∧ Real.log (p' : ℝ) < 8 * Real.log (p : ℝ)),
      ∏ q ∈ A, (1 : ℝ) / (q : ℝ) ≤
      1303 * (∑ p ∈ W, (1 : ℝ) / (p : ℝ)) ^ (m - 1) := by
  let Bad := (W.powersetCard m).filter (fun A : Finset ℕ =>
      ∃ p : ℕ, p ∈ A ∧ ∃ p' : ℕ, p' ∈ A ∧ p < p' ∧ Real.log (p' : ℝ) < 8 * Real.log (p : ℝ))
  let near : ℕ → Finset ℕ := fun p => W.filter (fun p' : ℕ => p < p' ∧ Real.log (p' : ℝ) < 8 * Real.log (p : ℝ))
  have hcov : Bad ⊆ W.biUnion (fun p => (near p).biUnion (fun p' =>
      (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B)))) := by
    intro A hA
    obtain ⟨hAp, p, hpA, p', hp'A, hpp', hlog⟩ := Finset.mem_filter.mp hA
    obtain ⟨hAW, hcard⟩ := Finset.mem_powersetCard.mp hAp
    let B := (A.erase p).erase p'
    have hp'er : p' ∈ A.erase p := Finset.mem_erase.mpr ⟨by omega, hp'A⟩
    have hBW : B ⊆ (W.erase p).erase p' := Finset.erase_subset_erase p' (Finset.erase_subset_erase p hAW)
    have hBcard : B.card = m - 2 := by
      dsimp [B]; rw [Finset.card_erase_of_mem hp'er, Finset.card_erase_of_mem hpA, hcard]; omega
    have hrec : insert p (insert p' B) = A := by
      dsimp [B]; rw [Finset.insert_erase hp'er, Finset.insert_erase hpA]
    exact Finset.mem_biUnion.mpr ⟨p, hAW hpA, Finset.mem_biUnion.mpr ⟨p',
      Finset.mem_filter.mpr ⟨hAW hp'A, hpp', hlog⟩,
      Finset.mem_image.mpr ⟨B, Finset.mem_powersetCard.mpr ⟨hBW, hBcard⟩, hrec⟩⟩⟩
  have hnear_bd : ∀ p ∈ W, ∑ p' ∈ near p, (1 : ℝ) / (p' : ℝ) ≤ 1303 := by
    intro p hp
    have hp100 : (100 : ℝ) ≤ (p : ℝ) := (hW p hp).2
    have hppos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp8 : (p : ℝ) ≤ (p : ℝ) ^ (8 : ℕ) := le_self_pow₀ (by linarith) (by norm_num)
    have hsub : near p ⊆ (Finset.Ioc ⌊(p : ℝ)⌋₊ ⌊(p : ℝ) ^ (8 : ℕ)⌋₊).filter Nat.Prime := by
      intro p' hp'
      obtain ⟨hp'W, hlt, hlog⟩ := Finset.mem_filter.mp hp'
      have hp'pr := (hW p' hp'W).1
      have hp'pos : (0 : ℝ) < (p' : ℝ) := by exact_mod_cast hp'pr.pos
      have hle8 : (p' : ℝ) ≤ (p : ℝ) ^ (8 : ℕ) := by
        have h1 : Real.log (p' : ℝ) ≤ Real.log ((p : ℝ) ^ (8 : ℕ)) := by rw [Real.log_pow]; push_cast; linarith
        exact (Real.log_le_log_iff hp'pos (pow_pos hppos 8)).mp h1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hle8⟩, hp'pr⟩
      rw [Nat.floor_natCast]; exact hlt
    have hm := (abs_le.mp (mertens_interval hp100 hp8)).2
    have hll : Real.log (Real.log ((p : ℝ) ^ (8 : ℕ))) - Real.log (Real.log (p : ℝ)) = Real.log 8 := by
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      rw [Real.log_pow]; push_cast; rw [Real.log_mul (by norm_num) hlp.ne']; ring
    have hlog8 : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hsub (fun _ _ _ => by positivity)
    linarith
  have hinner : ∀ p ∈ W, ∀ p' ∈ near p,
      ∑ A ∈ (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B)),
        ∏ q ∈ A, (1 : ℝ) / (q : ℝ) ≤
        ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) ^ (m - 2) := by
    intro p _ p' hp'
    have hpp' : p < p' := (Finset.mem_filter.mp hp').2.1
    have hle1 : ∑ A ∈ (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B)),
        ∏ q ∈ A, (1 : ℝ) / (q : ℝ) ≤
        ∑ B ∈ ((W.erase p).erase p').powersetCard (m - 2),
          ∏ q ∈ insert p (insert p' B), (1 : ℝ) / (q : ℝ) :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hprod_eq : ∀ B ∈ ((W.erase p).erase p').powersetCard (m - 2),
        ∏ q ∈ insert p (insert p' B), (1 : ℝ) / (q : ℝ) =
        ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * ∏ q ∈ B, (1 : ℝ) / (q : ℝ) := by
      intro B hB
      have hBsub := (Finset.mem_powersetCard.mp hB).1
      have hp'B : p' ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
      have hpB : p ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub h)).2).1 rfl
      have hp_ins : p ∉ insert p' B := by simp [show p ≠ p' by omega, hpB]
      rw [Finset.prod_insert hp_ins, Finset.prod_insert hp'B, mul_assoc]
    calc
      ∑ A ∈ (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B)),
          ∏ q ∈ A, (1 : ℝ) / (q : ℝ)
        ≤ ∑ B ∈ ((W.erase p).erase p').powersetCard (m - 2),
            (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * ∏ q ∈ B, (1 : ℝ) / (q : ℝ)) :=
          hle1.trans_eq (Finset.sum_congr rfl hprod_eq)
      _ = ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * elemSym (m - 2) ((W.erase p).erase p') :=
          (Finset.mul_sum ..).symm
      _ ≤ ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * elemSym (m - 2) W := by
          gcongr
          exact elemSym_mono ((Finset.erase_subset p' _).trans (Finset.erase_subset p W))
      _ ≤ ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) ^ (m - 2) := by
          gcongr
          exact (elemSym_le_pow (m - 2) W).trans
            (div_le_self (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
              (by exact_mod_cast Nat.factorial_pos (m - 2)))
  have hS0 : 0 ≤ ∑ q ∈ W, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  calc
    ∑ A ∈ Bad, ∏ q ∈ A, (1 : ℝ) / (q : ℝ)
      ≤ ∑ A ∈ W.biUnion (fun p => (near p).biUnion (fun p' =>
          (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B)))),
          ∏ q ∈ A, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ ∑ p ∈ W, ∑ A ∈ (near p).biUnion (fun p' =>
          (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B))),
          ∏ q ∈ A, (1 : ℝ) / (q : ℝ) :=
        sum_biUnion_le_nonneg (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ ∑ p ∈ W, ∑ p' ∈ near p, ∑ A ∈ (((W.erase p).erase p').powersetCard (m - 2)).image (fun B => insert p (insert p' B)),
          ∏ q ∈ A, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_biUnion_le_nonneg (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ ∑ p ∈ W, ∑ p' ∈ near p,
          (((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (p' : ℝ)) * (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) ^ (m - 2)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => hinner p hp p' hp'
    _ = ∑ p ∈ W, ((1 : ℝ) / (p : ℝ)) * (∑ p' ∈ near p, (1 : ℝ) / (p' : ℝ)) *
          (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) ^ (m - 2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ ∑ p ∈ W, ((1 : ℝ) / (p : ℝ)) * 1303 * (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) ^ (m - 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have h1 := mul_le_mul_of_nonneg_left (hnear_bd p hp) (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hS0 _)
    _ = 1303 * (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) ^ (m - 1) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, show m - 1 = (m - 2) + 1 by omega, pow_succ']
        ring

/-! ### Part 4: Algebraic helpers for power differences and binomial sum -/

lemma pow_sub_pow_abs_le (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * (max a b) ^ (m - 1) * |a - b| := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have h1 : a ^ (j + 2) - b ^ (j + 2) = a * (a ^ (j + 1) - b ^ (j + 1)) + (a - b) * b ^ (j + 1) := by ring
      rw [h1]
      have htri := abs_add_le (a * (a ^ (j + 1) - b ^ (j + 1))) ((a - b) * b ^ (j + 1))
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg (pow_nonneg hb _)] at htri
      have ha_le : a ≤ max a b := le_max_left a b
      have hb_le : b ≤ max a b := le_max_right a b
      have hmax0 : 0 ≤ max a b := le_trans ha ha_le
      have h2 : a * |a ^ (j + 1) - b ^ (j + 1)| ≤
          max a b * (((j + 1 : ℕ) : ℝ) * (max a b) ^ j * |a - b|) := by
        have hsub : j + 1 - 1 = j := by omega
        rw [hsub] at ih
        exact mul_le_mul ha_le ih (abs_nonneg _) hmax0
      have h3 : |a - b| * b ^ (j + 1) ≤ |a - b| * (max a b) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hb_le (j + 1)) (abs_nonneg _)
      have hsub2 : j + 2 - 1 = j + 1 := by omega
      rw [hsub2]
      have heq1 : max a b * (((j + 1 : ℕ) : ℝ) * (max a b) ^ j * |a - b|) =
          ((j + 1 : ℕ) : ℝ) * (max a b) ^ (j + 1) * |a - b| := by rw [pow_succ']; ring
      have heq2 : ((j + 2 : ℕ) : ℝ) * (max a b) ^ (j + 1) * |a - b| =
          ((j + 1 : ℕ) : ℝ) * (max a b) ^ (j + 1) * |a - b| + |a - b| * (max a b) ^ (j + 1) := by
        push_cast; ring
      linarith

lemma sub_rpow_bernoulli (m : ℕ) (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hδa : δ ≤ a) :
    (a - δ) ^ m ≥ a ^ m - (m : ℝ) * δ * a ^ (m - 1) := by
  have h := pow_sub_pow_abs_le m a (a - δ) ha (by linarith)
  have hmax : max a (a - δ) = a := max_eq_left (by linarith)
  have habs : |a - (a - δ)| = δ := by rw [sub_sub_cancel, abs_of_nonneg hδ]
  rw [hmax, habs] at h
  have := (abs_le.mp h).2
  linarith

lemma elemSym_approx_pow (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (A E M : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hM1 : 1 ≤ M)
    (hdiff : |(∑ p ∈ S, (1 : ℝ) / (p : ℝ)) - A| ≤ E)
    (hAM : A + E ≤ M) :
    |elemSym m S - A ^ m / (m.factorial : ℝ)| ≤
      if m = 0 then 0 else (m : ℝ) * M ^ (m - 1) * (E + 2) := by
  let U := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => by positivity
  have hUM : U ≤ M := by linarith [(abs_le.mp hdiff).2]
  have hA_le_M : A ≤ M := by linarith
  have hmaxM : max U A ≤ M := max_le hUM hA_le_M
  cases m with
  | zero => simp [elemSym_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false]
    have h1 := elemSym_le_pow (k + 1) S
    have h2 := pow_sub_elemSym_le (k + 1) S hS
    have hpow := pow_sub_pow_abs_le (k + 1) U A hU0 hA
    have hfac1 : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    have hpow_div : |U ^ (k + 1) / ((k + 1).factorial : ℝ) - A ^ (k + 1) / ((k + 1).factorial : ℝ)| ≤
        ((k + 1 : ℕ) : ℝ) * M ^ k * E := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ))]
      have h3 : |U ^ (k + 1) - A ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * E := by
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub] at hpow
        have hmax0 : 0 ≤ max U A := le_trans hU0 (le_max_left _ _)
        have hmp := pow_le_pow_left₀ hmax0 hmaxM k
        calc
          |U ^ (k + 1) - A ^ (k + 1)| ≤ ((k + 1 : ℕ) : ℝ) * (max U A) ^ k * |U - A| := hpow
          _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ k * E :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmp (by positivity)) hdiff (abs_nonneg _) (by positivity)
      exact (div_le_self (abs_nonneg _) hfac1).trans h3
    have htri := abs_sub_le (elemSym (k + 1) S) (U ^ (k + 1) / ((k + 1).factorial : ℝ))
      (A ^ (k + 1) / ((k + 1).factorial : ℝ))
    have h2' : |elemSym (k + 1) S - U ^ (k + 1) / ((k + 1).factorial : ℝ)| ≤
        2 * ((k + 1 : ℕ) : ℝ) * M ^ k := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      refine h2.trans ?_
      split_ifs with hk1
      · positivity
      · have hU_pow : U ^ (k + 1 - 2) ≤ M ^ k := by
          have h1' : U ^ (k + 1 - 2) ≤ M ^ (k + 1 - 2) := pow_le_pow_left₀ hU0 hUM _
          have h2' : M ^ (k + 1 - 2) ≤ M ^ k := pow_le_pow_right₀ hM1 (by omega)
          exact h1'.trans h2'
        exact mul_le_mul_of_nonneg_left hU_pow (by positivity)
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    linarith

lemma prod_primes_facts {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p) :
    let d := ∏ p ∈ A, p
    0 < d ∧ Squarefree d ∧ d.primeFactors = A ∧ ArithmeticFunction.cardFactors d = A.card ∧
      (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = (1 : ℝ) / (d : ℝ) := by
  intro d
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hA p hp).pos
  have hpf : d.primeFactors = A := Nat.primeFactors_prod hA
  have hsq : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hpA : p ∈ A := hpf ▸ Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_left p p).trans hpp, hd_pos.ne'⟩
    have hsp : p * ∏ q ∈ A.erase p, q = d := Finset.mul_prod_erase A (fun q => q) hpA
    rw [← hsp] at hpp
    have hdvd : p ∣ ∏ q ∈ A.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa [mul_comm] using hpp)
    have hcop : Nat.Coprime p (∏ q ∈ A.erase p, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hA q (Finset.mem_erase.mp hq).2)).mpr (Ne.symm (Finset.mem_erase.mp hq).1)
    exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd))
  have hcf : ArithmeticFunction.cardFactors d = A.card := by
    have h1 : ArithmeticFunction.cardFactors d = d.primeFactors.card := by
      have hlen : d.primeFactorsList.Nodup := Nat.squarefree_iff_nodup_primeFactorsList hd_pos.ne' |>.mp hsq
      rw [ArithmeticFunction.cardFactors_apply,
        ← List.toFinset_card_of_nodup hlen]
      rfl
    rw [h1, hpf]
  have hinv : (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = (1 : ℝ) / (d : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
  exact ⟨hd_pos, hsq, hpf, hcf, hinv⟩

lemma choose_div_factorial {r' i : ℕ} (hi : i ≤ r') :
    (Nat.choose r' i : ℝ) / (r'.factorial : ℝ) =
      (1 / (i.factorial : ℝ)) * (1 / ((r' - i).factorial : ℝ)) := by
  have h1 : (Nat.choose r' i : ℝ) * (i.factorial : ℝ) * ((r' - i).factorial : ℝ) = (r'.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hf1 : (r'.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hf3 : ((r' - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hf1, hf2, hf3]
  linarith

/-! ### Part 5: Modular Assembly -/

def AcConst (r : ℕ) (C0 : ℝ) : ℝ := 3 * C0 + 2000 + Real.log ((r + 2 : ℕ) : ℝ)

def BsigConst (r : ℕ) (σ0 : ℝ) : ℝ := 1300 + Real.log (((r + 1 : ℕ) : ℝ) / σ0)

def KConst (r : ℕ) (σ0 C0 : ℝ) : ℝ :=
  (10 ^ 6 : ℝ) * (2 : ℝ) ^ (3 * r + 4) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + BsigConst r σ0 + 1)

def L2Min (r : ℕ) (σ0 C0 : ℝ) : ℝ :=
  max (Real.exp 10) (max ((100 * AcConst r C0) ^ 2) (max (100 * ((r : ℝ) + 2)) (100 / σ0)))

def LMin (r : ℕ) (σ0 C0 : ℝ) : ℝ :=
  max (Real.exp (L2Min r σ0 C0))
    (max (1000 * ((r + 2 : ℕ) : ℝ) / σ0) ((1000 * ((r + 2 : ℕ) : ℝ)) ^ (4 : ℕ)))

def X0Const (r : ℕ) (σ0 C0 : ℝ) : ℝ :=
  max (Real.exp (LMin r σ0 C0)) ((4 : ℝ) ^ (1 / σ0) + 1000)

def rfunDef (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ)) then rhoFn d else 0

def MrDef (r : ℕ) (b : ℤ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ S, if ArithmeticFunction.cardFactors d = r then rfunDef b d / (d : ℝ) else 0

def inGDef (k : ℕ) (W Wp : Finset ℕ) (d : ℕ) : Prop :=
  Squarefree d ∧ ((d.primeFactors.filter (fun p => p ∈ W)).card ≥ k) ∧
    (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp → p' ∈ Wp → p < p' →
      8 * Real.log (p : ℝ) ≤ Real.log (p' : ℝ))

def inUDef (k : ℕ) (Wp : Finset ℕ) (d : ℕ) : Prop :=
  (d.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k

def varpiDef (b : ℤ) : ℕ := if Even b then 0 else 1

lemma exp10_ge_100 : (100 : ℝ) ≤ Real.exp 10 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp100_ge_1000 : (1000 : ℝ) ≤ Real.exp 100 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

lemma rfunDef_nonneg (b : ℤ) (d : ℕ) : 0 ≤ rfunDef b d := by
  unfold rfunDef; split_ifs
  · linarith [rhoFn_ge_one d]
  · exact le_rfl

lemma MrDef_nonneg (r : ℕ) (b : ℤ) (S : Finset ℕ) : 0 ≤ MrDef r b S :=
  Finset.sum_nonneg fun d _ => by
    split_ifs
    · exact div_nonneg (rfunDef_nonneg b d) (Nat.cast_nonneg d)
    · exact le_rfl

lemma AcConst_pos (r : ℕ) {C0 : ℝ} (hC0 : 1 ≤ C0) : 0 < AcConst r C0 := by
  have h1 : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
  unfold AcConst; linarith

lemma BsigConst_pos (r : ℕ) {σ0 : ℝ} (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) : 0 < BsigConst r σ0 := by
  have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / σ0 := by
    rw [one_le_div hσ0]
    have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 1 by omega)
    linarith
  have h2 : 0 ≤ Real.log (((r + 1 : ℕ) : ℝ) / σ0) := Real.log_nonneg h1
  unfold BsigConst; linarith

lemma KConst_pos (r : ℕ) {σ0 C0 : ℝ} (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0) :
    0 < KConst r σ0 C0 := by
  have h1 := AcConst_pos r hC0
  have h2 := BsigConst_pos r hσ0 hσ1
  unfold KConst; positivity

lemma scale_facts {r : ℕ} {σ0 C0 x : ℝ} (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) :
    let L := Real.log x
    let L2 := Real.log L
    0 < x ∧ Real.exp 100 ≤ x ∧ 1000 ≤ x ∧ (4 : ℝ) < x ^ σ0 ∧
    LMin r σ0 C0 ≤ L ∧ 1000 ≤ L ∧ 0 < L ∧
    L2Min r σ0 C0 ≤ L2 ∧ Real.exp 10 ≤ L2 ∧ 100 ≤ L2 ∧ 0 < L2 ∧
    10 ≤ Real.log L2 ∧ 0 < Real.log L2 ∧ Real.log L2 ≤ L2 ∧
    AcConst r C0 * Real.log L2 ≤ L2 ∧ 100 * AcConst r C0 ≤ L2 ∧ Real.log L2 + 2000 ≤ L2 := by
  intro L L2
  have hL2_min_ge : Real.exp 10 ≤ L2Min r σ0 C0 := le_max_left _ _
  have hL_min_ge : Real.exp (L2Min r σ0 C0) ≤ LMin r σ0 C0 := le_max_left _ _
  have hx_exp : Real.exp (LMin r σ0 C0) ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_exp
  have hL_ge : LMin r σ0 C0 ≤ L := by simpa [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_exp
  have hL2_ge : L2Min r σ0 C0 ≤ L2 := by
    have h1 : Real.exp (L2Min r σ0 C0) ≤ L := hL_min_ge.trans hL_ge
    simpa [L2, Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hL2_e10 : Real.exp 10 ≤ L2 := hL2_min_ge.trans hL2_ge
  have hlogL2_10 : 10 ≤ Real.log L2 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hL2_e10
  have hL2_100 : 100 ≤ L2 := exp10_ge_100.trans hL2_e10
  have hL2_pos : 0 < L2 := by linarith
  have hL_1000 : 1000 ≤ L := by
    have h1 : (100 : ℝ) ≤ L2Min r σ0 C0 := exp10_ge_100.trans hL2_min_ge
    exact exp100_ge_1000.trans ((Real.exp_le_exp.mpr h1).trans (hL_min_ge.trans hL_ge))
  have hLmin_1000 : (1000 : ℝ) ≤ LMin r σ0 C0 :=
    exp100_ge_1000.trans ((Real.exp_le_exp.mpr (exp10_ge_100.trans hL2_min_ge)).trans hL_min_ge)
  have hx_e100 : Real.exp 100 ≤ x :=
    (Real.exp_le_exp.mpr (by linarith [hLmin_1000] : (100 : ℝ) ≤ LMin r σ0 C0)).trans hx_exp
  have hx_1000 : 1000 ≤ x := exp100_ge_1000.trans hx_e100
  have hx_sig : (4 : ℝ) < x ^ σ0 := by
    have hx4 : (4 : ℝ) ^ (1 / σ0) < x := by
      have := (le_max_right (Real.exp (LMin r σ0 C0)) ((4 : ℝ) ^ (1 / σ0) + 1000)).trans hx
      linarith
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num) _) hx4 hσ0
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hσ0.ne', Real.rpow_one] at h1
  have hAc_pos := AcConst_pos r hC0
  have hAc_sq : (100 * AcConst r C0) ^ 2 ≤ L2 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL2_ge
  have hAc_100 : 100 * AcConst r C0 ≤ L2 := by
    have : (1 : ℝ) ≤ 100 * AcConst r C0 := by
      have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      unfold AcConst; linarith
    nlinarith
  have hAc_log : AcConst r C0 * Real.log L2 ≤ L2 := by
    have hsqrt : 100 * AcConst r C0 ≤ Real.sqrt L2 := by
      rw [Real.le_sqrt (by positivity) hL2_pos.le]; exact hAc_sq
    have hlog_sq : Real.log L2 ≤ 2 * Real.sqrt L2 := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL2_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hL2_pos] at h1
      rw [Real.sqrt_eq_rpow]; linarith
    have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2_pos.le
    nlinarith [Real.sqrt_nonneg L2]
  have hlogL2_2000 : Real.log L2 + 2000 ≤ L2 := by
    have hAc_big : (1000 : ℝ) ≤ AcConst r C0 := by
      have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      unfold AcConst; linarith
    have hL2_big : (100000 : ℝ) ≤ L2 := by linarith
    have hlog_sq : Real.log L2 ≤ 2 * Real.sqrt L2 := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL2_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hL2_pos] at h1
      rw [Real.sqrt_eq_rpow]; linarith
    have hsq : Real.sqrt L2 * Real.sqrt L2 = L2 := Real.mul_self_sqrt hL2_pos.le
    have hrt : (10 : ℝ) ≤ Real.sqrt L2 := by rw [Real.le_sqrt (by norm_num) hL2_pos.le]; linarith
    nlinarith
  exact ⟨hxpos, hx_e100, hx_1000, hx_sig, hL_ge, hL_1000, by linarith,
    hL2_ge, hL2_e10, hL2_100, hL2_pos, hlogL2_10, by linarith,
    by linarith [Real.log_le_sub_one_of_pos hL2_pos], hAc_log, hAc_100, hlogL2_2000⟩

lemma case_r'_zero {r k : ℕ} {δ0 σ0 x γ : ℝ} {b : ℤ} {W Wp : Finset ℕ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ0) (hx1000 : 1000 ≤ x) (hx_sig : (4 : ℝ) < x ^ σ0)
    (hWp : ∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧
      (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWWp : W ⊆ Wp) (hvr : varpiDef b ≤ r) (hr'0 : r - varpiDef b = 0) :
    let L := Real.log x
    let L2 := Real.log L
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let beta := ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i)
    |MrDef r b (Finset.range (⌊x⌋₊ + 1)) - main| ≤ 0 ∧
    (beta - (r : ℝ) * δ0) * main - 0 ≤
      MrDef r b ((Finset.range (⌊Real.exp (L ^ (1 - δ0))⌋₊ + 1)).filter (fun d => inGDef k W Wp d)) ∧
    MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => inUDef k Wp d)) ≤ beta * main + 0 ∧
    MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => ¬ inGDef k W Wp d)) ≤ (1 - beta) * main + 0 ∧
    MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ))) ≤ 0 := by
  intro L L2 varpi r' main beta
  have hbeta0 : beta = 0 := by
    dsimp [beta, r']; rw [hr'0, Finset.Icc_eq_empty (by omega)]; simp
  have hmain_eq : main = 1 / (2 : ℝ) ^ varpi := by dsimp [main, r']; rw [hr'0]; simp
  have hMr_exact : ∀ d : ℕ, ArithmeticFunction.cardFactors d = r → rfunDef b d ≠ 0 → d = 2 ^ varpi := by
    intro d hcf hrf
    unfold rfunDef at hrf
    have hcond : Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ)) := by
      by_contra hc; rw [ite_eq_right hc] at hrf; exact hrf rfl
    by_cases hbe : Even b
    · have hv0 : varpi = 0 := by dsimp [varpi, varpiDef]; rw [ite_eq_left hbe]
      have hr0 : r = 0 := by omega
      rw [hr0] at hcf
      have hd0 : d ≠ 0 := by
        intro h0; subst h0
        have hb1 : b.natAbs = 1 := by simpa using hcond.1
        obtain ⟨t, ht⟩ := hbe
        have h2b : 2 ∣ b.natAbs := ⟨t.natAbs, by omega⟩
        omega
      have hd1 : d = 1 := by
        by_contra h1
        have hp := Nat.minFac_prime h1
        have hpos : 0 < ArithmeticFunction.cardFactors d := by
          rw [ArithmeticFunction.cardFactors_apply]
          exact List.length_pos_of_mem ((Nat.mem_primeFactorsList hd0).mpr ⟨hp, Nat.minFac_dvd d⟩)
        omega
      rw [hv0, pow_zero]; exact hd1
    · have hv1 : varpi = 1 := by dsimp [varpi, varpiDef]; rw [ite_eq_right hbe]
      have hr1 : r = 1 := by omega
      rw [hr1] at hcf
      have hdpr : Nat.Prime d := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcf
      have h2dvd : 2 ∣ d := by
        obtain ⟨t, ht⟩ := hcond.2
        have h2bd : (2 : ℤ) ∣ b * (d : ℤ) := ⟨t, by omega⟩
        have h2b : ¬ (2 : ℤ) ∣ b := fun ⟨u, hu⟩ => hbe ⟨u, by omega⟩
        exact Int.ofNat_dvd.mp ((Int.prime_two.dvd_or_dvd h2bd).resolve_left h2b)
      have hd2 : d = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hdpr).mp h2dvd).symm
      rw [hv1, pow_one]; exact hd2
  have h2v_mem : 2 ^ varpi ∈ Finset.range (⌊x⌋₊ + 1) := by
    rw [Finset.mem_range]
    have hv_le : 2 ^ varpi ≤ 2 := by dsimp [varpi, varpiDef]; split_ifs <;> norm_num
    have hx2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h2v_val : (if ArithmeticFunction.cardFactors (2 ^ varpi) = r then
      rfunDef b (2 ^ varpi) / ((2 ^ varpi : ℕ) : ℝ) else 0) = 1 / (2 : ℝ) ^ varpi := by
    by_cases hbe : Even b
    · have hv0 : varpi = 0 := by dsimp [varpi, varpiDef]; rw [ite_eq_left hbe]
      have hr0 : r = 0 := by omega
      have hrf : rfunDef b 1 = 1 := by
        unfold rfunDef rhoFn; rw [ite_eq_left ⟨Nat.coprime_one_left _, by simpa using hbe⟩]; simp
      rw [hv0, pow_zero, hr0, ite_eq_left (by simp), hrf]; norm_num
    · have hv1 : varpi = 1 := by dsimp [varpi, varpiDef]; rw [ite_eq_right hbe]
      have hr1 : r = 1 := by omega
      have hcop2 : Nat.Coprime 2 b.natAbs := Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨u, hu⟩ =>
        hbe ⟨if 0 ≤ b then (u : ℤ) else -(u : ℤ), by split_ifs <;> omega⟩
      have hrf : rfunDef b 2 = 1 := by
        unfold rfunDef rhoFn
        rw [ite_eq_left ⟨hcop2, ⟨b, by ring⟩⟩]
        have hemp : (2 : ℕ).primeFactors.filter (fun p => 2 < p) = ∅ := by
          ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
          rintro ⟨⟨hp, hd, _⟩, h2p⟩
          have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd; omega
        rw [hemp, Finset.prod_empty]
      rw [hv1, pow_one, hr1, ite_eq_left (ArithmeticFunction.cardFactors_apply_prime Nat.prime_two), hrf]; norm_num
  have hMr_full : MrDef r b (Finset.range (⌊x⌋₊ + 1)) = 1 / (2 : ℝ) ^ varpi := by
    unfold MrDef
    rw [Finset.sum_eq_single (2 ^ varpi)]
    · exact h2v_val
    · intro d _ hne
      split_ifs with hcf
      · by_cases hrf : rfunDef b d = 0
        · simp [hrf]
        · exact False.elim (hne (hMr_exact d hcf hrf))
      · rfl
    · intro hnot; exact False.elim (hnot h2v_mem)
  have hnot_inU : ¬ inUDef k Wp (2 ^ varpi) := by
    unfold inUDef
    have hemp : (2 ^ varpi).primeFactors.filter (fun p => p ∈ Wp) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hpf, hpWp⟩
      have hodd := (hWp p hpWp).2.1
      have hpr := (hWp p hpWp).1
      have hp2 : p ∣ 2 := hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hpf)
      have heq2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hp2
      subst heq2; exact Nat.not_odd_iff_even.mpr even_two hodd
    rw [hemp, Finset.card_empty]; omega
  have hMr_inU : MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => inUDef k Wp d)) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    split_ifs with hcf
    · by_cases hrf : rfunDef b d = 0
      · simp [hrf]
      · exfalso; exact hnot_inU (hMr_exact d hcf hrf ▸ (Finset.mem_filter.mp hd).2)
    · rfl
  have hMr_notG : MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => ¬ inGDef k W Wp d)) ≤ main := by
    rw [hmain_eq, ← hMr_full]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => by
      split_ifs
      · exact div_nonneg (rfunDef_nonneg b d) (Nat.cast_nonneg d)
      · exact le_rfl
  have hMr_big : MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    split_ifs with hcf
    · by_cases hrf : rfunDef b d = 0
      · simp [hrf]
      · exfalso
        have hdeq := hMr_exact d hcf hrf
        have hgt : x ^ σ0 < (d : ℝ) := (Finset.mem_filter.mp hd).2
        have hdle : (d : ℝ) ≤ 2 := by rw [hdeq]; dsimp [varpi, varpiDef]; split_ifs <;> norm_num
        linarith
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hMr_full, hmain_eq, sub_self, abs_zero]
  · rw [hbeta0, zero_sub, sub_zero]
    have hm0 : 0 ≤ main := by rw [hmain_eq]; positivity
    have hneg : -((r : ℝ) * δ0) * main ≤ 0 := by nlinarith [mul_nonneg (Nat.cast_nonneg r) hδ0.le]
    exact hneg.trans (MrDef_nonneg r b _)
  · rw [hMr_inU, hbeta0]; simp
  · rw [hbeta0]; simpa using hMr_notG
  · rw [hMr_big]

lemma helper_Pall_Py_sum {x : ℝ} {b : ℤ} (hb0 : b ≠ 0) (hx_e100 : Real.exp 100 ≤ x) (hbx : (b.natAbs : ℝ) ≤ x) :
    let N := ⌊x⌋₊
    let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
    ∀ y : ℝ, 100 ≤ y → y ≤ x →
      |(∑ p ∈ Pall.filter (fun p => p ≤ ⌊y⌋₊), (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)| ≤
        Real.log (Real.log (Real.log x)) + 1610 := by
  intro N Pall y hy100 hyx
  let Pfull_y := (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime
  let Py := Pall.filter (fun p => p ≤ ⌊y⌋₊)
  have hsub : Py ⊆ Pfull_y := fun p hp => by
    obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
    have hpr := (Finset.mem_filter.mp hpP).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpy⟩, hpr⟩
  have hsdiff_sub : Pfull_y \ Py ⊆ {2} ∪ b.natAbs.primeFactors := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp h1
    rw [Finset.mem_filter] at h2
    have hpy : p ≤ ⌊y⌋₊ := (Finset.mem_Icc.mp hpI).2
    have hpN : p ≤ N := hpy.trans (Nat.floor_mono hyx)
    by_cases hp2 : p = 2
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hp2)
    · refine Finset.mem_union_right _ ?_
      have hodd : Odd p := hpr.odd_of_ne_two hp2
      have hdvd : (p : ℤ) ∣ b := by
        by_contra hnd
        exact h2 ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpN⟩, hpr, hodd, hnd⟩, hpy⟩
      exact Nat.mem_primeFactors.mpr ⟨hpr, Int.ofNat_dvd_left.mp hdvd, Int.natAbs_ne_zero.mpr hb0⟩
  have hdiff_le : (∑ p ∈ Pfull_y, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Py, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (Real.log x)) + 806 := by
    have hsd : ∑ p ∈ Pfull_y, (1 : ℝ) / (p : ℝ) - ∑ p ∈ Py, (1 : ℝ) / (p : ℝ) =
        ∑ p ∈ Pfull_y \ Py, (1 : ℝ) / (p : ℝ) := by
      have := Finset.sum_sdiff hsub (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)); linarith
    rw [hsd]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsdiff_sub (fun _ _ _ => by positivity)
    have h2 : ∑ p ∈ ({2} ∪ b.natAbs.primeFactors : Finset ℕ), (1 : ℝ) / (p : ℝ) ≤
        (1 / 2 : ℝ) + ∑ p ∈ b.natAbs.primeFactors, (1 : ℝ) / (p : ℝ) := by
      have := sum_union_le_nonneg (s₁ := ({2} : Finset ℕ)) (s₂ := b.natAbs.primeFactors)
        (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity)
      simpa using this
    have h3 := sum_inv_primeFactors_le b.natAbs (Int.natAbs_pos.mpr hb0) hx_e100 hbx
    linarith
  have hdiff_nn : 0 ≤ (∑ p ∈ Pfull_y, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Py, (1 : ℝ) / (p : ℝ)) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      hsub (fun _ _ _ => by positivity); linarith
  have hm := mertens_prefix hy100
  rw [abs_le] at hm ⊢
  constructor <;> linarith

lemma helper_Mr_reduce_le {r : ℕ} {b : ℤ} {N : ℕ} (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b)
    (S : Finset ℕ) (hSN : S ⊆ Finset.range (N + 1)) :
    let varpi := varpiDef b
    let r' := r - varpi
    let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
    let P2 := insert 2 Pall
    let validD' : ℕ → Prop := fun d' => ArithmeticFunction.cardFactors d' = r' ∧ ∀ p ∈ d'.primeFactors, p ∈ P2
    MrDef r b S ≤ (1 / (2 : ℝ) ^ varpi) * ∑ d' ∈ (Finset.range (N + 1)).filter
      (fun d' : ℕ => 2 ^ varpi * d' ∈ S ∧ validD' d'), rhoFn d' / (d' : ℝ) := by
  intro varpi r' Pall P2 validD'
  have h2v_dvd : ∀ d : ℕ, Even (b * (d : ℤ)) → 2 ^ varpi ∣ d := by
    intro d hev
    by_cases hbe : Even b
    · have hv0 : varpi = 0 := by dsimp [varpi, varpiDef]; rw [ite_eq_left hbe]
      rw [hv0, pow_zero]; exact one_dvd _
    · have hv1 : varpi = 1 := by dsimp [varpi, varpiDef]; rw [ite_eq_right hbe]
      rw [hv1, pow_one]
      obtain ⟨t, ht⟩ := hev
      have h2bd : (2 : ℤ) ∣ b * (d : ℤ) := ⟨t, by omega⟩
      have h2b : ¬ (2 : ℤ) ∣ b := fun ⟨u, hu⟩ => hbe ⟨u, by omega⟩
      exact Int.ofNat_dvd.mp ((Int.prime_two.dvd_or_dvd h2bd).resolve_left h2b)
  unfold MrDef
  have hfilt : ∑ d ∈ S, (if ArithmeticFunction.cardFactors d = r then rfunDef b d / (d : ℝ) else 0) =
      ∑ d ∈ S.filter (fun d => ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ))),
        rhoFn d / (d : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold rfunDef; split_ifs <;> simp_all
  rw [hfilt, Finset.mul_sum]
  have h2v_pos : 0 < 2 ^ varpi := pow_pos (by norm_num) varpi
  let Sgood := S.filter (fun d => ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ)))
  have hinj : Set.InjOn (fun d => d / 2 ^ varpi) (Sgood : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    have h1 := h2v_dvd d1 (Finset.mem_filter.mp (Finset.mem_coe.mp hd1)).2.2.2
    have h2 := h2v_dvd d2 (Finset.mem_filter.mp (Finset.mem_coe.mp hd2)).2.2.2
    dsimp only at heq
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hsub : Sgood.image (fun d => d / 2 ^ varpi) ⊆
      (Finset.range (N + 1)).filter (fun d' : ℕ => 2 ^ varpi * d' ∈ S ∧ validD' d') := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨hdS, hcf, hcop, hev⟩ := Finset.mem_filter.mp hd
    have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
    have hdvd := h2v_dvd d hev
    have hmul : 2 ^ varpi * (d / 2 ^ varpi) = d := Nat.mul_div_cancel' hdvd
    have hd'0 : d / 2 ^ varpi ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
    have hdN : d < N + 1 := Finset.mem_range.mp (hSN hdS)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self d _) hdN), hmul.symm ▸ hdS, ?_, ?_⟩
    · have h1 := ArithmeticFunction.cardFactors_mul h2v_pos.ne' hd'0
      rw [hmul, ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two] at h1; omega
    · intro p hp
      obtain ⟨hpr, hpd', _⟩ := Nat.mem_primeFactors.mp hp
      by_cases hp2 : p = 2
      · rw [hp2]; exact Finset.mem_insert_self 2 Pall
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, ?_⟩, hpr, hpr.odd_of_ne_two hp2, ?_⟩)
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (hpd'.trans (Nat.div_dvd_of_dvd hdvd)); omega
        · intro hpb
          have hp_g : p ∣ Nat.gcd d b.natAbs := Nat.dvd_gcd (hpd'.trans (Nat.div_dvd_of_dvd hdvd)) (Int.ofNat_dvd_left.mp hpb)
          rw [hcop.gcd_eq_one] at hp_g
          exact hpr.ne_one (Nat.dvd_one.mp hp_g)
  have hterm_eq : ∀ d ∈ Sgood,
      rhoFn d / (d : ℝ) = (1 / (2 : ℝ) ^ varpi) * (rhoFn (d / 2 ^ varpi) / ((d / 2 ^ varpi : ℕ) : ℝ)) := by
    intro d hd
    obtain ⟨_, hcf, _, hev⟩ := Finset.mem_filter.mp hd
    have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
    have hdvd := h2v_dvd d hev
    have hmul : 2 ^ varpi * (d / 2 ^ varpi) = d := Nat.mul_div_cancel' hdvd
    have hd'0 : d / 2 ^ varpi ≠ 0 := fun h => hd0 (by rw [← hmul, h, mul_zero])
    have hrho_d : rhoFn d = rhoFn (d / 2 ^ varpi) := by
      unfold rhoFn
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨hpr, hpd, _⟩, h2p⟩
        rw [← hmul] at hpd
        have hcop2 : Nat.Coprime p (2 ^ varpi) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_primes hpr Nat.prime_two).mpr (by omega))
        exact ⟨⟨hpr, hcop2.dvd_of_dvd_mul_left hpd, hd'0⟩, h2p⟩
      · rintro ⟨⟨hpr, hpd', _⟩, h2p⟩
        exact ⟨⟨hpr, hpd'.trans (Nat.div_dvd_of_dvd hdvd), hd0⟩, h2p⟩
    have hcast : (d : ℝ) = (2 : ℝ) ^ varpi * ((d / 2 ^ varpi : ℕ) : ℝ) := by
      have : (d : ℝ) = ((2 ^ varpi * (d / 2 ^ varpi) : ℕ) : ℝ) := by rw [hmul]
      rw [this, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hrho_d, hcast]; ring
  rw [Finset.sum_congr rfl hterm_eq,
    ← Finset.sum_image (f := fun d' : ℕ => (1 / (2 : ℝ) ^ varpi) * (rhoFn d' / (d' : ℝ))) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d' _ _ =>
    mul_nonneg (by positivity) (div_nonneg (by linarith [rhoFn_ge_one d']) (Nat.cast_nonneg d')))

lemma helper_bad_and_rho_err {r' N : ℕ} {P2 : Finset ℕ} {L2 : ℝ}
    (hr'1 : 1 ≤ r') (hP2_pr : ∀ p ∈ P2, Nat.Prime p) (h2P2 : 2 ∈ P2)
    (hL2_1 : 1 ≤ L2) (hP2_sum : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ 2 * L2) :
    let validD' : ℕ → Prop := fun d' => ArithmeticFunction.cardFactors d' = r' ∧ ∀ p ∈ d'.primeFactors, p ∈ P2
    (∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')),
      rhoFn d' / (d' : ℝ)) ≤ 4 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) ∧
    (∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ)) ≤
      6 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := by
  intro validD'
  have hL2_pos : 0 < L2 := by linarith
  have h2L2_ge : 1 ≤ 2 * L2 ∨ r' = 1 := Or.inl (by linarith)
  have hpow2 : (∑ p ∈ P2, (1 : ℝ) / (p : ℝ)) ^ (r' - 1) ≤ (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP2_sum _
  have hpow_le : (2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ (2 * r') := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · have hrho_bd : ∀ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')),
        rhoFn d' / (d' : ℝ) ≤ (2 : ℝ) ^ r' * ((1 : ℝ) / (d' : ℝ)) := by
      intro d' hd'
      have hcf := (Finset.mem_filter.mp hd').2.1.1
      have h1 : rhoFn d' ≤ (2 : ℝ) ^ r' :=
        (rhoFn_le_two_pow d').trans (pow_le_pow_right₀ (by norm_num) (hcf ▸ card_primeFactors_le_cardFactors d'))
      rw [mul_one_div]; exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d')
    have hsplit_u : (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')) ⊆
        ((Finset.range (N + 1)).filter (fun d' => validD' d' ∧ ¬ Squarefree d')) ∪
        ((Finset.range (N + 1)).filter (fun d' => validD' d' ∧ 2 ∣ d')) := by
      intro d' hd'; obtain ⟨hR, hv, h1 | h2⟩ := Finset.mem_filter.mp hd'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, hv, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, hv, h2⟩)
    have hnsq : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ ¬ Squarefree d'), (1 : ℝ) / (d' : ℝ) ≤
        2 * (2 * L2) ^ (r' - 1) := by
      by_cases hr'2 : 2 ≤ r'
      · have h1 := sum_cardFactors_nonsqfree_le r' N P2 hP2_pr hr'2
        have h2L2_1 : 1 ≤ 2 * L2 := h2L2_ge.resolve_right (by omega)
        have h2 : (∑ p ∈ P2, (1 : ℝ) / (p : ℝ)) ^ (r' - 2) ≤ (2 * L2) ^ (r' - 1) :=
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP2_sum _).trans
            (pow_le_pow_right₀ h2L2_1 (by omega))
        have h3 : (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ ¬ Squarefree d') =
            (Finset.range (N + 1)).filter (fun d' => ArithmeticFunction.cardFactors d' = r' ∧
              (∀ p ∈ d'.primeFactors, p ∈ P2) ∧ ¬ Squarefree d') := by
          ext d'; simp only [Finset.mem_filter, validD', and_assoc]
        rw [h3]; linarith
      · have hr'eq1 : r' = 1 := by omega
        have hemp : (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ ¬ Squarefree d') = ∅ := by
          ext d'; simp only [Finset.mem_filter, validD', Finset.notMem_empty, iff_false]
          rintro ⟨_, ⟨hcf, _⟩, hnsq⟩
          rw [hr'eq1] at hcf
          exact hnsq (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hcf).squarefree
        rw [hemp, Finset.sum_empty]; positivity
    have hev2 : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ 2 ∣ d'), (1 : ℝ) / (d' : ℝ) ≤
        (1 / 2 : ℝ) * (2 * L2) ^ (r' - 1) := by
      have h1 := sum_cardFactors_with_factor_le r' N P2 {2} hP2_pr (Finset.singleton_subset_iff.mpr h2P2) hr'1
      simp only [Finset.sum_singleton, Nat.cast_ofNat] at h1
      have h2 : (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ 2 ∣ d') =
          (Finset.range (N + 1)).filter (fun d' => ArithmeticFunction.cardFactors d' = r' ∧
            (∀ p ∈ d'.primeFactors, p ∈ P2) ∧ ∃ p ∈ ({2} : Finset ℕ), p ∣ d') := by
        ext d'; simp only [Finset.mem_filter, validD', Finset.mem_singleton, exists_eq_left, and_assoc]
      rw [h2]
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP2_sum _) (by norm_num))
    have hsum_le := (Finset.sum_le_sum hrho_bd).trans_eq (Finset.mul_sum ..).symm
    have hsub_sum := (Finset.sum_le_sum_of_subset_of_nonneg hsplit_u (fun _ _ _ => by positivity)).trans
      (sum_union_le_nonneg (f := fun d' : ℕ => (1 : ℝ) / (d' : ℝ)) (fun _ _ => by positivity))
    calc
      ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')), rhoFn d' / (d' : ℝ)
        ≤ (2 : ℝ) ^ r' * (2 * (2 * L2) ^ (r' - 1) + (1 / 2 : ℝ) * (2 * L2) ^ (r' - 1)) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left (hsub_sum.trans (by linarith)) (by positivity))
      _ = (5 / 2 : ℝ) * ((2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1)) * L2 ^ (r' - 1) := by rw [mul_pow]; ring
      _ ≤ 4 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := by
          have : (5 / 2 : ℝ) * ((2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1)) ≤ 4 * (2 : ℝ) ^ (2 * r') := by
            nlinarith [hpow_le, show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * r') by positivity]
          exact mul_le_mul_of_nonneg_right this (by positivity)
  · have h1 := sum_rho_sub_one_le r' N P2 hP2_pr hr'1
    calc
      ∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ)
        ≤ 6 * (2 : ℝ) ^ r' * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = 6 * ((2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1)) * L2 ^ (r' - 1) := by ring
      _ ≤ 6 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := by gcongr

lemma helper_Mr_lower_from_sets {r N M : ℕ} {b : ℤ} (hvr : varpiDef b ≤ r)
    (P : ℕ → Prop) (F : Finset (Finset ℕ)) :
    let varpi := varpiDef b
    let r' := r - varpi
    let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
    F ⊆ Pall.powersetCard r' →
    (∀ A ∈ F, 2 ^ varpi * (∏ p ∈ A, p) ≤ M ∧ P (2 ^ varpi * (∏ p ∈ A, p))) →
    (1 / (2 : ℝ) ^ varpi) * ∑ A ∈ F, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      MrDef r b ((Finset.range (M + 1)).filter P) := by
  intro varpi r' Pall hF hprop
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPall_ndvd : ∀ p ∈ Pall, ¬ p ∣ b.natAbs := fun p hp h =>
    (Finset.mem_filter.mp hp).2.2.2 (Int.ofNat_dvd_left.mpr h)
  have h2v_pos : 0 < 2 ^ varpi := pow_pos (by norm_num) varpi
  have hinj : Set.InjOn (fun A : Finset ℕ => 2 ^ varpi * ∏ p ∈ A, p) (F : Set (Finset ℕ)) := by
    intro A1 hA1 A2 hA2 heq
    have hprod_eq : ∏ p ∈ A1, p = ∏ p ∈ A2, p := Nat.eq_of_mul_eq_mul_left h2v_pos heq
    have hA1pr : ∀ p ∈ A1, Nat.Prime p := fun p hp => hPall_pr p ((Finset.mem_powersetCard.mp (hF hA1)).1 hp)
    have hA2pr : ∀ p ∈ A2, Nat.Prime p := fun p hp => hPall_pr p ((Finset.mem_powersetCard.mp (hF hA2)).1 hp)
    rw [← (prod_primes_facts hA1pr).2.2.1, ← (prod_primes_facts hA2pr).2.2.1, hprod_eq]
  have hsub : F.image (fun A => 2 ^ varpi * ∏ p ∈ A, p) ⊆ (Finset.range (M + 1)).filter P := by
    intro d hd
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hle, hP⟩ := hprop A hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP⟩
  have hterm_le : ∀ A ∈ F,
      (1 / (2 : ℝ) ^ varpi) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) ≤
      (if ArithmeticFunction.cardFactors (2 ^ varpi * ∏ p ∈ A, p) = r
        then rfunDef b (2 ^ varpi * ∏ p ∈ A, p) / ((2 ^ varpi * ∏ p ∈ A, p : ℕ) : ℝ) else 0) := by
    intro A hA
    have hAS := (Finset.mem_powersetCard.mp (hF hA)).1
    have hAc := (Finset.mem_powersetCard.mp (hF hA)).2
    have hApr : ∀ p ∈ A, Nat.Prime p := fun p hp => hPall_pr p (hAS hp)
    obtain ⟨hd'_pos, _, _, hcf', hinv'⟩ := prod_primes_facts hApr
    have hcf : ArithmeticFunction.cardFactors (2 ^ varpi * ∏ p ∈ A, p) = r := by
      rw [ArithmeticFunction.cardFactors_mul h2v_pos.ne' hd'_pos.ne',
        ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two, hcf', hAc]; omega
    have hcop_prod : Nat.Coprime (∏ p ∈ A, p) b.natAbs :=
      Nat.Coprime.prod_left fun p hp => (hApr p hp).coprime_iff_not_dvd.mpr (hPall_ndvd p (hAS hp))
    have hcop : Nat.Coprime (2 ^ varpi * ∏ p ∈ A, p) b.natAbs := by
      refine Nat.Coprime.mul_left ?_ hcop_prod
      by_cases hbe : Even b
      · have hv0 : varpi = 0 := by dsimp [varpi, varpiDef]; rw [ite_eq_left hbe]
        rw [hv0, pow_zero]; exact Nat.coprime_one_left _
      · have hv1 : varpi = 1 := by dsimp [varpi, varpiDef]; rw [ite_eq_right hbe]
        rw [hv1, pow_one]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr fun ⟨u, hu⟩ =>
          hbe ⟨if 0 ≤ b then (u : ℤ) else -(u : ℤ), by split_ifs <;> omega⟩
    have hev : Even (b * ((2 ^ varpi * ∏ p ∈ A, p : ℕ) : ℤ)) := by
      by_cases hbe : Even b
      · exact hbe.mul_right _
      · have hv1 : varpi = 1 := by dsimp [varpi, varpiDef]; rw [ite_eq_right hbe]
        rw [hv1, pow_one, Nat.cast_mul, Nat.cast_ofNat]
        exact ⟨b * ((∏ p ∈ A, p : ℕ) : ℤ), by ring⟩
    rw [ite_eq_left hcf]
    unfold rfunDef
    rw [ite_eq_left ⟨hcop, hev⟩, hinv', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hrho1 : 1 ≤ rhoFn (2 ^ varpi * ∏ p ∈ A, p) := rhoFn_ge_one _
    calc
      (1 / (2 : ℝ) ^ varpi) * (1 / ((∏ p ∈ A, p : ℕ) : ℝ))
        = 1 / ((2 : ℝ) ^ varpi * ((∏ p ∈ A, p : ℕ) : ℝ)) := by ring
      _ ≤ rhoFn (2 ^ varpi * ∏ p ∈ A, p) / ((2 : ℝ) ^ varpi * ((∏ p ∈ A, p : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hrho1 (by positivity)
  calc
    (1 / (2 : ℝ) ^ varpi) * ∑ A ∈ F, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)
      = ∑ A ∈ F, (1 / (2 : ℝ) ^ varpi) * ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := Finset.mul_sum ..
    _ ≤ ∑ A ∈ F, (if ArithmeticFunction.cardFactors (2 ^ varpi * ∏ p ∈ A, p) = r
          then rfunDef b (2 ^ varpi * ∏ p ∈ A, p) / ((2 ^ varpi * ∏ p ∈ A, p : ℕ) : ℝ) else 0) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ d ∈ F.image (fun A => 2 ^ varpi * ∏ p ∈ A, p),
          (if ArithmeticFunction.cardFactors d = r then rfunDef b d / (d : ℝ) else 0) :=
        (Finset.sum_image (f := fun d : ℕ => if ArithmeticFunction.cardFactors d = r then rfunDef b d / (d : ℝ) else 0) hinj).symm
    _ ≤ MrDef r b ((Finset.range (M + 1)).filter P) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by
          split_ifs
          · exact div_nonneg (rfunDef_nonneg b d) (Nat.cast_nonneg d)
          · exact le_rfl)

lemma helper_sqfree_upper {r' N : ℕ} {Pall : Finset ℕ} (Q : Finset ℕ → Prop) :
    let P2 := insert 2 Pall
    let validD' : ℕ → Prop := fun d' => ArithmeticFunction.cardFactors d' = r' ∧ ∀ p ∈ d'.primeFactors, p ∈ P2
    ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d' ∧ Q d'.primeFactors),
      (1 : ℝ) / (d' : ℝ) ≤
    ∑ A ∈ (Pall.powersetCard r').filter Q, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
  intro P2 validD'
  let D := (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d' ∧ Q d'.primeFactors)
  have hinj : Set.InjOn Nat.primeFactors (D : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    have hs1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd1)).2.2.1
    have hs2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hd2)).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
  have hsub : D.image Nat.primeFactors ⊆ (Pall.powersetCard r').filter Q := by
    intro A hA
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨_, ⟨hcf, hpf⟩, hsq, hnd2, hQ⟩ := Finset.mem_filter.mp hd'
    have hlen : d'.primeFactors.card = r' := by
      have hnod : d'.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hsq.ne_zero).mp hsq
      rw [← hcf, ArithmeticFunction.cardFactors_apply, ← List.toFinset_card_of_nodup hnod]; rfl
    have hsubP : d'.primeFactors ⊆ Pall := fun p hp =>
      (Finset.mem_insert.mp (hpf p hp)).resolve_left (fun h => hnd2 (h ▸ Nat.dvd_of_mem_primeFactors hp))
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubP, hlen⟩, hQ⟩
  have heq_t : ∀ d' ∈ D, (1 : ℝ) / (d' : ℝ) = ∏ p ∈ d'.primeFactors, (1 : ℝ) / (p : ℝ) := by
    intro d' hd'
    have hsq := (Finset.mem_filter.mp hd').2.2.1
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  rw [Finset.sum_congr rfl heq_t, ← Finset.sum_image (f := fun A : Finset ℕ => ∏ p ∈ A, (1 : ℝ) / (p : ℝ)) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)

lemma helper_prod_elem_approx {r r' : ℕ} {C0 L2 : ℝ} (hr'1 : 1 ≤ r') (hrr' : r' ≤ r)
    (hC0 : 1 ≤ C0) (hL2_pos : 0 < L2) (hlogL2_ge10 : 10 ≤ Real.log L2)
    (hAc_log : AcConst r C0 * Real.log L2 ≤ L2)
    (S1 S2 : Finset ℕ) (a1 a2 : ℝ) (i : ℕ)
    (hS1 : ∀ p ∈ S1, Nat.Prime p) (hS2 : ∀ p ∈ S2, Nat.Prime p)
    (ha1_0 : 0 ≤ a1) (ha1_1 : a1 ≤ 1) (ha2_0 : 0 ≤ a2) (ha2_1 : a2 ≤ 1) (hir' : i ≤ r')
    (hs1 : |(∑ p ∈ S1, (1 : ℝ) / (p : ℝ)) - a1 * L2| ≤ AcConst r C0 * Real.log L2)
    (hs2 : |(∑ p ∈ S2, (1 : ℝ) / (p : ℝ)) - a2 * L2| ≤ AcConst r C0 * Real.log L2) :
    |elemSym i S1 * elemSym (r' - i) S2 -
      (Nat.choose r' i : ℝ) * a1 ^ i * a2 ^ (r' - i) * (L2 ^ r' / (r'.factorial : ℝ))| ≤
      10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
  let A_c := AcConst r C0
  have hAc0 : 0 < A_c := AcConst_pos r hC0
  have hlogL2_pos : 0 < Real.log L2 := by linarith
  have hM1 : a1 * L2 + A_c * Real.log L2 ≤ 2 * L2 := by nlinarith
  have hM2 : a2 * L2 + A_c * Real.log L2 ≤ 2 * L2 := by nlinarith
  have h2L2_1 : 1 ≤ 2 * L2 := by
    have hAc1 : (1 : ℝ) ≤ A_c := by
      have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      dsimp [A_c, AcConst]; linarith
    nlinarith
  have he1 := elemSym_approx_pow i S1 hS1 (a1 * L2) (A_c * Real.log L2) (2 * L2)
    (by positivity) (by positivity) h2L2_1 hs1 hM1
  have he2 := elemSym_approx_pow (r' - i) S2 hS2 (a2 * L2) (A_c * Real.log L2) (2 * L2)
    (by positivity) (by positivity) h2L2_1 hs2 hM2
  have hA2_le : (a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ) ≤ L2 ^ (r' - i) :=
    (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
  have hS1_le : elemSym i S1 ≤ (2 * L2) ^ i := by
    have hu : ∑ p ∈ S1, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by linarith [(abs_le.mp hs1).2]
    exact (elemSym_le_pow i S1).trans ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hu i))
  have hmain_rew : (Nat.choose r' i : ℝ) * a1 ^ i * a2 ^ (r' - i) * (L2 ^ r' / (r'.factorial : ℝ)) =
      ((a1 * L2) ^ i / (i.factorial : ℝ)) * ((a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)) := by
    rw [mul_pow, mul_pow]
    have hLsplit : L2 ^ i * L2 ^ (r' - i) = L2 ^ r' := by rw [← pow_add, Nat.add_sub_of_le hir']
    have hch := choose_div_factorial hir'
    calc
      (Nat.choose r' i : ℝ) * a1 ^ i * a2 ^ (r' - i) * (L2 ^ r' / (r'.factorial : ℝ))
        = ((Nat.choose r' i : ℝ) / (r'.factorial : ℝ)) * (a1 ^ i * a2 ^ (r' - i) * (L2 ^ i * L2 ^ (r' - i))) := by
          rw [hLsplit]; ring
      _ = ((1 / (i.factorial : ℝ)) * (1 / ((r' - i).factorial : ℝ))) *
            (a1 ^ i * a2 ^ (r' - i) * (L2 ^ i * L2 ^ (r' - i))) := by rw [hch]
      _ = _ := by ring
  rw [hmain_rew]
  have hdecomp : elemSym i S1 * elemSym (r' - i) S2 -
      ((a1 * L2) ^ i / (i.factorial : ℝ)) * ((a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)) =
      elemSym i S1 * (elemSym (r' - i) S2 - (a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)) +
      (elemSym i S1 - (a1 * L2) ^ i / (i.factorial : ℝ)) * ((a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)) := by ring
  rw [hdecomp]
  have htri := abs_add_le
    (elemSym i S1 * (elemSym (r' - i) S2 - (a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)))
    ((elemSym i S1 - (a1 * L2) ^ i / (i.factorial : ℝ)) * ((a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)))
  have hA2_nn : 0 ≤ (a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg (elemSym_nonneg i S1), abs_mul, abs_of_nonneg hA2_nn] at htri
  have hE1 : A_c * Real.log L2 + 2 ≤ (A_c + 1) * Real.log L2 := by linarith
  have ht1 : elemSym i S1 * |elemSym (r' - i) S2 - (a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)| ≤
      ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by
    by_cases hri0 : r' - i = 0
    · rw [ite_eq_left hri0] at he2
      have : elemSym i S1 * |elemSym (r' - i) S2 - (a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)| ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (elemSym_nonneg _ _) he2
      have hnn : 0 ≤ ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by positivity
      linarith
    · rw [ite_eq_right hri0] at he2
      have hmul := mul_le_mul hS1_le he2 (abs_nonneg _) (by positivity)
      have hpow_comb : (2 * L2) ^ i * (2 * L2) ^ (r' - i - 1) = (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) := by
        rw [← pow_add, show i + (r' - i - 1) = r' - 1 by omega, mul_pow]
      have h2le : (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ r' := pow_le_pow_right₀ (by norm_num) (by omega)
      have hrle : ((r' - i : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' - i ≤ r + 2 by omega)
      refine hmul.trans ?_
      calc
        (2 * L2) ^ i * (((r' - i : ℕ) : ℝ) * (2 * L2) ^ (r' - i - 1) * (A_c * Real.log L2 + 2))
          = ((r' - i : ℕ) : ℝ) * ((2 * L2) ^ i * (2 * L2) ^ (r' - i - 1)) * (A_c * Real.log L2 + 2) := by ring
        _ = ((r' - i : ℕ) : ℝ) * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1)) * (A_c * Real.log L2 + 2) := by rw [hpow_comb]
        _ ≤ ((r + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ r' * L2 ^ (r' - 1)) * ((A_c + 1) * Real.log L2) :=
            mul_le_mul (mul_le_mul hrle (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity) (by positivity))
              hE1 (by positivity) (by positivity)
        _ = ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by ring
  have ht2 : |elemSym i S1 - (a1 * L2) ^ i / (i.factorial : ℝ)| * ((a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)) ≤
      ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0] at he1
      have : |elemSym i S1 - (a1 * L2) ^ i / (i.factorial : ℝ)| * ((a2 * L2) ^ (r' - i) / ((r' - i).factorial : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg he1 (by positivity)
      have hnn : 0 ≤ ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by positivity
      linarith
    · rw [ite_eq_right hi0] at he1
      have hmul := mul_le_mul he1 hA2_le (by positivity) (by positivity)
      have hpow_comb : (2 * L2) ^ (i - 1) * L2 ^ (r' - i) = (2 : ℝ) ^ (i - 1) * L2 ^ (r' - 1) := by
        rw [mul_pow, mul_assoc, ← pow_add, show i - 1 + (r' - i) = r' - 1 by omega]
      have h2le : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ r' := pow_le_pow_right₀ (by norm_num) (by omega)
      have hrle : (i : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ r + 2 by omega)
      refine hmul.trans ?_
      calc
        (i : ℝ) * (2 * L2) ^ (i - 1) * (A_c * Real.log L2 + 2) * L2 ^ (r' - i)
          = (i : ℝ) * ((2 * L2) ^ (i - 1) * L2 ^ (r' - i)) * (A_c * Real.log L2 + 2) := by ring
        _ = (i : ℝ) * ((2 : ℝ) ^ (i - 1) * L2 ^ (r' - 1)) * (A_c * Real.log L2 + 2) := by rw [hpow_comb]
        _ ≤ ((r + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ r' * L2 ^ (r' - 1)) * ((A_c + 1) * Real.log L2) :=
            mul_le_mul (mul_le_mul hrle (mul_le_mul_of_nonneg_right h2le (by positivity)) (by positivity) (by positivity))
              hE1 (by positivity) (by positivity)
        _ = ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by ring
  have hnn : 0 ≤ ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (A_c + 1) * L2 ^ (r' - 1) * Real.log L2 := by positivity
  linarith [htri, ht1, ht2]

lemma helper_err_budget {r r' : ℕ} {σ0 C0 L2 : ℝ} (hrr' : r' ≤ r)
    (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0) (hL2_pos : 0 < L2) (hlogL2_pos : 0 < Real.log L2) :
    (10000 : ℝ) * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) *
      L2 ^ (r' - 1) * Real.log L2 ≤ KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2 / 10 := by
  have h1 : (2 : ℝ) ^ (2 * r' + 2) ≤ (2 : ℝ) ^ (3 * r + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBs0 : 0 ≤ BsigConst r σ0 := (BsigConst_pos r hσ0 hσ1).le
  have hAc0 : 0 ≤ AcConst r C0 := (AcConst_pos r hC0).le
  have hcoef : (10000 : ℝ) * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) ≤
      KConst r σ0 C0 / 10 := by
    unfold KConst
    have h3 : (10000 : ℝ) * (2 : ℝ) ^ (2 * r' + 2) ≤ (10 ^ 5 : ℝ) * (2 : ℝ) ^ (3 * r + 4) := by
      nlinarith [h1, show (0 : ℝ) ≤ (2 : ℝ) ^ (3 * r + 4) by positivity]
    have h4 : ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) ≤
        ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + BsigConst r σ0 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h5 := mul_le_mul h3 h4 (by positivity) (by positivity)
    linarith
  have hm := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hL2_pos.le (r' - 1)) hlogL2_pos.le)
  have hrw : KConst r σ0 C0 / 10 * (L2 ^ (r' - 1) * Real.log L2) =
      KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2 / 10 := by ring
  linarith

lemma helper_ineq5 {r : ℕ} {σ0 C0 x : ℝ} {b : ℤ}
    (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) :
    let L2 := Real.log (Real.log x)
    let r' := r - varpiDef b
    MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ))) ≤
      KConst r σ0 C0 * L2 ^ (r' - 1) := by
  intro L2 r'
  let L := Real.log x
  let N := ⌊x⌋₊
  let varpi := varpiDef b
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  let P2 := insert 2 Pall
  obtain ⟨hxpos, hx_e100, hx_1000, hx_sig, hL_ge, hL_1000, hL_pos,
    hL2_ge, hL2_e10, hL2_100, hL2_pos, hlogL2_10, hlogL2_pos, hlogL2_le, hAc_log, hAc_100, hlogL2_2000⟩ :=
    scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hP2_pr : ∀ p ∈ P2, Nat.Prime p := fun p hp =>
    (Finset.mem_insert.mp hp).elim (fun h => h ▸ Nat.prime_two) (fun h => (Finset.mem_filter.mp h).2.1)
  have hP2_sum : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx x (by linarith) le_rfl
    have hPall_eq : Pall.filter (fun p => p ≤ ⌊x⌋₊) = Pall := by
      ext p; simp only [Finset.mem_filter, Pall, Finset.mem_Icc, N]; tauto
    rw [hPall_eq] at h1
    have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) + ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) := by
      dsimp only [P2]
      by_cases h2m : 2 ∈ Pall
      · rw [Finset.insert_eq_of_mem h2m]; linarith
      · rw [Finset.sum_insert h2m]; norm_num
    have h3 := (abs_le.mp h1).2
    have h4 : Real.log L2 + 1611 ≤ L2 := by linarith
    linarith
  have hred := helper_Mr_reduce_le hvr hr'1 ((Finset.range (N + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ)))
    (Finset.filter_subset _ _)
  let y_big : ℝ := x ^ (σ0 / (2 * ((r' : ℝ) + 1)))
  have hy_ge100 : 100 ≤ y_big := by
    have h1 : 100 ≤ L * (σ0 / (2 * ((r' : ℝ) + 1))) := by
      have hL_ge2 : 1000 * ((r + 2 : ℕ) : ℝ) / σ0 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      have hden : 0 < 2 * ((r' : ℝ) + 1) := by positivity
      have hle_r : 2 * ((r' : ℝ) + 1) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by
        have : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r' ≤ r by omega)
        push_cast; linarith
      have h3 := (div_le_iff₀ hσ0).mp hL_ge2
      rw [← mul_div_assoc, le_div_iff₀ hden]; nlinarith
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [exp100_ge_1000]
    have h3 : Real.exp (L * (σ0 / (2 * ((r' : ℝ) + 1)))) = y_big := by
      dsimp [y_big, L]; rw [Real.rpow_def_of_pos hxpos]
    exact h2.trans ((Real.exp_le_exp.mpr h1).trans_eq h3)
  have hy_le_x : y_big ≤ x := by
    have hexp1 : σ0 / (2 * ((r' : ℝ) + 1)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hexp1
  let Qbig : Finset ℕ := P2.filter (fun p : ℕ => y_big < (p : ℝ))
  have hQbig_sub : Qbig ⊆ (Finset.Ioc ⌊y_big⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp2, hgt⟩ := Finset.mem_filter.mp hp
    have hpr := hP2_pr p hp2
    have hpN : p ≤ N := by
      rcases Finset.mem_insert.mp hp2 with rfl | hp'
      · exact Nat.le_floor (by push_cast; linarith)
      · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp').1).2
    have hfl_lt : ⌊y_big⌋₊ < p := by
      have : (⌊y_big⌋₊ : ℝ) ≤ y_big := Nat.floor_le (by linarith)
      exact_mod_cast lt_of_le_of_lt this hgt
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hfl_lt, hpN⟩, hpr⟩
  have hQbig_sum : ∑ p ∈ Qbig, (1 : ℝ) / (p : ℝ) ≤ BsigConst r σ0 := by
    have hm := (abs_le.mp (mertens_interval hy_ge100 hy_le_x)).2
    have hlog_y : Real.log y_big = (σ0 / (2 * ((r' : ℝ) + 1))) * L := by
      dsimp [y_big, L]; rw [Real.log_rpow hxpos]
    have hll_diff : Real.log L - Real.log (Real.log y_big) = Real.log (2 * ((r' : ℝ) + 1) / σ0) := by
      rw [hlog_y, Real.log_mul (by positivity) hL_pos.ne', Real.log_div hσ0.ne' (by positivity),
        Real.log_div (by positivity) hσ0.ne']; ring
    have hlog_le : Real.log (2 * ((r' : ℝ) + 1) / σ0) ≤ Real.log 2 + Real.log (((r + 1 : ℕ) : ℝ) / σ0) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      refine Real.log_le_log (by positivity) ?_
      have : (r' : ℝ) + 1 ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show r' + 1 ≤ r + 1 by omega)
      have h1 := div_le_div_of_nonneg_right (show 2 * ((r' : ℝ) + 1) ≤ 2 * ((r + 1 : ℕ) : ℝ) by linarith) hσ0.le
      linarith [show 2 * (((r + 1 : ℕ) : ℝ) / σ0) = 2 * ((r + 1 : ℕ) : ℝ) / σ0 by ring]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hQbig_sub (fun _ _ _ => by positivity)
    unfold BsigConst; dsimp [L] at hm hll_diff ⊢; linarith
  let validD' : ℕ → Prop := fun d' => ArithmeticFunction.cardFactors d' = r' ∧ ∀ p ∈ d'.primeFactors, p ∈ P2
  have hhas_big : (Finset.range (N + 1)).filter
      (fun d' : ℕ => 2 ^ varpi * d' ∈ (Finset.range (N + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ)) ∧ validD' d') ⊆
      (Finset.range (N + 1)).filter (fun d' => ArithmeticFunction.cardFactors d' = r' ∧
        (∀ p ∈ d'.primeFactors, p ∈ P2) ∧ ∃ p ∈ Qbig, p ∣ d') := by
    intro d' hd'
    obtain ⟨hd'R, hmem, hcf, hpf⟩ := Finset.mem_filter.mp hd'
    have hgt : x ^ σ0 < ((2 ^ varpi * d' : ℕ) : ℝ) := (Finset.mem_filter.mp hmem).2
    have hd'0 : d' ≠ 0 := fun h => by subst h; simp at hcf; omega
    refine Finset.mem_filter.mpr ⟨hd'R, hcf, hpf, ?_⟩
    by_contra hno; push Not at hno
    have hall_le : ∀ p ∈ d'.primeFactorsList, (p : ℝ) ≤ y_big := by
      intro p hp
      have hmem_pf : p ∈ d'.primeFactors := List.mem_toFinset.mpr hp
      by_contra hgtp; push Not at hgtp
      exact hno p (Finset.mem_filter.mpr ⟨hpf p hmem_pf, hgtp⟩) (Nat.dvd_of_mem_primeFactors hmem_pf)
    have hd'_le : (d' : ℝ) ≤ y_big ^ r' := by
      have hprod_eq : (d' : ℝ) = (d'.primeFactorsList.map (fun p : ℕ => (p : ℝ))).prod := by
        rw [← Nat.cast_list_prod]; exact_mod_cast (Nat.prod_primeFactorsList hd'0).symm
      have hlen : d'.primeFactorsList.length = r' := by rw [← ArithmeticFunction.cardFactors_apply]; exact hcf
      rw [hprod_eq]
      have hle_l_gen : ∀ l : List ℕ, (∀ p ∈ l, (p : ℝ) ≤ y_big) →
          (l.map (fun p : ℕ => (p : ℝ))).prod ≤ (List.replicate l.length y_big).prod := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a t ih =>
          intro hl
          simp only [List.map_cons, List.prod_cons, List.length_cons, List.replicate_succ]
          have hnn : 0 ≤ (t.map (fun p : ℕ => (p : ℝ))).prod :=
            List.prod_nonneg (fun u hu => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu; exact Nat.cast_nonneg p)
          exact mul_le_mul (hl a (by simp)) (ih fun p hp => hl p (by simp [hp])) hnn (by linarith)
      have hle_l := hle_l_gen d'.primeFactorsList hall_le
      simpa [hlen] using hle_l
    have h2v_le : ((2 ^ varpi : ℕ) : ℝ) ≤ 2 := by dsimp [varpi, varpiDef]; split_ifs <;> norm_num
    have hy_pow : y_big ^ r' ≤ x ^ (σ0 / 2) := by
      dsimp [y_big]; rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have hrw : σ0 / (2 * ((r' : ℝ) + 1)) * (r' : ℝ) = (σ0 / 2) * ((r' : ℝ) / ((r' : ℝ) + 1)) := by field_simp
      rw [hrw]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    have h2d'_le : ((2 ^ varpi * d' : ℕ) : ℝ) ≤ 2 * x ^ (σ0 / 2) := by
      rw [Nat.cast_mul]; exact mul_le_mul h2v_le (hd'_le.trans hy_pow) (Nat.cast_nonneg _) (by norm_num)
    have hsq : 2 * x ^ (σ0 / 2) < x ^ σ0 := by
      have hroot : (2 : ℝ) < x ^ (σ0 / 2) := by
        have h1 := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 4) hx_sig (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.rpow_mul hxpos.le, show σ0 * (1 / 2) = σ0 / 2 by ring] at h1
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have heq : x ^ (σ0 / 2) * x ^ (σ0 / 2) = x ^ σ0 := by rw [← Real.rpow_add hxpos]; ring_nf
      nlinarith [Real.rpow_pos_of_pos hxpos (σ0 / 2)]
    linarith
  have hrho_le2 : ∀ d' ∈ (Finset.range (N + 1)).filter
      (fun d' : ℕ => 2 ^ varpi * d' ∈ (Finset.range (N + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ)) ∧ validD' d'),
      rhoFn d' / (d' : ℝ) ≤ (2 : ℝ) ^ r' * ((1 : ℝ) / (d' : ℝ)) := by
    intro d' hd'
    have hcf := (Finset.mem_filter.mp hd').2.2.1
    have h1 : rhoFn d' ≤ (2 : ℝ) ^ r' :=
      (rhoFn_le_two_pow d').trans (pow_le_pow_right₀ (by norm_num) (hcf ▸ card_primeFactors_le_cardFactors d'))
    rw [mul_one_div]; exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg d')
  have hstep := (Finset.sum_le_sum hrho_le2).trans_eq (Finset.mul_sum ..).symm
  have hstep2 := (Finset.sum_le_sum_of_subset_of_nonneg hhas_big (fun _ _ _ => by positivity)).trans
    (sum_cardFactors_with_factor_le r' N P2 Qbig hP2_pr (Finset.filter_subset _ _) hr'1)
  have h1v : (1 / (2 : ℝ) ^ varpi) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hpow2 : (∑ p ∈ P2, (1 : ℝ) / (p : ℝ)) ^ (r' - 1) ≤ (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hP2_sum _
  have hBs0 : 0 ≤ BsigConst r σ0 := (BsigConst_pos r hσ0 hσ1).le
  have hAc0 : 0 ≤ AcConst r C0 := (AcConst_pos r hC0).le
  have hK_big : (2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1) * BsigConst r σ0 ≤ KConst r σ0 C0 := by
    have h1 : (2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ (3 * r + 4) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ (10 ^ 6 : ℝ) * ((r + 2 : ℕ) : ℝ) ^ 3 := by
      have : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
      linarith [one_le_pow₀ this (n := 3)]
    have h3 : BsigConst r σ0 ≤ AcConst r C0 + BsigConst r σ0 + 1 := by linarith
    have h4 : (2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1) * BsigConst r σ0 ≤
        (2 : ℝ) ^ (3 * r + 4) * (AcConst r C0 + BsigConst r σ0 + 1) :=
      mul_le_mul h1 h3 hBs0 (by positivity)
    have h5 : (2 : ℝ) ^ (3 * r + 4) * (AcConst r C0 + BsigConst r σ0 + 1) ≤
        (10 ^ 6 : ℝ) * ((r + 2 : ℕ) : ℝ) ^ 3 * ((2 : ℝ) ^ (3 * r + 4) * (AcConst r C0 + BsigConst r σ0 + 1)) :=
      le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith)) h2
    unfold KConst; linarith
  calc
    MrDef r b ((Finset.range (N + 1)).filter (fun d : ℕ => x ^ σ0 < (d : ℝ)))
      ≤ (1 / (2 : ℝ) ^ varpi) * ((2 : ℝ) ^ r' * (BsigConst r σ0 * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1)))) := by
        refine hred.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact hstep2.trans (mul_le_mul hQbig_sum hpow2 (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) hBs0)
    _ ≤ 1 * ((2 : ℝ) ^ r' * (BsigConst r σ0 * ((2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1)))) :=
        mul_le_mul_of_nonneg_right h1v (by positivity)
    _ = ((2 : ℝ) ^ r' * (2 : ℝ) ^ (r' - 1) * BsigConst r σ0) * L2 ^ (r' - 1) := by ring
    _ ≤ KConst r σ0 C0 * L2 ^ (r' - 1) := mul_le_mul_of_nonneg_right hK_big (by positivity)

lemma helper_AcConst_sum_le {r : ℕ} {C0 L2 : ℝ} (hC0 : 1 ≤ C0) (hlogL2_10 : 10 ≤ Real.log L2) :
    Real.log L2 + 1610 + (Real.log ((r + 2 : ℕ) : ℝ) + 2) + 2 * C0 * Real.log L2 ≤
      AcConst r C0 * Real.log L2 := by
  have hlogr0 : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
  have hc1 : (1612 : ℝ) ≤ 1000 * Real.log L2 := by linarith
  have hc2 : Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log ((r + 2 : ℕ) : ℝ) * Real.log L2 :=
    le_mul_of_one_le_right hlogr0 (by linarith)
  have hc3 : (2 * C0 + Real.log ((r + 2 : ℕ) : ℝ) + 1001) * Real.log L2 ≤ AcConst r C0 * Real.log L2 :=
    mul_le_mul_of_nonneg_right (by unfold AcConst; linarith) (by linarith)
  linarith

end
end KcOMS
