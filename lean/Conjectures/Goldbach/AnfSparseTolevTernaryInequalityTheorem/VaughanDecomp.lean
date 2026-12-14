import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TolevTernary.Vaughan

open scoped BigOperators
open ArithmeticFunction

noncomputable def cut (h : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ h then f k else 0, by simp [f.map_zero]⟩

@[simp] lemma cut_apply (h : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    cut h f k = if k ≤ h then f k else 0 := rfl

lemma vaughan_identity (U V : ℕ) :
    let a := cut U (moebius : ArithmeticFunction ℝ)
    let b := cut V vonMangoldt
    vonMangoldt = b + a * ArithmeticFunction.log - a * b * (zeta : ArithmeticFunction ℝ) +
      ((moebius : ArithmeticFunction ℝ) - a) * ((vonMangoldt - b) * (zeta : ArithmeticFunction ℝ)) := by
  intro a b
  have hinv : (moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  have hlog : vonMangoldt * (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log :=
    vonMangoldt_mul_zeta
  calc vonMangoldt
      = b + ((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) * (vonMangoldt - b) := by
        rw [hinv, one_mul]; abel
    _ = b + a * ArithmeticFunction.log - a * b * (zeta : ArithmeticFunction ℝ) +
        ((moebius : ArithmeticFunction ℝ) - a) * ((vonMangoldt - b) * (zeta : ArithmeticFunction ℝ)) := by
        rw [← hlog]; ring

lemma abs_moebius_le_one (n : ℕ) : |((moebius n : ℤ) : ℝ)| ≤ 1 := by
  by_cases hsq : Squarefree n
  · rw [moebius_apply_of_squarefree hsq]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, le_refl]
  · rw [moebius_eq_zero_of_not_squarefree hsq]
    simp

lemma abs_ab_le_log (U V m : ℕ) :
    |(cut U (moebius : ArithmeticFunction ℝ) * cut V vonMangoldt) m| ≤ Real.log (m : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ m.divisorsAntidiagonal, cut U (moebius : ArithmeticFunction ℝ) x.1 * cut V vonMangoldt x.2|
      ≤ ∑ x ∈ m.divisorsAntidiagonal, |cut U (moebius : ArithmeticFunction ℝ) x.1 * cut V vonMangoldt x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ m.divisorsAntidiagonal, vonMangoldt x.2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        have h1 : |cut U (moebius : ArithmeticFunction ℝ) x.1| ≤ 1 := by
          rw [cut_apply]
          split_ifs
          · exact abs_moebius_le_one x.1
          · simp
        have h2 : |cut V vonMangoldt x.2| ≤ vonMangoldt x.2 := by
          rw [cut_apply]
          split_ifs
          · exact (abs_of_nonneg vonMangoldt_nonneg).le
          · simp [vonMangoldt_nonneg]
        calc |cut U (moebius : ArithmeticFunction ℝ) x.1| * |cut V vonMangoldt x.2|
            ≤ 1 * vonMangoldt x.2 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = vonMangoldt x.2 := one_mul _
    _ = ∑ d ∈ m.divisors, vonMangoldt d := by
        rw [Nat.sum_divisorsAntidiagonal' (f := fun _ y => vonMangoldt y)]
    _ = Real.log (m : ℝ) := vonMangoldt_sum

lemma abs_tail_mul_zeta_le_log (V q : ℕ) :
    |((vonMangoldt - cut V vonMangoldt) * (zeta : ArithmeticFunction ℝ)) q| ≤ Real.log (q : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ q.divisorsAntidiagonal, (vonMangoldt - cut V vonMangoldt) x.1 * (zeta : ArithmeticFunction ℝ) x.2|
      ≤ ∑ x ∈ q.divisorsAntidiagonal, |(vonMangoldt - cut V vonMangoldt) x.1 * (zeta : ArithmeticFunction ℝ) x.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ q.divisorsAntidiagonal, vonMangoldt x.1 := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [abs_mul]
        have h2 : |(zeta : ArithmeticFunction ℝ) x.2| ≤ 1 := by
          have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2 |> fun hq =>
            right_ne_zero_of_mul (by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]; exact hq)
          simp [natCoe_apply, zeta_apply, hx2]
        have h1 : |(vonMangoldt - cut V vonMangoldt) x.1| ≤ vonMangoldt x.1 := by
          change |vonMangoldt x.1 - cut V vonMangoldt x.1| ≤ vonMangoldt x.1
          rw [cut_apply]
          split_ifs
          · simp [vonMangoldt_nonneg]
          · simp [abs_of_nonneg vonMangoldt_nonneg]
        calc |(vonMangoldt - cut V vonMangoldt) x.1| * |(zeta : ArithmeticFunction ℝ) x.2|
            ≤ vonMangoldt x.1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) vonMangoldt_nonneg
          _ = vonMangoldt x.1 := mul_one _
    _ = ∑ d ∈ q.divisors, vonMangoldt d := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun x _ => vonMangoldt x)]
    _ = Real.log (q : ℝ) := vonMangoldt_sum

lemma sum_conv_Ioc (X : ℕ) (f g : ArithmeticFunction ℝ) (φ : ℕ → ℂ) :
    ∑ n ∈ Finset.Ioc (X / 2) X, ((f * g) n : ℂ) * φ n =
      ∑ d ∈ Finset.Icc 1 X, (f d : ℂ) *
        ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), (g m : ℂ) * φ (d * m) := by
  have h1 : ∀ n ∈ Finset.Ioc (X / 2) X,
      ((f * g) n : ℂ) * φ n =
        ∑ x ∈ n.divisorsAntidiagonal, ((f x.1 : ℂ) * (g x.2 : ℂ)) * φ (x.1 * x.2) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Complex.ofReal_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]
  rw [Finset.sum_congr rfl h1]
  -- Bijection between Σ n ∈ Ioc (X/2) X, n.divisorsAntidiagonal and Σ d ∈ Icc 1 X, Ioc (X/(2*d)) (X/d)
  have hsigma :
      ∑ n ∈ Finset.Ioc (X / 2) X, ∑ x ∈ n.divisorsAntidiagonal, ((f x.1 : ℂ) * (g x.2 : ℂ)) * φ (x.1 * x.2) =
      ∑ d ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Ioc (X / (2 * d)) (X / d), ((f d : ℂ) * (g m : ℂ)) * φ (d * m) := by
    rw [← Finset.sum_sigma (Finset.Ioc (X / 2) X) Nat.divisorsAntidiagonal
        (fun p => ((f p.2.1 : ℂ) * (g p.2.2 : ℂ)) * φ (p.2.1 * p.2.2)),
      ← Finset.sum_sigma (Finset.Icc 1 X) (fun d => Finset.Ioc (X / (2 * d)) (X / d))
        (fun q => ((f q.1 : ℂ) * (g q.2 : ℂ)) * φ (q.1 * q.2))]
    refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp
      rcases hp with ⟨⟨hlo, hhi⟩, hprod, hne⟩
      have hd_pos : 0 < p.2.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (by omega : p.2.1 * p.2.2 ≠ 0))
      have hm_pos : 0 < p.2.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by omega : p.2.1 * p.2.2 ≠ 0))
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc]
      refine ⟨⟨hd_pos, ?_⟩, ?_, ?_⟩
      · calc p.2.1 = p.2.1 * 1 := (mul_one _).symm
          _ ≤ p.2.1 * p.2.2 := Nat.mul_le_mul_left _ hm_pos
          _ = p.1 := hprod
          _ ≤ X := hhi
      · dsimp only
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * p.2.1)]
        have hmul : p.2.2 * (2 * p.2.1) = 2 * (p.2.1 * p.2.2) := by ring
        rw [hmul, hprod]
        omega
      · dsimp only
        exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hprod]; exact hhi)
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
      have hfst : p₁.2.1 = p₂.2.1 := congr_arg Sigma.fst heq
      have hsnd : p₁.2.2 = p₂.2.2 := by
        have := congr_arg Sigma.snd heq
        simpa using this
      have h1' : p₁.1 = p₂.1 := by rw [← hp₁.2.1, ← hp₂.2.1, hfst, hsnd]
      exact Sigma.ext h1' (heq_of_eq (Prod.ext hfst hsnd))
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hq
      rcases hq with ⟨⟨hd1, hdX⟩, hmlo, hmhi⟩
      have hprod_le : q.1 * q.2 ≤ X := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hmhi
      have hprod_gt : X / 2 < q.1 * q.2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * q.1)] at hmlo
        have hmul : q.2 * (2 * q.1) = 2 * (q.1 * q.2) := by ring
        rw [hmul] at hmlo
        omega
      refine ⟨⟨q.1 * q.2, (q.1, q.2)⟩, ?_, rfl⟩
      rw [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal]
      exact ⟨⟨hprod_gt, hprod_le⟩, rfl, (Nat.lt_of_le_of_lt (Nat.zero_le _) hprod_gt).ne'⟩
    · intro p _; rfl
  rw [hsigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

end TolevTernary.Vaughan
