import Mathlib

/- Original component Conjectures.Goldbach.KcOmegaSatheTarget.TIMain.Conv.
Source SHA256 8818af9c3afdfc3bb71831a6cb1bfb474e6420ec16c499b47d61ffed0694b768; Git blob 90167e54cc80397039ed4762dc9ea4857ace086a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# `μ · 1_{(n, P) = 1} = μ * 1_{⟨P⟩}` and the resulting truncated-sum identities (KOTM)
-/

namespace KcSatheTarget
namespace TIM

noncomputable section

open Finset
open scoped BigOperators Classical

/-- `n` has no prime factor in `P` -/
def coP (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ∉ P

/-- indicator of `P`-factored numbers -/
def indF (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ Nat.factoredNumbers P then 1 else 0, by
    have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]⟩

/-- indicator of numbers prime to `P` -/
def indC (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ coP P n then 1 else 0, by simp⟩

lemma indF_apply (P : Finset ℕ) (n : ℕ) :
    indF P n = if n ∈ Nat.factoredNumbers P then 1 else 0 := rfl

lemma indC_apply (P : Finset ℕ) (n : ℕ) : indC P n = if n ≠ 0 ∧ coP P n then 1 else 0 := rfl

lemma indF_mult (P : Finset ℕ) : (indF P).IsMultiplicative := by
  refine ⟨by simp [indF_apply, Nat.mem_factoredNumbers_iff_primeFactors_subset], ?_⟩
  intro m n _
  simp only [indF_apply]
  by_cases hm : m = 0
  · subst hm; have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]
  by_cases hn : n = 0
  · subst hn; have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]
  have key : m * n ∈ Nat.factoredNumbers P ↔ m ∈ Nat.factoredNumbers P ∧ n ∈ Nat.factoredNumbers P := by
    simp only [Nat.mem_factoredNumbers_iff_primeFactors_subset, Nat.primeFactors_mul hm hn,
      Finset.union_subset_iff]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨⟨hm, h1⟩, ⟨hn, h2⟩⟩
    · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨mul_ne_zero hm hn, h1, h2⟩
  by_cases h1 : m ∈ Nat.factoredNumbers P <;> by_cases h2 : n ∈ Nat.factoredNumbers P <;>
    simp [key, h1, h2]

lemma indC_mult (P : Finset ℕ) : (indC P).IsMultiplicative := by
  refine ⟨by simp [indC_apply, coP], ?_⟩
  intro m n _
  simp only [indC_apply]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have key : coP P (m * n) ↔ coP P m ∧ coP P n := by
    simp only [coP, Nat.primeFactors_mul hm hn, Finset.mem_union]
    constructor
    · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
    · rintro ⟨h1, h2⟩ p (hp | hp); exacts [h1 p hp, h2 p hp]
  by_cases h1 : coP P m <;> by_cases h2 : coP P n <;> simp [key, h1, h2, hm, hn]

lemma mu_pow_succ_succ {p : ℕ} (hp : p.Prime) (i : ℕ) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) (p ^ (i + 2))) = 0 := by
  rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
  simp

lemma conv_eq (P : Finset ℕ) : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul (indC P)) =
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * indF P := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.pmul (indC_mult P)) _
    (ArithmeticFunction.isMultiplicative_moebius.intCast.mul (indF_mult P))]
  intro p k hp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius : ArithmeticFunction ℝ) x *
      indF P y), Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hp0 : p ≠ 0 := hp.ne_zero
  rcases k with _ | j
  · simp [indC_apply, indF_apply, coP, Nat.mem_factoredNumbers_iff_primeFactors_subset]
  · rw [sum_range_succ', sum_range_succ']
    rw [sum_eq_zero (fun i _ => by rw [mu_pow_succ_succ hp i, zero_mul])]
    have hd0 : p ^ (j + 1) / p ^ 0 = p ^ (j + 1) := by simp
    have hd1 : p ^ (j + 1) / p ^ (0 + 1) = p ^ j := by
      rw [zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hd0, hd1]
    have hpj : ∀ i, (p ^ i ∈ Nat.factoredNumbers P ↔ i = 0 ∨ p ∈ P) := by
      intro i
      rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
      rcases i with _ | i
      · simp
      · rw [Nat.primeFactors_prime_pow (by omega) hp]
        simp [hp0]
    have hC : coP P (p ^ (j + 1)) ↔ p ∉ P := by
      rw [coP, Nat.primeFactors_prime_pow (by omega) hp]; simp
    simp only [indF_apply, indC_apply, hpj, hC, pow_zero, ArithmeticFunction.intCoe_apply]
    simp only [zero_add, pow_one, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime_pow hp
        (show j + 1 ≠ 0 by omega)]
    by_cases hP : p ∈ P
    · simp [hP]
    · rcases j with _ | j <;> simp [hP, hp0]

/-- the pointwise identity -/
lemma mu_coP_eq (P : Finset ℕ) (n : ℕ) (hn : n ≠ 0) :
    (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) =
      ∑ b ∈ n.divisors, (if b ∈ Nat.factoredNumbers P then (ArithmeticFunction.moebius (n / b) : ℝ)
        else 0) := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (conv_eq P)
  simp only [ArithmeticFunction.pmul_apply, ArithmeticFunction.mul_apply, indC_apply,
    ArithmeticFunction.intCoe_apply] at h
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => ((ArithmeticFunction.moebius x : ℤ) : ℝ) * indF P y)] at h
  simp only [indF_apply, mul_ite, mul_one, mul_zero] at h
  rw [← h]
  by_cases hc : coP P n <;> simp [hc, hn]

/-- swapping the order in a Dirichlet-convolution truncated sum -/
lemma sum_divisors_swap (F : ℕ → ℕ → ℝ) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, ∑ b ∈ n.divisors, F b (n / b) =
      ∑ b ∈ Icc 1 Y, ∑ a ∈ Icc 1 (Y / b), F b a := by
  rw [sum_comm' (t' := Icc 1 Y) (s' := fun b => (Icc 1 Y).filter (fun n => b ∣ n))]
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_Icc] at hb
    apply sum_nbij' (fun n => n / b) (fun a => a * b)
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left _ (by omega)]
      constructor
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at h1
        · exact h
      · exact Nat.le_div_iff_mul_le (by omega) |>.2 (by rw [Nat.mul_comm]; exact h2)
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha ⊢
      refine ⟨⟨Nat.mul_pos (by omega) (by omega) |> Nat.succ_le_of_lt, ?_⟩, Dvd.intro_left a rfl⟩
      exact (Nat.le_div_iff_mul_le (by omega)).1 ha.2
    · intro n hn
      simp only [mem_filter] at hn
      exact Nat.div_mul_cancel hn.2
    · intro a _
      exact Nat.mul_div_cancel a (by omega)
    · intro n _; rfl
  · intro n b
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hd, _⟩
      have := Nat.le_of_dvd (by omega) hd
      exact ⟨⟨⟨h1, h2⟩, hd⟩, Nat.pos_of_dvd_of_pos hd (by omega), by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd⟩, hb1, hb2⟩
      exact ⟨⟨h1, h2⟩, hd, by omega⟩

end

end TIM
end KcSatheTarget

end SourcePart001

