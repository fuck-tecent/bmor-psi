import Mathlib
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.GrhProgressionError

/-!
# Rough Möbius sums `TP` and `TlP` under GRH

Combines convolution over `factoredNumbers`, Rankin's trick, hyperbola bounds for
`Σ μ(n)/n` and `Σ μ(n) log n / n`, and `core_bound`.
-/

namespace KcSatheShift
namespace TIM

noncomputable section

open Finset Filter
open scoped BigOperators Classical

/-! ## Part 1: Convolution identity over `factoredNumbers` -/

/-- `n` has no prime factor in `P`. -/
def coP (P : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ∉ P

/-- Indicator of `P`-factored numbers. -/
def indF (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ Nat.factoredNumbers P then 1 else 0, by
    have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
    simp [this]⟩

/-- Indicator of numbers prime to `P`. -/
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

/-- Pointwise Möbius convolution identity. -/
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

/-- Swapping order in a Dirichlet-convolution truncated sum. -/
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

/-! ## Part 2: Euler products over `factoredNumbers` and Rankin's trick -/

/-- `∏_{p ∈ P} (1 - p^(-τ))⁻¹`. -/
def PiP (P : Finset ℕ) (τ : ℝ) : ℝ := ∏ p ∈ P with Nat.Prime p, (1 - (p:ℝ) ^ (-τ))⁻¹

/-- `n^(-τ)` restricted to `P`-factored numbers. -/
def facW (P : Finset ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  if n ∈ Nat.factoredNumbers P then (n:ℝ) ^ (-τ) else 0

lemma facW_nonneg (P : Finset ℕ) (τ : ℝ) (n : ℕ) : 0 ≤ facW P τ n := by
  unfold facW; split_ifs <;> positivity

lemma hasSum_facW (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) : HasSum (facW P τ) (PiP P τ) := by
  set f : ℕ → ℝ := fun n => (n:ℝ) ^ (-τ) with hf
  have h1 : f 1 = 1 := by simp [hf]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n _
    simp only [hf, Nat.cast_mul]
    exact Real.mul_rpow (by positivity) (by positivity)
  have hp : ∀ {p : ℕ}, p.Prime → Summable (fun n => ‖f (p ^ n)‖) := by
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have e : (fun n => ‖f (p ^ n)‖) = fun n => ((p:ℝ) ^ (-τ)) ^ n := by
      funext n
      simp only [hf, Nat.cast_pow]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    rw [e]
    apply summable_geometric_of_lt_one (by positivity)
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  obtain ⟨_, hs⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum h1 hmul hp P
  have hv : ∀ p ∈ P.filter Nat.Prime, ∑' n : ℕ, f (p ^ n) = (1 - (p:ℝ) ^ (-τ))⁻¹ := by
    intro p hpP
    have hp := (mem_filter.mp hpP).2
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have e : (fun n => f (p ^ n)) = fun n => ((p:ℝ) ^ (-τ)) ^ n := by
      funext n
      simp only [hf, Nat.cast_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [e, tsum_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))]
  rw [prod_congr rfl hv] at hs
  have hs' := (hasSum_subtype_iff_indicator (s := Nat.factoredNumbers P) (f := f)).mp hs
  have e2 : (Nat.factoredNumbers P).indicator f = facW P τ := by
    funext n; simp only [Set.indicator_apply, facW, hf]
  rw [e2] at hs'
  exact hs'

lemma sum_facW_le (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) (s : Finset ℕ) :
    ∑ n ∈ s, facW P τ n ≤ PiP P τ :=
  sum_le_hasSum s (fun n _ => facW_nonneg P τ n) (hasSum_facW P τ hτ)

lemma PiP_nonneg (P : Finset ℕ) (τ : ℝ) (hτ : 0 < τ) : 0 ≤ PiP P τ :=
  (hasSum_facW P τ hτ).nonneg (facW_nonneg P τ)

lemma facW_one_eq (P : Finset ℕ) (n : ℕ) :
    facW P 1 n = if n ∈ Nat.factoredNumbers P then 1 / (n:ℝ) else 0 := by
  unfold facW; split_ifs
  · rw [Real.rpow_neg_one, one_div]
  · rfl

/-- Rankin: `1/n ≤ Y^(-σ) n^(σ-1)` for `n > Y`. -/
lemma rankin_term (P : Finset ℕ) (σ Y : ℝ) (hσ : 0 < σ) (hY : 0 < Y) (n : ℕ) (hn : Y < n) :
    facW P 1 n ≤ Y ^ (-σ) * facW P (1 - σ) n := by
  unfold facW
  split_ifs
  · have hn0 : (0:ℝ) < n := lt_trans hY hn
    have h1 : (n:ℝ) ^ (-(1:ℝ)) = (n:ℝ) ^ (-σ) * (n:ℝ) ^ (-(1 - σ)) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [h1]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos hY hn.le (by linarith)
  · simp

lemma rankin_sum (P : Finset ℕ) (σ Y : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (hY : 0 < Y) (s : Finset ℕ) :
    ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P 1 n ≤ Y ^ (-σ) * PiP P (1 - σ) := by
  calc ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P 1 n
      ≤ ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), Y ^ (-σ) * facW P (1 - σ) n :=
        sum_le_sum fun n hn => rankin_term P σ Y hσ hY n (mem_filter.mp hn).2
    _ = Y ^ (-σ) * ∑ n ∈ s.filter (fun n : ℕ => Y < (n:ℝ)), facW P (1 - σ) n := by rw [mul_sum]
    _ ≤ Y ^ (-σ) * PiP P (1 - σ) :=
        mul_le_mul_of_nonneg_left (sum_facW_le P (1 - σ) (by linarith) _) (by positivity)

lemma rankin_tail (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (Y : ℕ) (hY : 1 ≤ Y) :
    0 ≤ PiP P 1 - ∑ n ∈ Icc 1 Y, facW P 1 n ∧
    PiP P 1 - ∑ n ∈ Icc 1 Y, facW P 1 n ≤ (Y:ℝ) ^ (-σ) * PiP P (1 - σ) := by
  have hE := hasSum_facW P 1 one_pos
  have hfin : HasSum (fun n => if n ∈ Icc 1 Y then facW P 1 n else 0)
      (∑ n ∈ Icc 1 Y, facW P 1 n) := by
    have : HasSum (fun n : ℕ => if n ∈ Icc 1 Y then facW P 1 n else 0)
        (∑ n ∈ Icc 1 Y, if n ∈ Icc 1 Y then facW P 1 n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    rw [sum_congr rfl (fun n hn => (if_pos hn : (if n ∈ Icc 1 Y then facW P 1 n else 0) = facW P 1 n))] at this
    exact this
  have hg := hE.sub hfin
  set g : ℕ → ℝ := fun n => facW P 1 n - if n ∈ Icc 1 Y then facW P 1 n else 0 with hgdef
  have hg0 : ∀ n, 0 ≤ g n := by
    intro n; simp only [hgdef]; split_ifs
    · simp
    · simp only [sub_zero]; exact facW_nonneg P 1 n
  have hYpos : (0:ℝ) < Y := by exact_mod_cast hY
  have hgle : ∀ n, g n ≤ (Y:ℝ) ^ (-σ) * facW P (1 - σ) n := by
    intro n; simp only [hgdef]; split_ifs with hn
    · simp only [sub_self]; exact mul_nonneg (by positivity) (facW_nonneg P _ n)
    · simp only [sub_zero]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; unfold facW
        have : (0:ℕ) ∉ Nat.factoredNumbers P := fun h => Nat.ne_zero_of_mem_factoredNumbers h rfl
        simp [this]
      · have hYn : (Y:ℝ) < n := by
          have : Y < n := by
            by_contra hc; exact hn (mem_Icc.mpr ⟨hpos, by omega⟩)
          exact_mod_cast this
        exact rankin_term P σ Y hσ hYpos n hYn
  have hR := (hasSum_facW P (1 - σ) (by linarith)).mul_left ((Y:ℝ) ^ (-σ))
  exact ⟨hg.nonneg hg0, hasSum_le hgle hg hR⟩

/-! ## Part 3: Power-saving bounds for `Σ μ(n)/n` and `Σ μ(n) log n / n` -/

lemma mu_sum_bound : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
    |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ K * (X:ℝ) ^ ((7:ℝ)/8) := by
  obtain ⟨C, hC, h⟩ := GoldbachQuasiRh.q9r (Θ := (1/2:ℝ)) (eps := 1/8) (by norm_num) (by norm_num)
    GoldbachSubexp.grh_half (by norm_num)
  refine ⟨C * 2, by positivity, fun X hX => ?_⟩
  have h1 := h 1 1 X hX (1 : DirichletCharacter ℂ 1) 0
  have hq : GoldbachQuasiRh.q0a (1/2:ℝ) = 3/4 := by unfold GoldbachQuasiRh.q0a; norm_num
  rw [hq] at h1
  have hsum : (∑ n ∈ Icc 1 X, ((1 : DirichletCharacter ℂ 1) (n : ZMod 1) *
      (if n.Coprime 1 then (1:ℂ) else 0)) * ((ArithmeticFunction.moebius n : ℤ) : ℂ) *
      (n:ℂ) ^ (((0:ℝ):ℂ) * Complex.I)) =
      ((∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun n hn => ?_
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    simp [MulChar.one_apply hu]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : ((1:ℕ):ℝ) * ((1:ℕ):ℝ) * (2 + |(0:ℝ)|) = 2 := by norm_num
  rw [h2] at h1
  have h3 : (2:ℝ) ^ ((1:ℝ)/8) ≤ 2 := by
    calc (2:ℝ) ^ ((1:ℝ)/8) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : (3:ℝ)/4 + 1/8 = 7/8 := by norm_num
  rw [h4] at h1
  have hX0 : 0 ≤ (X:ℝ) ^ ((7:ℝ)/8) := by positivity
  calc _ ≤ _ := h1
    _ ≤ C * 2 * (X:ℝ) ^ ((7:ℝ)/8) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left h3 (by linarith)

lemma sum_mul_div_eq (a : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Icc 1 X, a n * ((X / n : ℕ) : ℝ) = ∑ j ∈ Icc 1 X, ∑ d ∈ j.divisors, a d := by
  have hI : Icc 1 X = Ioc 0 X := rfl
  have h1 : ∀ n, ((X / n : ℕ) : ℝ) = ∑ j ∈ (Ioc 0 X).filter (fun j => n ∣ j), (1:ℝ) := by
    intro n
    rw [sum_const, nsmul_eq_mul, mul_one, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [h1, mul_sum, mul_one, hI]
  rw [sum_comm' (t' := Ioc 0 X) (s' := fun j : ℕ => j.divisors)]
  intro n j
  simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hn0, hnX⟩, ⟨hj0, hjX⟩, hd⟩
    exact ⟨⟨hd, by omega⟩, hj0, hjX⟩
  · rintro ⟨⟨hd, hj⟩, hj0, hjX⟩
    have := Nat.le_of_dvd hj0 hd
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hj0, by omega⟩, ⟨hj0, hjX⟩, hd⟩

lemma sum_divisors_mu (j : ℕ) :
    ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℝ) = if j = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F j)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] at h
  exact h

lemma sum_mu_div_eq_one (X : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * ((X / n : ℕ) : ℝ) = 1 := by
  rw [sum_mul_div_eq]
  simp_rw [sum_divisors_mu]
  rw [sum_ite_eq' (Icc 1 X) 1 (fun _ => (1:ℝ))]
  simp [hX]

lemma sum_mulog_div_eq (X : ℕ) :
    ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * Real.log n * ((X / n : ℕ) : ℝ) =
      -∑ j ∈ Icc 1 X, ArithmeticFunction.vonMangoldt j := by
  rw [sum_mul_div_eq (fun n => (ArithmeticFunction.moebius n : ℝ) * Real.log n)]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  exact ArithmeticFunction.sum_moebius_mul_log_eq

lemma abel_ioc (a w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) :
    ∑ n ∈ Ioc u X, w n * a n = w X * ∑ n ∈ Ioc u X, a n -
      ∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n := by
  induction X, h using Nat.le_induction with
  | base => simp [Finset.Ioc_self]
  | succ X hX ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top hX, ih]
    ring

lemma telescope_Ico (w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) :
    ∑ k ∈ Ico u X, (w k - w (k+1)) = w u - w X := by
  induction X, h using Nat.le_induction with
  | base => simp
  | succ X hX ih => rw [Finset.sum_Ico_succ_top hX, ih]; ring

lemma abel_anti (a w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) (B : ℝ)
    (hB : ∀ k, u ≤ k → k ≤ X → |∑ n ∈ Ioc u k, a n| ≤ B)
    (hw : ∀ k, u ≤ k → k < X → w (k+1) ≤ w k) (hw0 : 0 ≤ w X) :
    |∑ n ∈ Ioc u X, w n * a n| ≤ w u * B := by
  rw [abel_ioc a w u X h]
  have h1 : |w X * ∑ n ∈ Ioc u X, a n| ≤ w X * B := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_left (hB X h le_rfl) hw0
  have h2 : |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| ≤
      ∑ k ∈ Ico u X, (w k - w (k+1)) * B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [mem_Ico] at hk
    rw [abs_mul, abs_of_nonpos (by linarith [hw k hk.1 hk.2])]
    have := hB k hk.1 hk.2.le
    have h0 : 0 ≤ -(w (k+1) - w k) := by linarith [hw k hk.1 hk.2]
    calc -(w (k+1) - w k) * |∑ n ∈ Ioc u k, a n| ≤ -(w (k+1) - w k) * B :=
          mul_le_mul_of_nonneg_left this h0
      _ = (w k - w (k+1)) * B := by ring
  rw [← sum_mul, telescope_Ico w u X h] at h2
  calc _ ≤ |w X * ∑ n ∈ Ioc u X, a n| + |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| :=
        abs_sub _ _
    _ ≤ w X * B + (w u - w X) * B := add_le_add h1 h2
    _ = w u * B := by ring

lemma abel_mono (a w : ℕ → ℝ) (u X : ℕ) (h : u ≤ X) (B : ℝ)
    (hB : ∀ k, u ≤ k → k ≤ X → |∑ n ∈ Ioc u k, a n| ≤ B)
    (hw : ∀ k, u ≤ k → k < X → w k ≤ w (k+1)) (hw0 : 0 ≤ w u) :
    |∑ n ∈ Ioc u X, w n * a n| ≤ 2 * w X * B := by
  rw [abel_ioc a w u X h]
  have hwX : w u ≤ w X := by
    have := telescope_Ico w u X h
    have hs : ∑ k ∈ Ico u X, (w k - w (k+1)) ≤ 0 :=
      sum_nonpos fun k hk => by rw [mem_Ico] at hk; linarith [hw k hk.1 hk.2]
    linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB u le_rfl h)
  have h1 : |w X * ∑ n ∈ Ioc u X, a n| ≤ w X * B := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (hB X h le_rfl) (by linarith)
  have h2 : |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| ≤
      ∑ k ∈ Ico u X, (w (k+1) - w k) * B := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
    rw [mem_Ico] at hk
    have h0 : 0 ≤ w (k+1) - w k := by linarith [hw k hk.1 hk.2]
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hB k hk.1 hk.2.le) h0
  have h3 : ∑ k ∈ Ico u X, (w (k+1) - w k) * B = (w X - w u) * B := by
    rw [← sum_mul]
    have := telescope_Ico w u X h
    have e : ∑ k ∈ Ico u X, (w (k+1) - w k) = -∑ k ∈ Ico u X, (w k - w (k+1)) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e, this]; ring
  rw [h3] at h2
  calc _ ≤ |w X * ∑ n ∈ Ioc u X, a n| + |∑ k ∈ Ico u X, (w (k+1) - w k) * ∑ n ∈ Ioc u k, a n| :=
        abs_sub _ _
    _ ≤ w X * B + (w X - w u) * B := add_le_add h1 h2
    _ ≤ 2 * w X * B := by nlinarith

lemma Ioc_sub (a : ℕ → ℝ) (u k : ℕ) (h : u ≤ k) :
    ∑ n ∈ Ioc u k, a n = ∑ n ∈ Icc 1 k, a n - ∑ n ∈ Icc 1 u, a n := by
  have : Icc 1 k = Icc 1 u ∪ Ioc u k := by
    ext n; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [this, sum_union (by rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega)]
  ring

lemma div_eq_card (X n : ℕ) (hn : 1 ≤ n) :
    ((X / n : ℕ) : ℝ) = ∑ k ∈ Icc 1 X, if k * n ≤ X then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have : (Icc 1 X).filter (fun k => k * n ≤ X) = Icc 1 (X / n) := by
    ext k
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le (by omega : 0 < n)]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right k (by omega)) h2⟩, h2⟩
  rw [this, Nat.card_Icc]; simp

lemma hyperbola (a : ℕ → ℝ) (X u : ℕ) (hu : 1 ≤ u) (huX : u ≤ X) (B amax : ℝ)
    (hB : ∀ t, t ≤ X → |∑ n ∈ Icc 1 t, a n| ≤ B) (ha : ∀ n, 1 ≤ n → n ≤ X → |a n| ≤ amax) :
    |(X:ℝ) * ∑ n ∈ Icc 1 X, a n / n - ∑ n ∈ Icc 1 X, a n * ((X / n : ℕ) : ℝ)| ≤
      u * amax + 4 * B * X / u := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hu0 : (0:ℝ) < u := by exact_mod_cast hu
  have hsplit : ∀ f : ℕ → ℝ, ∑ n ∈ Icc 1 X, f n = ∑ n ∈ Icc 1 u, f n + ∑ n ∈ Ioc u X, f n := by
    intro f; rw [Ioc_sub f u X huX]; ring
  have hiii : |∑ n ∈ Ioc u X, a n / n| ≤ 2 * B / u := by
    have := abel_anti a (fun n => 1 / (n:ℝ)) u X huX (2 * B)
      (fun k hk hkX => by
        rw [Ioc_sub a u k hk]
        calc _ ≤ |∑ n ∈ Icc 1 k, a n| + |∑ n ∈ Icc 1 u, a n| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB k hkX) (hB u huX)
          _ = 2 * B := by ring)
      (fun k hk _ => by
        have : (1:ℝ) ≤ k := by exact_mod_cast le_trans hu hk
        apply one_div_le_one_div_of_le (by linarith); push_cast; linarith)
      (by positivity)
    calc |∑ n ∈ Ioc u X, a n / n| = |∑ n ∈ Ioc u X, 1 / (n:ℝ) * a n| := by
          congr 1; exact sum_congr rfl fun n _ => by ring
      _ ≤ 1 / u * (2 * B) := this
      _ = 2 * B / u := by ring
  have hii : |(X:ℝ) * ∑ n ∈ Icc 1 u, a n / n - ∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ)| ≤
      u * amax := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Icc 1 u, |(X:ℝ) * (a n / n) - a n * ((X / n : ℕ) : ℝ)|
        ≤ ∑ n ∈ Icc 1 u, amax := sum_le_sum fun n hn => by
          rw [mem_Icc] at hn
          have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have e : (X:ℝ) * (a n / n) - a n * ((X / n : ℕ) : ℝ) =
              a n * ((X:ℝ) / n - ((X / n : ℕ) : ℝ)) := by ring
          have f1 : ((X / n : ℕ) : ℝ) ≤ (X:ℝ) / n := Nat.cast_div_le
          have f2 : (X:ℝ) / n - ((X / n : ℕ) : ℝ) < 1 := by
            have := Nat.lt_div_mul_add (a := X) (by omega : 0 < n)
            rw [sub_lt_iff_lt_add, div_lt_iff₀ hn0]
            have : (X:ℝ) < ((X / n : ℕ):ℝ) * n + n := by exact_mod_cast this
            nlinarith
          rw [e, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (X:ℝ) / n - ((X / n : ℕ) : ℝ) by linarith)]
          have := ha n hn.1 (le_trans hn.2 huX)
          calc |a n| * ((X:ℝ) / n - ((X / n : ℕ) : ℝ)) ≤ |a n| * 1 :=
                mul_le_mul_of_nonneg_left f2.le (abs_nonneg _)
            _ ≤ amax := by linarith
      _ = u * amax := by rw [sum_const, Nat.card_Icc]; simp
  have hi : |∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ)| ≤ 2 * B * X / u := by
    have e : ∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ) =
        ∑ k ∈ Icc 1 X, ∑ n ∈ Ioc u (X / k), a n := by
      have e1 : ∀ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ) =
          ∑ k ∈ Icc 1 X, if k * n ≤ X then a n else 0 := by
        intro n hn
        rw [mem_Ioc] at hn
        rw [div_eq_card X n (by omega), mul_sum]
        exact sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [sum_congr rfl e1, sum_comm]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le (by omega : 0 < k)]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith [Nat.mul_comm k n]⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, by linarith [Nat.mul_comm k n]⟩
        exact le_trans (Nat.le_mul_of_pos_right n (by omega)) h3
    rw [e]
    have hk : ∀ k ∈ Icc 1 X, |∑ n ∈ Ioc u (X / k), a n| ≤
        if k * (u+1) ≤ X then 2 * B else 0 := by
      intro k hk
      rw [mem_Icc] at hk
      split_ifs with hc
      · have hle : u ≤ X / k := by
          rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
        rw [Ioc_sub a u _ hle]
        calc _ ≤ |∑ n ∈ Icc 1 (X / k), a n| + |∑ n ∈ Icc 1 u, a n| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB _ (Nat.div_le_self _ _)) (hB u huX)
          _ = 2 * B := by ring
      · have : X / k < u + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; have hc' := not_le.mp hc; linarith [Nat.mul_comm k (u+1)]
        rw [Finset.Ioc_eq_empty (by omega)]; simp
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hk).trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard : (((Icc 1 X).filter (fun k => k * (u+1) ≤ X)).card : ℝ) ≤ X / u := by
      have hsub : (Icc 1 X).filter (fun k => k * (u+1) ≤ X) ⊆ Icc 1 (X / (u+1)) := by
        intro k hk
        simp only [mem_filter, mem_Icc] at hk ⊢
        exact ⟨hk.1.1, (Nat.le_div_iff_mul_le (by omega)).2 hk.2⟩
      have h1 := card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      have h2 : ((X / (u+1) : ℕ) : ℝ) ≤ (X:ℝ) / (u+1:ℕ) := Nat.cast_div_le
      have h3 : (X:ℝ) / (u+1:ℕ) ≤ X / u := by
        apply div_le_div_of_nonneg_left (by positivity) hu0; push_cast; linarith
      calc _ ≤ ((X / (u+1) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ _ := h2.trans h3
    calc _ ≤ ((X:ℝ) / u) * (2 * B) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * B * X / u := by ring
  rw [hsplit (fun n => a n / n), hsplit (fun n => a n * ((X / n : ℕ) : ℝ))]
  have e : (X:ℝ) * (∑ n ∈ Icc 1 u, a n / n + ∑ n ∈ Ioc u X, a n / n) -
      (∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ) + ∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ)) =
      ((X:ℝ) * ∑ n ∈ Icc 1 u, a n / n - ∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ)) +
      (X:ℝ) * ∑ n ∈ Ioc u X, a n / n - ∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ) := by ring
  rw [e]
  have hX0 : (0:ℝ) ≤ X := by positivity
  have hm : |(X:ℝ) * ∑ n ∈ Ioc u X, a n / n| ≤ 2 * B * X / u := by
    rw [abs_mul, abs_of_nonneg hX0]
    calc (X:ℝ) * |∑ n ∈ Ioc u X, a n / n| ≤ X * (2 * B / u) := mul_le_mul_of_nonneg_left hiii hX0
      _ = 2 * B * X / u := by ring
  calc _ ≤ |((X:ℝ) * ∑ n ∈ Icc 1 u, a n / n - ∑ n ∈ Icc 1 u, a n * ((X / n : ℕ) : ℝ)) +
        (X:ℝ) * ∑ n ∈ Ioc u X, a n / n| + |∑ n ∈ Ioc u X, a n * ((X / n : ℕ) : ℝ)| := abs_sub _ _
    _ ≤ (u * amax + 2 * B * X / u) + 2 * B * X / u := add_le_add ((abs_add_le _ _).trans (add_le_add hii hm)) hi
    _ = u * amax + 4 * B * X / u := by ring

lemma floor_bounds (y : ℝ) (hy : 1 ≤ y) : 1 ≤ ⌊y⌋₊ ∧ (⌊y⌋₊ : ℝ) ≤ y ∧ y ≤ 2 * (⌊y⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have h2 := Nat.floor_le (by linarith : (0:ℝ) ≤ y)
  have h3 := Nat.lt_floor_add_one y
  have h4 : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h1
  exact ⟨h1, h2, by linarith⟩

lemma psi_icc (X : ℕ) : ∑ k ∈ Finset.range (X + 1) with k % 1 = 0 % 1,
    ArithmeticFunction.vonMangoldt k = ∑ k ∈ Icc 1 X, ArithmeticFunction.vonMangoldt k := by
  have h1 : (Finset.range (X + 1)).filter (fun k => k % 1 = 0 % 1) = Finset.range (X+1) := by
    ext k; simp [Nat.mod_one]
  have h2 : Icc 1 X = (Finset.range (X+1)).erase 0 := by
    ext k; simp only [mem_Icc, mem_erase, mem_range]; omega
  rw [h1, h2, sum_erase _ (by simp)]

set_option maxRecDepth 8000 in
theorem mob_bound : ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
    |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) / n| ≤ K * (X:ℝ) ^ (-(1:ℝ)/40) ∧
    |∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n + 1| ≤
      K * (X:ℝ) ^ (-(1:ℝ)/40) := by
  obtain ⟨K, hK, hmu⟩ := mu_sum_bound
  obtain ⟨Cp, hCp, hpsi⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨100 + 2000 * K + 7000 * Cp, by positivity, fun X hX => ?_⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (X:ℝ) := ⟨_, rfl⟩
  rw [← hxdef]
  have hx1 : (1:ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hX
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = x ^ ((1:ℝ)/80) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hrdef]; exact Real.one_le_rpow hx1 (by norm_num)
  have hpow : ∀ k : ℕ, x ^ ((k:ℝ)/80) = r ^ k := by
    intro k
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hxr : x = r ^ 80 := by
    rw [← hpow 80]; norm_num
  have hneg : x ^ (-(1:ℝ)/40) = 1 / r ^ 2 := by
    rw [show (-(1:ℝ)/40) = -((2:ℕ):ℝ)/80 by norm_num, neg_div, Real.rpow_neg (by linarith), hpow 2]
    ring
  have h78 : x ^ ((7:ℝ)/8) = r ^ 70 := by rw [← hpow 70]; norm_num
  have hlogx : Real.log x ≤ 80 * r := by
    have : Real.log x = 80 * Real.log r := by
      rw [hxr, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < r)
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [hneg]
  have hBmu : ∀ t, t ≤ X → |∑ n ∈ Icc 1 t, (ArithmeticFunction.moebius n : ℝ)| ≤ K * r ^ 70 := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; simp; positivity
    · refine (hmu t hpos).trans ?_
      rw [← h78]
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Real.rpow_le_rpow (by positivity) (by rw [hxdef]; exact_mod_cast ht) (by norm_num)
  have hBlog : ∀ t, t ≤ X → |∑ n ∈ Icc 1 t, (ArithmeticFunction.moebius n : ℝ) * Real.log n| ≤
      160 * K * r ^ 71 := by
    intro t ht
    have := abel_mono (fun n => (ArithmeticFunction.moebius n : ℝ)) (fun n => Real.log n) 0 t
      (Nat.zero_le _) (K * r ^ 70) (fun k _ hk => hBmu k (le_trans hk ht))
      (fun k _ _ => by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0; simp
        · apply Real.log_le_log (by exact_mod_cast hpos); push_cast; linarith)
      (by simp)
    have e : ∑ n ∈ Icc 1 t, (ArithmeticFunction.moebius n : ℝ) * Real.log n =
        ∑ n ∈ Ioc 0 t, Real.log n * (ArithmeticFunction.moebius n : ℝ) :=
      sum_congr rfl fun _ _ => by ring
    rw [e]
    refine this.trans ?_
    have hlt : Real.log t ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0; simp; exact hlog0
      · exact Real.log_le_log (by exact_mod_cast hpos) (by rw [hxdef]; exact_mod_cast ht)
    have : 2 * Real.log t * (K * r ^ 70) ≤ 2 * (80 * r) * (K * r ^ 70) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    refine this.trans (le_of_eq (by ring))
  obtain ⟨hu1, hux, hu2⟩ := floor_bounds (r ^ 75) (one_le_pow₀ hr1)
  obtain ⟨u, hudef⟩ : ∃ u : ℕ, u = ⌊r ^ 75⌋₊ := ⟨_, rfl⟩
  rw [← hudef] at hu1 hux hu2
  have huX : u ≤ X := by
    have : (u:ℝ) ≤ X := by
      calc (u:ℝ) ≤ r ^ 75 := hux
        _ ≤ r ^ 80 := pow_le_pow_right₀ hr1 (by norm_num)
        _ = X := by rw [← hxr]; exact hxdef
    exact_mod_cast this
  have hu0 : (0:ℝ) < u := by exact_mod_cast hu1
  have hr0 : (0:ℝ) < r := by linarith
  have hr78 : 0 < r ^ 78 := by positivity
  have h75 : r ^ 75 ≤ r ^ 78 := pow_le_pow_right₀ hr1 (by norm_num)
  have h1_78 : 1 ≤ r ^ 78 := one_le_pow₀ hr1
  have hsplit80 : r ^ 80 = r ^ 2 * r ^ 78 := by ring
  set Kt : ℝ := 100 + 2000 * K + 7000 * Cp with hKt
  have hfin : ∀ (E c : ℝ), |E| * x ≤ c * r ^ 78 → c ≤ Kt → |E| ≤ Kt * (1 / r ^ 2) := by
    intro E c hE hc
    rw [hxr, hsplit80, ← mul_assoc] at hE
    have h1 : |E| * r ^ 2 ≤ c := le_of_mul_le_mul_right hE hr78
    have hr2 : 0 < r ^ 2 := by positivity
    calc |E| = |E| * r ^ 2 * (1 / r ^ 2) := by field_simp
      _ ≤ Kt * (1 / r ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  constructor
  · have hh := hyperbola (fun n => (ArithmeticFunction.moebius n : ℝ)) X u hu1 huX (K * r ^ 70) 1
      hBmu (fun n _ _ => by
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        exact_mod_cast this)
    rw [sum_mu_div_eq_one X hX, ← hxdef] at hh
    set M := ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) / n
    have e1 : 4 * (K * r ^ 70) * x / u ≤ 8 * K * r ^ 75 := by
      rw [div_le_iff₀ hu0, hxr]
      calc 4 * (K * r ^ 70) * r ^ 80 = 4 * K * r ^ 75 * r ^ 75 := by ring
        _ ≤ 4 * K * r ^ 75 * (2 * u) := mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = 8 * K * r ^ 75 * u := by ring
    have hb : |x * M - 1| ≤ (1 + 8 * K) * r ^ 75 := by
      calc _ ≤ _ := hh
        _ ≤ r ^ 75 + 8 * K * r ^ 75 := add_le_add (by rw [mul_one]; exact hux) e1
        _ = (1 + 8 * K) * r ^ 75 := by ring
    have hxM : |M| * x ≤ (2 + 8 * K) * r ^ 78 := by
      have h := abs_add_le (x * M - 1) 1
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ x), abs_one] at h
      have : (1 + 8 * K) * r ^ 75 ≤ (1 + 8 * K) * r ^ 78 :=
        mul_le_mul_of_nonneg_left h75 (by linarith)
      linarith
    exact hfin M (2 + 8 * K) hxM (by rw [hKt]; linarith)
  · have hh := hyperbola (fun n => (ArithmeticFunction.moebius n : ℝ) * Real.log n) X u hu1 huX
      (160 * K * r ^ 71) (80 * r) hBlog (fun n hn hnX => by
        rw [abs_mul]
        have h1 := ArithmeticFunction.abs_moebius_le_one (n := n)
        have h1' : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by exact_mod_cast h1
        have h2 : Real.log n ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast hn) (by rw [hxdef]; exact_mod_cast hnX)
        have h3 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
        rw [abs_of_nonneg h3]
        calc |(ArithmeticFunction.moebius n : ℝ)| * Real.log n ≤ 1 * Real.log n :=
              mul_le_mul_of_nonneg_right h1' h3
          _ ≤ 80 * r := by linarith)
    rw [sum_mulog_div_eq X, ← hxdef] at hh
    set Ml := ∑ n ∈ Icc 1 X, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n
    set ps := ∑ j ∈ Icc 1 X, ArithmeticFunction.vonMangoldt j
    have e1 : 4 * (160 * K * r ^ 71) * x / u ≤ 1280 * K * r ^ 76 := by
      rw [div_le_iff₀ hu0, hxr]
      calc 4 * (160 * K * r ^ 71) * r ^ 80 = 640 * K * r ^ 76 * r ^ 75 := by ring
        _ ≤ 640 * K * r ^ 76 * (2 * u) := mul_le_mul_of_nonneg_left hu2 (by positivity)
        _ = 1280 * K * r ^ 76 * u := by ring
    have e2 : (u:ℝ) * (80 * r) ≤ 80 * r ^ 76 := by
      calc (u:ℝ) * (80 * r) ≤ r ^ 75 * (80 * r) := mul_le_mul_of_nonneg_right hux (by positivity)
        _ = 80 * r ^ 76 := by ring
    have hb : |x * Ml + ps| ≤ (80 + 1280 * K) * r ^ 76 := by
      rw [sub_neg_eq_add] at hh
      calc _ ≤ _ := hh
        _ ≤ 80 * r ^ 76 + 1280 * K * r ^ 76 := add_le_add e2 e1
        _ = (80 + 1280 * K) * r ^ 76 := by ring
    have hps : |ps - x| ≤ (6561 * Cp + 1) * r ^ 42 := by
      rcases Nat.lt_or_ge X 2 with hX2 | hX2
      · have hX1 : X = 1 := by omega
        have hps0 : ps = 0 := by
          simp only [ps, hX1]; simp
        have hx1' : x = 1 := by rw [hxdef, hX1]; simp
        rw [hps0, hx1']
        have : (1:ℝ) ≤ r ^ 42 := one_le_pow₀ hr1
        norm_num
        nlinarith [mul_pos hCp (by positivity : (0:ℝ) < r ^ 42)]
      · have := hpsi 1 0 X one_pos (Nat.coprime_one_right 0) hX2
        rw [psi_icc] at this
        simp only [Nat.totient_one, Nat.cast_one, div_one] at this
        rw [← hxdef] at this
        refine this.trans ?_
        have hsq : Real.sqrt x = r ^ 40 := by
          rw [hxr, show r ^ 80 = (r ^ 40) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have hl2 : Real.log (2 * 1 * x) ≤ 81 * r := by
          have : Real.log (2 * 1 * x) = Real.log 2 + Real.log x := by
            rw [mul_one, Real.log_mul (by norm_num) (by linarith)]
          rw [this]
          have := Real.log_two_lt_d9
          linarith
        have hl0 : 0 ≤ Real.log (2 * 1 * x) := Real.log_nonneg (by linarith)
        rw [hsq]
        have : Real.log (2 * 1 * x) ^ 2 ≤ (81 * r) ^ 2 := pow_le_pow_left₀ hl0 hl2 2
        calc Cp * r ^ 40 * Real.log (2 * 1 * x) ^ 2 ≤ Cp * r ^ 40 * (81 * r) ^ 2 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ (6561 * Cp + 1) * r ^ 42 := by nlinarith [(by positivity : (0:ℝ) < r ^ 42)]
    have hsum : |Ml + 1| * x ≤ (81 + 1280 * K + 6561 * Cp) * r ^ 78 := by
      have e : x * (Ml + 1) = (x * Ml + ps) - (ps - x) := by ring
      have h76 : r ^ 76 ≤ r ^ 78 := pow_le_pow_right₀ hr1 (by norm_num)
      have h42 : r ^ 42 ≤ r ^ 78 := pow_le_pow_right₀ hr1 (by norm_num)
      have h := abs_sub (x * Ml + ps) (ps - x)
      rw [← e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ x)] at h
      have a1 : (80 + 1280 * K) * r ^ 76 ≤ (80 + 1280 * K) * r ^ 78 :=
        mul_le_mul_of_nonneg_left h76 (by positivity)
      have a2 : (6561 * Cp + 1) * r ^ 42 ≤ (6561 * Cp + 1) * r ^ 78 :=
        mul_le_mul_of_nonneg_left h42 (by positivity)
      linarith
    exact hfin (Ml + 1) _ hsum (by rw [hKt]; linarith)

/-! ## Part 4: Rough Möbius sums `TP` and `TlP` (`core_bound`) -/

/-- `M(Y) = Σ_{n ≤ Y} μ(n)/n`. -/
def Mf (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, (ArithmeticFunction.moebius n : ℝ) / n

/-- `M_log(Y) = Σ_{n ≤ Y} μ(n) log n / n`. -/
def Mlf (Y : ℕ) : ℝ := ∑ n ∈ Icc 1 Y, (ArithmeticFunction.moebius n : ℝ) * Real.log n / n

/-- `T_P(Y) = Σ_{n ≤ Y, (n,P)=1} μ(n)/n`. -/
def TP (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) / n

/-- `T^log_P(Y) = Σ_{n ≤ Y, (n,P)=1} μ(n) log n / n`. -/
def TlP (P : Finset ℕ) (Y : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * Real.log n / n

lemma conv_sum (P : Finset ℕ) (Y : ℕ) (w : ℕ → ℝ) :
    ∑ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * w n =
      ∑ b ∈ Icc 1 Y, ∑ a ∈ Icc 1 (Y / b),
        (if b ∈ Nat.factoredNumbers P then (ArithmeticFunction.moebius a : ℝ) else 0) * w (b * a) := by
  have h1 : ∀ n ∈ Icc 1 Y, (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * w n =
      ∑ b ∈ n.divisors, (if b ∈ Nat.factoredNumbers P then
        (ArithmeticFunction.moebius (n / b) : ℝ) else 0) * w (b * (n / b)) := by
    intro n hn
    rw [mem_Icc] at hn
    rw [mu_coP_eq P n (by omega), sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)]
  rw [sum_congr rfl h1]
  exact sum_divisors_swap (fun b a => (if b ∈ Nat.factoredNumbers P then
    (ArithmeticFunction.moebius a : ℝ) else 0) * w (b * a)) Y

lemma TP_eq (P : Finset ℕ) (Y : ℕ) :
    TP P Y = ∑ b ∈ Icc 1 Y, facW P 1 b * Mf (Y / b) := by
  have h := conv_sum P Y (fun n => 1 / (n:ℝ))
  have e : TP P Y = ∑ n ∈ Icc 1 Y,
      (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * (1 / (n:ℝ)) :=
    sum_congr rfl fun n _ => by ring
  rw [e, h]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Icc] at hb
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [facW_one_eq, Mf]
  split_ifs
  · rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    push_cast
    field_simp
  · simp

lemma TlP_eq (P : Finset ℕ) (Y : ℕ) :
    TlP P Y = ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) := by
  have h := conv_sum P Y (fun n => Real.log n / (n:ℝ))
  have e : TlP P Y = ∑ n ∈ Icc 1 Y,
      (if coP P n then (ArithmeticFunction.moebius n : ℝ) else 0) * (Real.log n / (n:ℝ)) :=
    sum_congr rfl fun n _ => by ring
  rw [e, h]
  refine sum_congr rfl fun b hb => ?_
  rw [mem_Icc] at hb
  have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [facW_one_eq, Mf, Mlf]
  split_ifs
  · rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    push_cast
    rw [Real.log_mul hb0 ha0]
    field_simp
    ring
  · simp

lemma split_bound (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) (Y V : ℕ) (hV : 1 ≤ V)
    (g : ℕ → ℝ) (A B : ℝ) (hA : ∀ b, 1 ≤ b → b ≤ V → |g b| ≤ A) (hB : ∀ b, 1 ≤ b → b ≤ Y → |g b| ≤ B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) :
    |∑ b ∈ Icc 1 Y, facW P 1 b * g b| ≤ A * PiP P 1 + B * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  rw [← sum_filter_add_sum_filter_not (Icc 1 Y) (fun b : ℕ => (V:ℝ) < b)]
  have h1 : |∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b * g b| ≤
      B * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b * B :=
          sum_le_sum fun b hb => by
            have hb' := mem_Icc.mp (mem_filter.mp hb).1
            rw [abs_mul, abs_of_nonneg (facW_nonneg P 1 b)]
            exact mul_le_mul_of_nonneg_left (hB b hb'.1 hb'.2) (facW_nonneg P 1 b)
      _ = B * ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => (V:ℝ) < b), facW P 1 b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rankin_sum P σ V hσ hσ1 hV0 _) hB0
  have h2 : |∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b * g b| ≤
      A * PiP P 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b * A :=
          sum_le_sum fun b hb => by
            have hb' := mem_Icc.mp (mem_filter.mp hb).1
            have hbV : b ≤ V := by
              have := (mem_filter.mp hb).2; push Not at this; exact_mod_cast this
            rw [abs_mul, abs_of_nonneg (facW_nonneg P 1 b)]
            exact mul_le_mul_of_nonneg_left (hA b hb'.1 hbV) (facW_nonneg P 1 b)
      _ = A * ∑ b ∈ (Icc 1 Y).filter (fun b : ℕ => ¬ (V:ℝ) < b), facW P 1 b := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_facW_le P 1 one_pos _) hA0
  exact (abs_add_le _ _).trans (by linarith)

lemma PiP_one_le (P : Finset ℕ) (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ < 1) :
    PiP P 1 ≤ PiP P (1 - σ) := by
  refine hasSum_le (fun n => ?_) (hasSum_facW P 1 one_pos) (hasSum_facW P (1 - σ) (by linarith))
  unfold facW
  split_ifs with h
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers h)
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  · rfl

/-- Core estimate for the rough Möbius sums. -/
theorem core_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ (P : Finset ℕ) (σ : ℝ), 0 < σ → σ < 1 →
    ∀ (Y V : ℕ), 1 ≤ V → V * V ≤ Y →
      |TP P Y| ≤ K * ((V:ℝ) ^ (-(1:ℝ)/40) + (V:ℝ) ^ (-σ)) * PiP P (1 - σ) ∧
      |TlP P Y + PiP P 1| ≤
        K * (1 + Real.log Y) * ((V:ℝ) ^ (-(1:ℝ)/40) + (V:ℝ) ^ (-σ)) * PiP P (1 - σ) := by
  obtain ⟨K0, hK0, hmob⟩ := mob_bound
  refine ⟨K0 + 1, by linarith, fun P σ hσ hσ1 Y V hV hVY => ?_⟩
  have hY : 1 ≤ Y := le_trans (Nat.mul_le_mul hV hV) hVY
  have hV0 : (0:ℝ) < V := by exact_mod_cast hV
  have hPi0 := PiP_nonneg P (1 - σ) (by linarith)
  have hPi1 := PiP_one_le P σ hσ hσ1
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast hY)
  set c : ℝ := -(1:ℝ)/40
  have hq : ∀ b, 1 ≤ b → b ≤ Y → 1 ≤ Y / b := fun b hb hbY =>
    (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hqV : ∀ b, 1 ≤ b → b ≤ V → V ≤ Y / b := fun b hb hbV =>
    (Nat.le_div_iff_mul_le (by omega)).2 (le_trans (Nat.mul_le_mul_left V hbV) hVY)
  have hpowV : ∀ b, 1 ≤ b → b ≤ V → ((Y / b : ℕ) : ℝ) ^ c ≤ (V:ℝ) ^ c := fun b hb hbV =>
    Real.rpow_le_rpow_of_nonpos hV0 (by exact_mod_cast hqV b hb hbV) (by norm_num [c])
  have hpow1 : ∀ b, 1 ≤ b → b ≤ Y → ((Y / b : ℕ) : ℝ) ^ c ≤ 1 := fun b hb hbY =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq b hb hbY) (by norm_num [c])
  have hVc : 0 ≤ (V:ℝ) ^ c := by positivity
  have hVs : 0 ≤ (V:ℝ) ^ (-σ) := by positivity
  have hVc1 : (V:ℝ) ^ c ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hV) (by norm_num [c])
  constructor
  · rw [TP_eq]
    have := split_bound P σ hσ hσ1 Y V hV (fun b => Mf (Y / b)) (K0 * (V:ℝ) ^ c) K0
      (fun b hb hbV => ((hmob _ (hq b hb (le_trans hbV (le_trans (Nat.le_mul_self V) hVY)))).1).trans
        (mul_le_mul_of_nonneg_left (hpowV b hb hbV) hK0.le))
      (fun b hb hbY => ((hmob _ (hq b hb hbY)).1).trans
        (by have := hpow1 b hb hbY; nlinarith))
      (by positivity) hK0.le
    refine this.trans ?_
    have e1 : K0 * (V:ℝ) ^ c * PiP P 1 ≤ (K0 + 1) * (V:ℝ) ^ c * PiP P (1 - σ) := by
      have := mul_le_mul_of_nonneg_left hPi1 (by positivity : 0 ≤ K0 * (V:ℝ) ^ c)
      nlinarith [mul_nonneg hVc hPi0]
    have e2 : K0 * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) ≤ (K0 + 1) * (V:ℝ) ^ (-σ) * PiP P (1 - σ) := by
      nlinarith [mul_nonneg hVs hPi0]
    nlinarith
  · rw [TlP_eq]
    have hYsum := rankin_tail P σ hσ hσ1 Y hY
    have hsplit : ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) + PiP P 1 =
        ∑ b ∈ Icc 1 Y, facW P 1 b * ((Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)) +
          (PiP P 1 - ∑ b ∈ Icc 1 Y, facW P 1 b) := by
      have : ∑ b ∈ Icc 1 Y, facW P 1 b * ((Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)) =
          ∑ b ∈ Icc 1 Y, facW P 1 b * (Mlf (Y / b) + Real.log b * Mf (Y / b)) +
            ∑ b ∈ Icc 1 Y, facW P 1 b := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [this]; ring
    rw [hsplit]
    have hlogb : ∀ b, 1 ≤ b → b ≤ Y → 0 ≤ Real.log b ∧ Real.log b ≤ Real.log Y := fun b hb hbY =>
      ⟨Real.log_nonneg (by exact_mod_cast hb),
        Real.log_le_log (by exact_mod_cast hb) (by exact_mod_cast hbY)⟩
    have hg : ∀ b, 1 ≤ b → b ≤ Y → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        |Mf (Y / b)| ≤ K0 * u → |Mlf (Y / b) + 1| ≤ K0 * u →
        |(Mlf (Y / b) + 1) + Real.log b * Mf (Y / b)| ≤ K0 * (1 + Real.log Y) * u := by
      intro b hb hbY u _ _ h1 h2
      obtain ⟨l0, l1⟩ := hlogb b hb hbY
      calc _ ≤ |Mlf (Y / b) + 1| + |Real.log b * Mf (Y / b)| := abs_add_le _ _
        _ ≤ K0 * u + Real.log Y * (K0 * u) := by
            rw [abs_mul, abs_of_nonneg l0]
            exact add_le_add h2 (mul_le_mul l1 h1 (abs_nonneg _) hlogY)
        _ = K0 * (1 + Real.log Y) * u := by ring
    have := split_bound P σ hσ hσ1 Y V hV (fun b => (Mlf (Y / b) + 1) + Real.log b * Mf (Y / b))
      (K0 * (1 + Real.log Y) * (V:ℝ) ^ c) (K0 * (1 + Real.log Y) * 1)
      (fun b hb hbV => by
        have hbY : b ≤ Y := le_trans hbV (le_trans (Nat.le_mul_self V) hVY)
        have hm := hmob _ (hq b hb hbY)
        refine hg b hb hbY _ hVc hVc1 (hm.1.trans ?_) (hm.2.trans ?_) <;>
          exact mul_le_mul_of_nonneg_left (hpowV b hb hbV) hK0.le)
      (fun b hb hbY => by
        have hm := hmob _ (hq b hb hbY)
        refine hg b hb hbY 1 zero_le_one le_rfl (hm.1.trans ?_) (hm.2.trans ?_) <;>
          exact mul_le_mul_of_nonneg_left (hpow1 b hb hbY) hK0.le)
      (by positivity) (by positivity)
    have hYs : (Y:ℝ) ^ (-σ) ≤ (V:ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hV0 (by exact_mod_cast le_trans (Nat.le_mul_self V) hVY)
        (by linarith)
    have htail : |PiP P 1 - ∑ b ∈ Icc 1 Y, facW P 1 b| ≤ (V:ℝ) ^ (-σ) * PiP P (1 - σ) := by
      rw [abs_of_nonneg hYsum.1]
      exact hYsum.2.trans (mul_le_mul_of_nonneg_right hYs hPi0)
    have hL1 : 1 ≤ 1 + Real.log Y := by linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P 1 +
            K0 * (1 + Real.log Y) * 1 * ((V:ℝ) ^ (-σ) * PiP P (1 - σ))) +
          (V:ℝ) ^ (-σ) * PiP P (1 - σ) := add_le_add this htail
      _ ≤ _ := by
          have a1 : K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P 1 ≤
              K0 * (1 + Real.log Y) * (V:ℝ) ^ c * PiP P (1 - σ) :=
            mul_le_mul_of_nonneg_left hPi1 (by positivity)
          have a2 : (V:ℝ) ^ (-σ) * PiP P (1 - σ) ≤
              (1 + Real.log Y) * ((V:ℝ) ^ (-σ) * PiP P (1 - σ)) := by
            nlinarith [mul_nonneg hVs hPi0]
          have a3 : 0 ≤ (1 + Real.log Y) * (V:ℝ) ^ c * PiP P (1 - σ) := by positivity
          nlinarith [mul_nonneg hVs hPi0]

end

end TIM
end KcSatheShift
