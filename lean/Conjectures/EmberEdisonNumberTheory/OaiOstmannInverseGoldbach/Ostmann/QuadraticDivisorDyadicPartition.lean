import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticCoprimeEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCoprimeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_coprime_pointwise (N : ℕ) (b : ℕ → ℂ) (m : ℤ) :
    ‖quadraticGcdKernelSum N 1 b m‖ ≤
      ∑ d ∈ Finset.Icc 1 N,
        ‖quadraticTransposeSum N (fun n => if d ∣ n then b n else 0) m‖ ^ 2 := by
  rw [quadratic_coprime_energy_expansion]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have hd : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (sq_nonneg _)

 theorem quadratic_divisibility_total_energy (N : ℕ) (b : ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 N, quadraticSieveEnergy N (fun n => if d ∣ n then b n else 0)) =
      ∑ n ∈ oddSquarefreeRange N, (n.divisors.card : ℝ) * ‖b n‖ ^ 2 := by
  unfold quadraticSieveEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hr, _, hs⟩ := Finset.mem_filter.mp hn
  have hf : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩
      exact ⟨hd, hs.ne_zero⟩
    · rintro ⟨hd, _⟩
      have hdpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd, hs.ne_zero⟩)
      exact ⟨⟨hdpos, (Nat.le_of_dvd (Finset.mem_Icc.mp hr).1 hd).trans
        (Finset.mem_Icc.mp hr).2⟩, hd⟩
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ← Finset.sum_filter]
  rw [hf]
  simp

 theorem quadratic_coprime_bilinear_bound {M N : ℕ} {K : ℝ}
    (h : QuadraticSieveBound M N K) (b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticGcdKernelSum N 1 b m‖) ≤
      2 * K * ∑ n ∈ oddSquarefreeRange N, (n.divisors.card : ℝ) * ‖b n‖ ^ 2 := by
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M, ∑ d ∈ Finset.Icc 1 N,
        ‖quadraticTransposeSum N (fun n => if d ∣ n then b n else 0) m‖ ^ 2 :=
      Finset.sum_le_sum (fun m _ => quadratic_coprime_pointwise N b m)
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticTransposeSum N (fun n => if d ∣ n then b n else 0) m‖ ^ 2 :=
      Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 N,
        2 * K * quadraticSieveEnergy N (fun n => if d ∣ n then b n else 0) :=
      Finset.sum_le_sum (fun d _ => quadraticTranspose_of_bound h _)
    _ = _ := by rw [← Finset.mul_sum, quadratic_divisibility_total_energy]

 theorem quadratic_coprime_bilinear_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, ∀ K : ℝ, 0 ≤ K →
      QuadraticSieveBound M N K → ∀ b : ℕ → ℂ,
      (∑ m ∈ oddSquarefreeRange M, ‖quadraticGcdKernelSum N 1 b m‖) ≤
        C * K * (N : ℝ) ^ ε * quadraticSieveEnergy N b := by
  obtain ⟨C, hC, hc⟩ := quadratic_divisor_bound ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro M N K hK h b
  have hweight : (∑ n ∈ oddSquarefreeRange N, (n.divisors.card : ℝ) * ‖b n‖ ^ 2) ≤
      C * (N : ℝ) ^ ε * quadraticSieveEnergy N b := by
    rw [quadraticSieveEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hsf := (Finset.mem_filter.mp hn).2.2
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hd := (hc n hsf.ne_zero).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnN hε.le) hC.le)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hd (sq_nonneg ‖b n‖)
  have hh := (quadratic_coprime_bilinear_bound h b).trans
    (mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ 2 * K))
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBilinearExpansion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

noncomputable def quadraticCoprimeBilinear (N₁ N₂ : ℕ) (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ n₁ ∈ oddSquarefreeRange N₁, ∑ n₂ ∈ oddSquarefreeRange N₂,
    (if n₁.Coprime n₂ then (1 : ℂ) else 0) *
      a n₁ * conj (b n₂) * (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ)

 theorem quadratic_coprime_bilinear_expansion (N₁ N₂ : ℕ) (a b : ℕ → ℂ) (m : ℤ) :
    quadraticCoprimeBilinear N₁ N₂ a b m =
      ∑ d ∈ Finset.Icc 1 N₂, (ArithmeticFunction.moebius d : ℂ) *
        quadraticTransposeSum N₁ (fun n => if d ∣ n then a n else 0) m *
        conj (quadraticTransposeSum N₂ (fun n => if d ∣ n then b n else 0) m) := by
  have hp (n₁ n₂ : ℕ) (hn₂ : n₂ ∈ oddSquarefreeRange N₂) :
      (if n₁.Coprime n₂ then (1 : ℂ) else 0) *
        a n₁ * conj (b n₂) * (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) =
      ∑ d ∈ Finset.Icc 1 N₂, (ArithmeticFunction.moebius d : ℂ) *
        (if d ∣ n₁ then a n₁ else 0) * conj (if d ∣ n₂ then b n₂ else 0) *
        (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) := by
    have hr := (Finset.mem_filter.mp hn₂).1
    rw [coprime_mask_truncated n₁ n₂ N₂ (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h₁ : d ∣ n₁ <;> by_cases h₂ : d ∣ n₂ <;>
      simp [h₁, h₂, mul_left_comm, mul_comm]
  unfold quadraticCoprimeBilinear
  calc
    _ = ∑ n₁ ∈ oddSquarefreeRange N₁, ∑ n₂ ∈ oddSquarefreeRange N₂,
        ∑ d ∈ Finset.Icc 1 N₂, (ArithmeticFunction.moebius d : ℂ) *
          (if d ∣ n₁ then a n₁ else 0) * conj (if d ∣ n₂ then b n₂ else 0) *
          (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) := by
      apply Finset.sum_congr rfl
      intro n₁ _
      exact Finset.sum_congr rfl (fun n₂ hn₂ => hp n₁ n₂ hn₂)
    _ = ∑ n₁ ∈ oddSquarefreeRange N₁, ∑ d ∈ Finset.Icc 1 N₂,
        ∑ n₂ ∈ oddSquarefreeRange N₂, (ArithmeticFunction.moebius d : ℂ) *
          (if d ∣ n₁ then a n₁ else 0) * conj (if d ∣ n₂ then b n₂ else 0) *
          (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ d ∈ Finset.Icc 1 N₂, ∑ n₁ ∈ oddSquarefreeRange N₁,
        ∑ n₂ ∈ oddSquarefreeRange N₂, (ArithmeticFunction.moebius d : ℂ) *
          (if d ∣ n₁ then a n₁ else 0) * conj (if d ∣ n₂ then b n₂ else 0) *
          (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [quadraticTransposeSum, map_sum, map_mul, map_intCast,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n₁ _
      apply Finset.sum_congr rfl
      intro n₂ _
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBilinearBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

 theorem quadratic_divisibility_partial_energy (D N : ℕ) (b : ℕ → ℂ) :
    (∑ d ∈ Finset.Icc 1 D, quadraticSieveEnergy N (fun n => if d ∣ n then b n else 0)) ≤
      ∑ n ∈ oddSquarefreeRange N, (n.divisors.card : ℝ) * ‖b n‖ ^ 2 := by
  unfold quadraticSieveEnergy
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 := (Finset.mem_filter.mp hn).2.2.ne_zero
  have hsub : (Finset.Icc 1 D).filter (fun d => d ∣ n) ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn0⟩
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (sq_nonneg _)

 theorem quadratic_coprime_bilinear_pointwise (N₁ N₂ : ℕ) (a b : ℕ → ℂ) (m : ℤ) :
    ‖quadraticCoprimeBilinear N₁ N₂ a b m‖ ≤
      ∑ d ∈ Finset.Icc 1 N₂,
        ‖quadraticTransposeSum N₁ (fun n => if d ∣ n then a n else 0) m‖ *
        ‖quadraticTransposeSum N₂ (fun n => if d ∣ n then b n else 0) m‖ := by
  rw [quadratic_coprime_bilinear_expansion]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro d _
  have hd : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  simp only [norm_mul, Complex.norm_conj]
  calc
    _ ≤ 1 * ‖quadraticTransposeSum N₁ (fun n => if d ∣ n then a n else 0) m‖ *
        ‖quadraticTransposeSum N₂ (fun n => if d ∣ n then b n else 0) m‖ := by
      gcongr
    _ = _ := by ring

 theorem quadratic_coprime_bilinear_cauchy (M N₁ N₂ : ℕ) (a b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticCoprimeBilinear N₁ N₂ a b m‖) ≤
      Real.sqrt (∑ d ∈ Finset.Icc 1 N₂, ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticTransposeSum N₁ (fun n => if d ∣ n then a n else 0) m‖ ^ 2) *
      Real.sqrt (∑ d ∈ Finset.Icc 1 N₂, ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticTransposeSum N₂ (fun n => if d ∣ n then b n else 0) m‖ ^ 2) := by
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M, ∑ d ∈ Finset.Icc 1 N₂,
        ‖quadraticTransposeSum N₁ (fun n => if d ∣ n then a n else 0) m‖ *
        ‖quadraticTransposeSum N₂ (fun n => if d ∣ n then b n else 0) m‖ :=
      Finset.sum_le_sum (fun m _ => quadratic_coprime_bilinear_pointwise N₁ N₂ a b m)
    _ = ∑ z ∈ (Finset.Icc 1 N₂).product (oddSquarefreeRange M),
        ‖quadraticTransposeSum N₁ (fun n => if z.1 ∣ n then a n else 0) z.2‖ *
        ‖quadraticTransposeSum N₂ (fun n => if z.1 ∣ n then b n else 0) z.2‖ := by
      rw [Finset.sum_comm, Finset.product_eq_sprod, Finset.sum_product]
    _ ≤ _ := by
      have hc := Real.sum_mul_le_sqrt_mul_sqrt
        ((Finset.Icc 1 N₂).product (oddSquarefreeRange M))
        (fun z => ‖quadraticTransposeSum N₁ (fun n => if z.1 ∣ n then a n else 0) z.2‖)
        (fun z => ‖quadraticTransposeSum N₂ (fun n => if z.1 ∣ n then b n else 0) z.2‖)
      simpa only [Finset.product_eq_sprod, Finset.sum_product] using hc

 theorem quadratic_coprime_two_array_bound {M N₁ N₂ : ℕ} {K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M N₁ K₁) (h₂ : QuadraticSieveBound M N₂ K₂)
    (a b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M, ‖quadraticCoprimeBilinear N₁ N₂ a b m‖) ≤
      Real.sqrt (2 * K₁ * ∑ n ∈ oddSquarefreeRange N₁, (n.divisors.card : ℝ) * ‖a n‖ ^ 2) *
      Real.sqrt (2 * K₂ * ∑ n ∈ oddSquarefreeRange N₂, (n.divisors.card : ℝ) * ‖b n‖ ^ 2) := by
  let S := (Finset.Icc 1 N₂).product (oddSquarefreeRange M)
  let f : ℕ × ℕ → ℝ := fun z =>
    ‖quadraticTransposeSum N₁ (fun n => if z.1 ∣ n then a n else 0) z.2‖
  let g : ℕ × ℕ → ℝ := fun z =>
    ‖quadraticTransposeSum N₂ (fun n => if z.1 ∣ n then b n else 0) z.2‖
  have hA : (∑ z ∈ S, f z ^ 2) ≤
      2 * K₁ * ∑ n ∈ oddSquarefreeRange N₁, (n.divisors.card : ℝ) * ‖a n‖ ^ 2 := by
    change (∑ z ∈ (Finset.Icc 1 N₂).product (oddSquarefreeRange M), f z ^ 2) ≤ _
    rw [Finset.product_eq_sprod, Finset.sum_product]
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 N₂,
          2 * K₁ * quadraticSieveEnergy N₁ (fun n => if d ∣ n then a n else 0) :=
        Finset.sum_le_sum (fun d _ => quadraticTranspose_of_bound h₁ _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (quadratic_divisibility_partial_energy N₂ N₁ a)
          (by positivity)
  have hB : (∑ z ∈ S, g z ^ 2) ≤
      2 * K₂ * ∑ n ∈ oddSquarefreeRange N₂, (n.divisors.card : ℝ) * ‖b n‖ ^ 2 := by
    change (∑ z ∈ (Finset.Icc 1 N₂).product (oddSquarefreeRange M), g z ^ 2) ≤ _
    rw [Finset.product_eq_sprod, Finset.sum_product]
    calc
      _ ≤ ∑ d ∈ Finset.Icc 1 N₂,
          2 * K₂ * quadraticSieveEnergy N₂ (fun n => if d ∣ n then b n else 0) :=
        Finset.sum_le_sum (fun d _ => quadraticTranspose_of_bound h₂ _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (quadratic_divisibility_partial_energy N₂ N₂ b)
          (by positivity)
  calc
    _ ≤ ∑ m ∈ oddSquarefreeRange M, ∑ d ∈ Finset.Icc 1 N₂,
        ‖quadraticTransposeSum N₁ (fun n => if d ∣ n then a n else 0) m‖ *
        ‖quadraticTransposeSum N₂ (fun n => if d ∣ n then b n else 0) m‖ :=
      Finset.sum_le_sum (fun m _ => quadratic_coprime_bilinear_pointwise N₁ N₂ a b m)
    _ = ∑ z ∈ S, f z * g z := by
      change _ = ∑ z ∈ (Finset.Icc 1 N₂).product (oddSquarefreeRange M), f z * g z
      rw [Finset.sum_comm, Finset.product_eq_sprod, Finset.sum_product]
    _ ≤ Real.sqrt (∑ z ∈ S, f z ^ 2) * Real.sqrt (∑ z ∈ S, g z ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt S f g
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

 theorem quadratic_divisor_split_unique {d n₁ n₂ e : ℕ} (_hd : d ≠ 0)
    (hcop : n₁.Coprime n₂) (he : e ∣ d) (h₁ : e ∣ n₁) (h₂ : d / e ∣ n₂) :
    e = d.gcd n₁ := by
  have hcross : (d / e).Coprime n₁ := hcop.symm.of_dvd_left h₂
  have hg := Nat.gcd_mul_of_coprime_of_dvd hcross h₁
  simpa only [Nat.div_mul_cancel he] using hg.symm

 theorem quadratic_divisor_split_exists {d n₁ n₂ : ℕ} (hd : 0 < d)
    (hcop : n₁.Coprime n₂) (hdiv : d ∣ n₁ * n₂) :
    d.gcd n₁ ∈ d.divisors ∧ d.gcd n₁ ∣ n₁ ∧ d / d.gcd n₁ ∣ n₂ := by
  have hprod : d.gcd n₁ * d.gcd n₂ = d :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hcop).mpr hdiv
  have hg : 0 < d.gcd n₁ := Nat.gcd_pos_of_pos_left n₁ hd
  have heq : d / d.gcd n₁ = d.gcd n₂ := by
    exact Nat.div_eq_of_eq_mul_left hg (by simpa only [Nat.mul_comm] using hprod.symm)
  exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hd.ne'⟩,
    Nat.gcd_dvd_right _ _, heq ▸ Nat.gcd_dvd_right d n₂⟩

 theorem quadratic_product_divisor_indicator {d n₁ n₂ : ℕ} (hd : 0 < d)
    (hcop : n₁.Coprime n₂) :
    (if d ∣ n₁ * n₂ then (1 : ℂ) else 0) =
      ∑ e ∈ d.divisors, if e ∣ n₁ ∧ d / e ∣ n₂ then (1 : ℂ) else 0 := by
  by_cases hdiv : d ∣ n₁ * n₂
  · obtain ⟨he, h₁, h₂⟩ := quadratic_divisor_split_exists hd hcop hdiv
    rw [ite_eq_left hdiv, Finset.sum_eq_single (d.gcd n₁)]
    · rw [ite_eq_left ⟨h₁, h₂⟩]
    · intro e he' hne
      apply ite_eq_right
      intro hh
      exact hne (quadratic_divisor_split_unique hd.ne' hcop
        (Nat.dvd_of_mem_divisors he') hh.1 hh.2)
    · exact fun hn => (hn he).elim
  · rw [ite_eq_right hdiv]
    symm
    apply Finset.sum_eq_zero
    intro e he
    apply ite_eq_right
    intro hh
    have hp := Nat.mul_dvd_mul hh.1 hh.2
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)] at hp
    exact hdiv hp

noncomputable def quadraticDivisorBilinear (N₁ N₂ d : ℕ) (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ n₁ ∈ oddSquarefreeRange N₁, ∑ n₂ ∈ oddSquarefreeRange N₂,
    (if n₁.Coprime n₂ ∧ d ∣ n₁ * n₂ then (1 : ℂ) else 0) *
      a n₁ * conj (b n₂) * (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ)

 theorem quadratic_divisor_bilinear_split (N₁ N₂ d : ℕ) (hd : 0 < d)
    (a b : ℕ → ℂ) (m : ℤ) :
    quadraticDivisorBilinear N₁ N₂ d a b m =
      ∑ e ∈ d.divisors, quadraticCoprimeBilinear N₁ N₂
        (fun n => if e ∣ n then a n else 0)
        (fun n => if d / e ∣ n then b n else 0) m := by
  have hp (n₁ n₂ : ℕ) :
      (if n₁.Coprime n₂ ∧ d ∣ n₁ * n₂ then (1 : ℂ) else 0) *
        a n₁ * conj (b n₂) * (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) =
      ∑ e ∈ d.divisors, (if n₁.Coprime n₂ then (1 : ℂ) else 0) *
        (if e ∣ n₁ then a n₁ else 0) * conj (if d / e ∣ n₂ then b n₂ else 0) *
        (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) := by
    by_cases hc : n₁.Coprime n₂
    · simp_rw [ite_eq_left hc, one_mul]
      have hi : (if n₁.Coprime n₂ ∧ d ∣ n₁ * n₂ then (1 : ℂ) else 0) =
          (if d ∣ n₁ * n₂ then 1 else 0) := by
        by_cases hx : d ∣ n₁ * n₂ <;> simp [hc, hx]
      rw [hi, quadratic_product_divisor_indicator hd hc]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h₁ : e ∣ n₁ <;> by_cases h₂ : d / e ∣ n₂ <;> simp [h₁, h₂]
    · simp [hc]
  unfold quadraticDivisorBilinear
  simp_rw [hp]
  calc
    _ = ∑ n₁ ∈ oddSquarefreeRange N₁, ∑ e ∈ d.divisors,
        ∑ n₂ ∈ oddSquarefreeRange N₂,
          (if n₁.Coprime n₂ then (1 : ℂ) else 0) *
            (if e ∣ n₁ then a n₁ else 0) * conj (if d / e ∣ n₂ then b n₂ else 0) *
            (jacobiSym m n₁ : ℂ) * (jacobiSym m n₂ : ℂ) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticCoprimeDivisors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem quadratic_coprime_divisor_sum {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : m.Coprime n) (F : ℕ → ℂ) :
    (∑ d ∈ (m * n).divisors, F d) =
      ∑ e ∈ m.divisors, ∑ f ∈ n.divisors, F (e * f) := by
  symm
  rw [← Finset.sum_product m.divisors n.divisors (fun z => F (z.1 * z.2))]
  have hleft (z : ℕ × ℕ) (hz : z ∈ m.divisors.product n.divisors) :
      z.1 = (z.1 * z.2).gcd m := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    have he := Nat.pos_of_mem_divisors hz₁
    have hf := Nat.pos_of_mem_divisors hz₂
    apply quadratic_divisor_split_unique (Nat.mul_pos he hf).ne' hcop
      (dvd_mul_right z.1 z.2) (Nat.dvd_of_mem_divisors hz₁)
    simpa only [Nat.mul_div_cancel_left _ he] using Nat.dvd_of_mem_divisors hz₂
  apply Finset.sum_bij (fun z _ => z.1 * z.2)
  · intro z hz
    obtain ⟨he, hf⟩ := Finset.mem_product.mp hz
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors he)
      (Nat.dvd_of_mem_divisors hf), (Nat.mul_pos hm hn).ne'⟩
  · intro z hz w hw heq
    have hfst : z.1 = w.1 := by rw [hleft z hz, hleft w hw, heq]
    have hz₀ : z.1 ≠ 0 := (Nat.pos_of_mem_divisors (Finset.mem_product.mp hz).1).ne'
    have hsnd : z.2 = w.2 := by
      rw [← hfst] at heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz₀) heq
    exact Prod.ext hfst hsnd
  · intro d hd
    have hd₀ := Nat.pos_of_mem_divisors hd
    obtain ⟨he, hem, hfn⟩ := quadratic_divisor_split_exists hd₀ hcop (Nat.dvd_of_mem_divisors hd)
    refine ⟨(d.gcd m, d / d.gcd m), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨hem, hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨hfn, hn.ne'⟩
    · exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
  · intro z _
    rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticRestrictedBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_restricted_transpose_energy {M N s D : ℕ} {K : ℝ}
    (hs : Squarefree s) (ho : Odd s) (hK : 0 ≤ K)
    (h : QuadraticSieveBound M (N / s) K) (a : ℕ → ℂ) :
    (∑ u ∈ Finset.Icc 1 D, ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticTransposeSum N
        (fun n => if u ∣ n then (if s ∣ n then a n else 0) else 0) m‖ ^ 2) ≤
      2 * K * ∑ n ∈ oddSquarefreeRange N,
        (n.divisors.card : ℝ) * ‖if s ∣ n then a n else 0‖ ^ 2 := by
  calc
    _ ≤ ∑ u ∈ Finset.Icc 1 D,
        2 * K * quadraticSieveEnergy N
          (fun n => if u ∣ n then (if s ∣ n then a n else 0) else 0) := by
      apply Finset.sum_le_sum
      intro u _
      have heq : (fun n => if u ∣ n then (if s ∣ n then a n else 0) else 0) =
          (fun n => if s ∣ n then (if u ∣ n then a n else 0) else 0) := by
        funext n
        by_cases hu : u ∣ n <;> by_cases hs' : s ∣ n <;> simp [hu, hs']
      rw [heq]
      exact quadratic_divisibility_energy hs ho h _
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (quadratic_divisibility_partial_energy D N (fun n => if s ∣ n then a n else 0))
        (by positivity)

 theorem quadratic_coprime_restricted_bound {M N₁ N₂ s₁ s₂ : ℕ} {K₁ K₂ : ℝ}
    (hs₁ : Squarefree s₁) (ho₁ : Odd s₁) (hs₂ : Squarefree s₂) (ho₂ : Odd s₂)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M (N₁ / s₁) K₁)
    (h₂ : QuadraticSieveBound M (N₂ / s₂) K₂) (a b : ℕ → ℂ) :
    (∑ m ∈ oddSquarefreeRange M,
      ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if s₁ ∣ n then a n else 0)
        (fun n => if s₂ ∣ n then b n else 0) m‖) ≤
      Real.sqrt (2 * K₁ * ∑ n ∈ oddSquarefreeRange N₁,
        (n.divisors.card : ℝ) * ‖if s₁ ∣ n then a n else 0‖ ^ 2) *
      Real.sqrt (2 * K₂ * ∑ n ∈ oddSquarefreeRange N₂,
        (n.divisors.card : ℝ) * ‖if s₂ ∣ n then b n else 0‖ ^ 2) := by
  apply (quadratic_coprime_bilinear_cauchy M N₁ N₂ _ _).trans
  exact mul_le_mul
    (Real.sqrt_le_sqrt (quadratic_restricted_transpose_energy hs₁ ho₁ hK₁ h₁ a))
    (Real.sqrt_le_sqrt (quadratic_restricted_transpose_energy hs₂ ho₂ hK₂ h₂ b))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDivisorWeight (N s : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ n ∈ oddSquarefreeRange N,
    (n.divisors.card : ℝ) * ‖if s ∣ n then a n else 0‖ ^ 2

noncomputable def quadraticDivisorMoment (N : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ n ∈ oddSquarefreeRange N, (n.divisors.card : ℝ) ^ 2 * ‖a n‖ ^ 2

 theorem quadraticDivisorWeight_nonneg (N s : ℕ) (a : ℕ → ℂ) :
    0 ≤ quadraticDivisorWeight N s a := by
  apply Finset.sum_nonneg
  intro n _
  positivity

 theorem quadraticDivisorMoment_nonneg (N : ℕ) (a : ℕ → ℂ) :
    0 ≤ quadraticDivisorMoment N a := by
  apply Finset.sum_nonneg
  intro n _
  positivity

 theorem quadratic_divisor_weight_sum (N : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :
    (∑ s ∈ S, quadraticDivisorWeight N s a) ≤ quadraticDivisorMoment N a := by
  unfold quadraticDivisorWeight quadraticDivisorMoment
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 := (Finset.mem_filter.mp hn).2.2.ne_zero
  have hsub : S.filter (fun s => s ∣ n) ⊆ n.divisors := by
    intro s hs
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hs).2, hn0⟩
  have hc : ((S.filter (fun s => s ∣ n)).card : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_le_card hsub
  simp only [apply_ite, norm_zero, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ (n.divisors.card : ℝ) * ((n.divisors.card : ℝ) * ‖a n‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

 theorem quadratic_divisor_weight_sqrt_sum (N : ℕ) (S : Finset ℕ)
    (K : ℝ) (hK : 0 ≤ K) (a : ℕ → ℂ) :
    (∑ s ∈ S, Real.sqrt (2 * K * quadraticDivisorWeight N s a)) ≤
      Real.sqrt (2 * K * S.card * quadraticDivisorMoment N a) := by
  have hw (s : ℕ) : 0 ≤ 2 * K * quadraticDivisorWeight N s a :=
    mul_nonneg (by positivity) (quadraticDivisorWeight_nonneg N s a)
  have hc := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ))
    (fun s => Real.sqrt (2 * K * quadraticDivisorWeight N s a))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  have he : (∑ s ∈ S, Real.sqrt (2 * K * quadraticDivisorWeight N s a) ^ 2) =
      2 * K * ∑ s ∈ S, quadraticDivisorWeight N s a := by
    simp only [Real.sq_sqrt (hw _), Finset.mul_sum]
  rw [he, ← Real.sqrt_mul (Nat.cast_nonneg S.card)] at hc
  apply hc.trans
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ (S.card : ℝ) * (2 * K * quadraticDivisorMoment N a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (quadratic_divisor_weight_sum N S a) (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by ring

 theorem quadratic_divisor_family_bound (M N₁ N₂ : ℕ) (S₁ S₂ : Finset ℕ)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hs₁ : ∀ s ∈ S₁, Squarefree s ∧ Odd s)
    (hs₂ : ∀ s ∈ S₂, Squarefree s ∧ Odd s)
    (h₁ : ∀ s ∈ S₁, QuadraticSieveBound M (N₁ / s) K₁)
    (h₂ : ∀ s ∈ S₂, QuadraticSieveBound M (N₂ / s) K₂) (a b : ℕ → ℂ) :
    (∑ s₁ ∈ S₁, ∑ s₂ ∈ S₂, ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if s₁ ∣ n then a n else 0)
        (fun n => if s₂ ∣ n then b n else 0) m‖) ≤
      Real.sqrt (2 * K₁ * S₁.card * quadraticDivisorMoment N₁ a) *
      Real.sqrt (2 * K₂ * S₂.card * quadraticDivisorMoment N₂ b) := by
  calc
    _ ≤ ∑ s₁ ∈ S₁, ∑ s₂ ∈ S₂,
        Real.sqrt (2 * K₁ * quadraticDivisorWeight N₁ s₁ a) *
        Real.sqrt (2 * K₂ * quadraticDivisorWeight N₂ s₂ b) := by
      apply Finset.sum_le_sum
      intro s₁ hs₁'
      apply Finset.sum_le_sum
      intro s₂ hs₂'
      exact quadratic_coprime_restricted_bound (hs₁ s₁ hs₁').1 (hs₁ s₁ hs₁').2
        (hs₂ s₂ hs₂').1 (hs₂ s₂ hs₂').2 hK₁ hK₂ (h₁ s₁ hs₁') (h₂ s₂ hs₂') a b
    _ = (∑ s₁ ∈ S₁, Real.sqrt (2 * K₁ * quadraticDivisorWeight N₁ s₁ a)) *
        ∑ s₂ ∈ S₂, Real.sqrt (2 * K₂ * quadraticDivisorWeight N₂ s₂ b) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro _ _
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul (quadratic_divisor_weight_sqrt_sum N₁ S₁ K₁ hK₁ a)
      (quadratic_divisor_weight_sqrt_sum N₂ S₂ K₂ hK₂ b)
      (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorMomentBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_divisor_moment_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ a : ℕ → ℂ,
      quadraticDivisorMoment N a ≤ C * (N : ℝ) ^ ε * quadraticSieveEnergy N a := by
  obtain ⟨C, hC, hc⟩ := quadratic_divisor_bound (ε / 2) (by positivity)
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro N a
  unfold quadraticDivisorMoment quadraticSieveEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 := (Finset.mem_filter.mp hn).2.2.ne_zero
  have hnN : (n : ℝ) ≤ N := by
    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
  have hdiv : (n.divisors.card : ℝ) ≤ C * (N : ℝ) ^ (ε / 2) :=
    (hc n hn0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hnN (by positivity)) hC.le)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg n.divisors.card) hdiv 2
  have he : (C * (N : ℝ) ^ (ε / 2)) ^ 2 = C ^ 2 * (N : ℝ) ^ ε := by
    rw [mul_pow]
    congr 1
    calc
      _ = ((N : ℝ) ^ (ε / 2)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (N : ℝ) ^ ((ε / 2) * 2) := (Real.rpow_mul (Nat.cast_nonneg N) _ _).symm
      _ = _ := by congr 1; ring
  rw [he] at hsq
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

 theorem quadratic_divisor_family_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N₁ N₂ : ℕ, ∀ S₁ S₂ : Finset ℕ,
    ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ →
    (∀ s ∈ S₁, Squarefree s ∧ Odd s) →
    (∀ s ∈ S₂, Squarefree s ∧ Odd s) →
    (∀ s ∈ S₁, QuadraticSieveBound M (N₁ / s) K₁) →
    (∀ s ∈ S₂, QuadraticSieveBound M (N₂ / s) K₂) → ∀ a b : ℕ → ℂ,
    (∑ s₁ ∈ S₁, ∑ s₂ ∈ S₂, ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if s₁ ∣ n then a n else 0)
        (fun n => if s₂ ∣ n then b n else 0) m‖) ≤
      Real.sqrt (2 * K₁ * S₁.card * (C * (N₁ : ℝ) ^ ε * quadraticSieveEnergy N₁ a)) *
      Real.sqrt (2 * K₂ * S₂.card * (C * (N₂ : ℝ) ^ ε * quadraticSieveEnergy N₂ b)) := by
  obtain ⟨C, hC, hc⟩ := quadratic_divisor_moment_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro M N₁ N₂ S₁ S₂ K₁ K₂ hK₁ hK₂ hs₁ hs₂ h₁ h₂ a b
  apply (quadratic_divisor_family_bound M N₁ N₂ S₁ S₂ K₁ K₂ hK₁ hK₂
    hs₁ hs₂ h₁ h₂ a b).trans
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hc N₁ a) (by positivity))
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hc N₂ b) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorBands.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDivisorBand (D : ℕ) : Finset ℕ :=
  (oddSquarefreeRange (2 * D)).filter (fun s => D < s)

 theorem quadraticDivisorBand_card (D : ℕ) : (quadraticDivisorBand D).card ≤ D := by
  have hs : quadraticDivisorBand D ⊆ Finset.Ioc D (2 * D) := by
    intro s hs
    obtain ⟨hr, hD⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_Ioc.mpr ⟨hD, (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩
  calc
    _ ≤ (Finset.Ioc D (2 * D)).card := Finset.card_le_card hs
    _ = D := by simp; omega

 theorem quadratic_divisor_band_bound (M N₁ N₂ D₁ D₂ : ℕ)
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M (N₁ / D₁) K₁)
    (h₂ : QuadraticSieveBound M (N₂ / D₂) K₂) (a b : ℕ → ℂ) :
    (∑ s₁ ∈ quadraticDivisorBand D₁, ∑ s₂ ∈ quadraticDivisorBand D₂,
      ∑ m ∈ oddSquarefreeRange M, ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if s₁ ∣ n then a n else 0)
        (fun n => if s₂ ∣ n then b n else 0) m‖) ≤
      Real.sqrt (2 * K₁ * D₁ * quadraticDivisorMoment N₁ a) *
      Real.sqrt (2 * K₂ * D₂ * quadraticDivisorMoment N₂ b) := by
  have hs (D : ℕ) (s : ℕ) (h : s ∈ quadraticDivisorBand D) :
      Squarefree s ∧ Odd s := by
    obtain ⟨hr, _⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hr).2.2, (Finset.mem_filter.mp hr).2.1⟩
  have hcut₁ : ∀ s ∈ quadraticDivisorBand D₁, QuadraticSieveBound M (N₁ / s) K₁ := by
    intro s hs'
    exact QuadraticSieveBound.mono_second
      (Nat.div_le_div_left (Finset.mem_filter.mp hs').2.le hD₁) h₁
  have hcut₂ : ∀ s ∈ quadraticDivisorBand D₂, QuadraticSieveBound M (N₂ / s) K₂ := by
    intro s hs'
    exact QuadraticSieveBound.mono_second
      (Nat.div_le_div_left (Finset.mem_filter.mp hs').2.le hD₂) h₂
  apply (quadratic_divisor_family_bound M N₁ N₂ _ _ K₁ K₂ hK₁ hK₂
    (hs D₁) (hs D₂) hcut₁ hcut₂ a b).trans
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast quadraticDivisorBand_card D₁)
        (by positivity)) (quadraticDivisorMoment_nonneg N₁ a)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast quadraticDivisorBand_card D₂)
        (by positivity)) (quadraticDivisorMoment_nonneg N₂ b)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators ComplexConjugate

 theorem mem_oddSquarefreeRange_of_dvd {s n N : ℕ} (hn : n ∈ oddSquarefreeRange N)
    (hs : s ∣ n) : s ∈ oddSquarefreeRange N := by
  obtain ⟨hr, ho, hsq⟩ := Finset.mem_filter.mp hn
  have hsm : s ∈ n.divisors := Nat.mem_divisors.mpr ⟨hs, hsq.ne_zero⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hsm, (Nat.le_of_dvd (Finset.mem_Icc.mp hr).1 hs).trans
      (Finset.mem_Icc.mp hr).2⟩,
    ho.of_dvd_nat hs, hsq.squarefree_of_dvd hs⟩

 theorem quadratic_restricted_bilinear_zero_left {N₁ N₂ s₁ s₂ : ℕ}
    (hs : s₁ ∉ oddSquarefreeRange N₁) (a b : ℕ → ℂ) (m : ℤ) :
    quadraticCoprimeBilinear N₁ N₂ (fun n => if s₁ ∣ n then a n else 0)
      (fun n => if s₂ ∣ n then b n else 0) m = 0 := by
  unfold quadraticCoprimeBilinear
  apply Finset.sum_eq_zero
  intro n₁ hn₁
  apply Finset.sum_eq_zero
  intro n₂ _
  have hd : ¬s₁ ∣ n₁ := fun h => hs (mem_oddSquarefreeRange_of_dvd hn₁ h)
  simp [hd]

 theorem quadratic_restricted_bilinear_zero_right {N₁ N₂ s₁ s₂ : ℕ}
    (hs : s₂ ∉ oddSquarefreeRange N₂) (a b : ℕ → ℂ) (m : ℤ) :
    quadraticCoprimeBilinear N₁ N₂ (fun n => if s₁ ∣ n then a n else 0)
      (fun n => if s₂ ∣ n then b n else 0) m = 0 := by
  unfold quadraticCoprimeBilinear
  apply Finset.sum_eq_zero
  intro n₁ _
  apply Finset.sum_eq_zero
  intro n₂ hn₂
  have hd : ¬s₂ ∣ n₂ := fun h => hs (mem_oddSquarefreeRange_of_dvd hn₂ h)
  simp [hd]

 theorem quadratic_restricted_bilinear_support {N₁ N₂ s₁ s₂ : ℕ}
    (a b : ℕ → ℂ) (m : ℤ)
    (h : quadraticCoprimeBilinear N₁ N₂ (fun n => if s₁ ∣ n then a n else 0)
      (fun n => if s₂ ∣ n then b n else 0) m ≠ 0) :
    s₁ ∈ oddSquarefreeRange N₁ ∧ s₂ ∈ oddSquarefreeRange N₂ := by
  constructor
  · by_contra hs
    exact h (quadratic_restricted_bilinear_zero_left hs a b m)
  · by_contra hs
    exact h (quadratic_restricted_bilinear_zero_right hs a b m)

 theorem quadratic_divisor_bilinear_rectangle (N₁ N₂ d : ℕ) (hd : 0 < d)
    (a b : ℕ → ℂ) (m : ℤ) :
    quadraticDivisorBilinear N₁ N₂ d a b m =
      ∑ z ∈ (oddSquarefreeRange N₁).product (oddSquarefreeRange N₂),
        if z.1 * z.2 = d then quadraticCoprimeBilinear N₁ N₂
          (fun n => if z.1 ∣ n then a n else 0)
          (fun n => if z.2 ∣ n then b n else 0) m else 0 := by
  rw [quadratic_divisor_bilinear_split N₁ N₂ d hd]
  apply Finset.sum_bij_ne_zero (fun e _ _ => (e, d / e))
  · intro e _ he
    exact Finset.mem_product.mpr (quadratic_restricted_bilinear_support a b m he)
  · intro e _ _ f _ _ hef
    exact congrArg Prod.fst hef
  · intro z hz hz0
    have heq : z.1 * z.2 = d := by
      by_contra heq
      simp only [ite_eq_right heq] at hz0
      exact hz0 rfl
    have hzpos : 0 < z.1 :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).1).1
    have hdiv : d / z.1 = z.2 :=
      Nat.div_eq_of_eq_mul_left hzpos (by simpa only [mul_comm] using heq.symm)
    refine ⟨z.1, Nat.mem_divisors.mpr ⟨⟨z.2, heq.symm⟩, hd.ne'⟩, ?_, ?_⟩
    · simpa only [ite_eq_left heq, hdiv] using hz0
    · exact Prod.ext rfl hdiv
  · intro e he _
    have heq : e * (d / e) = d := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
    exact (ite_eq_left heq).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorRange.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDivisorRangePairs (N₁ N₂ D : ℕ) : Finset (ℕ × ℕ) :=
  ((oddSquarefreeRange N₁).product (oddSquarefreeRange N₂)).filter
    (fun z => D < z.1 * z.2 ∧ z.1 * z.2 ≤ 2 * D)

 theorem quadratic_divisor_range_triangle (M N₁ N₂ D : ℕ) (a b : ℕ → ℂ) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
    ∑ z ∈ quadraticDivisorRangePairs N₁ N₂ D, ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if z.1 ∣ n then a n else 0)
        (fun n => if z.2 ∣ n then b n else 0) m‖ := by
  let R := (oddSquarefreeRange N₁).product (oddSquarefreeRange N₂)
  let F : ℕ × ℕ → ℝ := fun z => ∑ m ∈ oddSquarefreeRange M,
    ‖quadraticCoprimeBilinear N₁ N₂
      (fun n => if z.1 ∣ n then a n else 0)
      (fun n => if z.2 ∣ n then b n else 0) m‖
  have hp (d : ℕ) (hd : 0 < d) :
      (∑ m ∈ oddSquarefreeRange M, ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
        ∑ z ∈ R, if z.1 * z.2 = d then F z else 0 := by
    calc
      _ ≤ ∑ m ∈ oddSquarefreeRange M, ∑ z ∈ R,
          if z.1 * z.2 = d then
            ‖quadraticCoprimeBilinear N₁ N₂
              (fun n => if z.1 ∣ n then a n else 0)
              (fun n => if z.2 ∣ n then b n else 0) m‖ else 0 := by
        apply Finset.sum_le_sum
        intro m _
        rw [quadratic_divisor_bilinear_rectangle N₁ N₂ d hd]
        apply (norm_sum_le _ _).trans_eq
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> simp
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z.1 * z.2 = d <;> simp [hz, F]
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ z ∈ R,
        if z.1 * z.2 = d then F z else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      exact hp d (lt_of_le_of_lt (Nat.zero_le D) (Finset.mem_Ioc.mp hd).1)
    _ = ∑ z ∈ R, if D < z.1 * z.2 ∧ z.1 * z.2 ≤ 2 * D then F z else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.sum_ite_eq, Finset.mem_Ioc]
    _ = _ := by rw [← Finset.sum_filter]; rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDyadicDivisors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDyadicDivisors (N j : ℕ) : Finset ℕ :=
  (oddSquarefreeRange N).filter (fun s => Nat.log 2 s = j)

 theorem quadraticDyadicDivisors_bounds {N j s : ℕ}
    (hs : s ∈ quadraticDyadicDivisors N j) : 2 ^ j ≤ s ∧ s < 2 ^ (j + 1) := by
  obtain ⟨hs, hj⟩ := Finset.mem_filter.mp hs
  have hn := (Finset.mem_filter.mp hs).2.2.ne_zero
  have hlo := Nat.pow_log_le_self 2 hn
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  rw [hj] at hlo hhi
  exact ⟨hlo, hhi⟩

 theorem quadraticDyadicDivisors_card (N j : ℕ) :
    (quadraticDyadicDivisors N j).card ≤ 2 ^ j := by
  have hs : quadraticDyadicDivisors N j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := by
    intro s hs
    exact Finset.mem_Ico.mpr (quadraticDyadicDivisors_bounds hs)
  calc
    _ ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := Finset.card_le_card hs
    _ = 2 ^ j := by rw [Nat.card_Ico, pow_succ]; omega

 theorem quadratic_dyadic_divisors_sum {R : Type*} [AddCommMonoid R]
    (N : ℕ) (f : ℕ → R) :
    (∑ j ∈ Finset.range (Nat.log 2 N + 1), ∑ s ∈ quadraticDyadicDivisors N j, f s) =
      ∑ s ∈ oddSquarefreeRange N, f s := by
  simp only [quadraticDyadicDivisors, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hle : Nat.log 2 s < Nat.log 2 N + 1 := by
    have hh := Nat.log_mono_right (b := 2)
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hle, ite_true]

 theorem quadratic_dyadic_pair_sum {R : Type*} [AddCommMonoid R]
    (N₁ N₂ : ℕ) (f : ℕ → ℕ → R) :
    (∑ i ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ j ∈ Finset.range (Nat.log 2 N₂ + 1),
      ∑ s ∈ quadraticDyadicDivisors N₁ i, ∑ t ∈ quadraticDyadicDivisors N₂ j, f s t) =
      ∑ s ∈ oddSquarefreeRange N₁, ∑ t ∈ oddSquarefreeRange N₂, f s t := by
  calc
    _ = ∑ i ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ s ∈ quadraticDyadicDivisors N₁ i,
        ∑ j ∈ Finset.range (Nat.log 2 N₂ + 1), ∑ t ∈ quadraticDyadicDivisors N₂ j, f s t :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ s ∈ quadraticDyadicDivisors N₁ i,
        ∑ t ∈ oddSquarefreeRange N₂, f s t := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_congr rfl (fun s _ => quadratic_dyadic_divisors_sum N₂ (f s))
    _ = _ := quadratic_dyadic_divisors_sum N₁ _

 theorem quadratic_dyadic_divisor_family_bound (M N₁ N₂ i j : ℕ)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M (N₁ / 2 ^ i) K₁)
    (h₂ : QuadraticSieveBound M (N₂ / 2 ^ j) K₂) (a b : ℕ → ℂ) :
    (∑ s₁ ∈ quadraticDyadicDivisors N₁ i, ∑ s₂ ∈ quadraticDyadicDivisors N₂ j,
      ∑ m ∈ oddSquarefreeRange M, ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if s₁ ∣ n then a n else 0)
        (fun n => if s₂ ∣ n then b n else 0) m‖) ≤
      Real.sqrt (2 * K₁ * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
      Real.sqrt (2 * K₂ * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) := by
  have hs (N k s : ℕ) (h : s ∈ quadraticDyadicDivisors N k) :
      Squarefree s ∧ Odd s := by
    obtain ⟨hr, _⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hr).2.2, (Finset.mem_filter.mp hr).2.1⟩
  have hcut₁ : ∀ s ∈ quadraticDyadicDivisors N₁ i,
      QuadraticSieveBound M (N₁ / s) K₁ := by
    intro s hs'
    exact QuadraticSieveBound.mono_second (Nat.div_le_div_left
      (quadraticDyadicDivisors_bounds hs').1 (by positivity)) h₁
  have hcut₂ : ∀ s ∈ quadraticDyadicDivisors N₂ j,
      QuadraticSieveBound M (N₂ / s) K₂ := by
    intro s hs'
    exact QuadraticSieveBound.mono_second (Nat.div_le_div_left
      (quadraticDyadicDivisors_bounds hs').1 (by positivity)) h₂
  apply (quadratic_divisor_family_bound M N₁ N₂ _ _ K₁ K₂ hK₁ hK₂
    (hs N₁ i) (hs N₂ j) hcut₁ hcut₂ a b).trans
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast quadraticDyadicDivisors_card N₁ i)
        (by positivity)) (quadraticDivisorMoment_nonneg N₁ a)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast quadraticDyadicDivisors_card N₂ j)
        (by positivity)) (quadraticDivisorMoment_nonneg N₂ b)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDyadicSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDyadicDivisorMass (M N₁ N₂ D i j : ℕ) (a b : ℕ → ℂ) : ℝ :=
  ∑ s ∈ quadraticDyadicDivisors N₁ i, ∑ t ∈ quadraticDyadicDivisors N₂ j,
    if D < s * t ∧ s * t ≤ 2 * D then
      ∑ m ∈ oddSquarefreeRange M, ‖quadraticCoprimeBilinear N₁ N₂
        (fun n => if s ∣ n then a n else 0)
        (fun n => if t ∣ n then b n else 0) m‖ else 0

 theorem quadraticDyadicDivisorMass_nonneg (M N₁ N₂ D i j : ℕ) (a b : ℕ → ℂ) :
    0 ≤ quadraticDyadicDivisorMass M N₁ N₂ D i j a b := by
  apply Finset.sum_nonneg
  intro s _
  apply Finset.sum_nonneg
  intro t _
  split_ifs
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · rfl

 theorem quadratic_dyadic_divisor_mass_total (M N₁ N₂ D : ℕ) (a b : ℕ → ℂ) :
    (∑ i ∈ Finset.range (Nat.log 2 N₁ + 1), ∑ j ∈ Finset.range (Nat.log 2 N₂ + 1),
      quadraticDyadicDivisorMass M N₁ N₂ D i j a b) =
      ∑ z ∈ quadraticDivisorRangePairs N₁ N₂ D, ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticCoprimeBilinear N₁ N₂
          (fun n => if z.1 ∣ n then a n else 0)
          (fun n => if z.2 ∣ n then b n else 0) m‖ := by
  unfold quadraticDyadicDivisorMass
  rw [quadratic_dyadic_pair_sum]
  rw [quadraticDivisorRangePairs, Finset.sum_filter, Finset.product_eq_sprod,
    Finset.sum_product]

 theorem quadratic_positive_block_product_bounds {M N₁ N₂ D i j : ℕ} (a b : ℕ → ℂ)
    (h : 0 < quadraticDyadicDivisorMass M N₁ N₂ D i j a b) :
    D < 4 * (2 ^ i * 2 ^ j) ∧ 2 ^ i * 2 ^ j ≤ 2 * D := by
  have hw (s t : ℕ) : 0 ≤
      (if D < s * t ∧ s * t ≤ 2 * D then
        ∑ m ∈ oddSquarefreeRange M, ‖quadraticCoprimeBilinear N₁ N₂
          (fun n => if s ∣ n then a n else 0)
          (fun n => if t ∣ n then b n else 0) m‖ else 0) := by
    split_ifs
    · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · rfl
  obtain ⟨s, hs, hsum⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ =>
    Finset.sum_nonneg (fun t _ => hw s t))).mp h
  obtain ⟨t, ht, hp⟩ := (Finset.sum_pos_iff_of_nonneg (fun t _ => hw s t)).mp hsum
  have hd : D < s * t ∧ s * t ≤ 2 * D := by
    by_contra hd
    simp only [ite_eq_right hd, lt_self_iff_false] at hp
  obtain ⟨hsl, hsu⟩ := quadraticDyadicDivisors_bounds hs
  obtain ⟨htl, htu⟩ := quadraticDyadicDivisors_bounds ht
  have hlo := Nat.mul_le_mul hsl htl
  have hhi := Nat.mul_lt_mul_of_lt_of_lt hsu htu
  rw [pow_succ, pow_succ] at hhi
  constructor
  · nlinarith [hd.1]
  · exact hlo.trans hd.2

 theorem quadratic_divisor_block_selection (M N₁ N₂ D : ℕ) (a b : ℕ → ℂ)
    (hpos : 0 < ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) :
    ∃ i ≤ Nat.log 2 N₁, ∃ j ≤ Nat.log 2 N₂,
      0 < quadraticDyadicDivisorMass M N₁ N₂ D i j a b ∧
      D < 4 * (2 ^ i * 2 ^ j) ∧ 2 ^ i * 2 ^ j ≤ 2 * D ∧
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
      ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) *
        quadraticDyadicDivisorMass M N₁ N₂ D i j a b := by
  let J := (Finset.range (Nat.log 2 N₁ + 1)).product (Finset.range (Nat.log 2 N₂ + 1))
  let F : ℕ × ℕ → ℝ := fun z => quadraticDyadicDivisorMass M N₁ N₂ D z.1 z.2 a b
  have hJ : J.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image J F hJ
  have hsum : (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
      ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * F z := by
    calc
      _ ≤ ∑ w ∈ J, F w := by
        rw [show J = (Finset.range (Nat.log 2 N₁ + 1)).product
          (Finset.range (Nat.log 2 N₂ + 1)) from rfl,
          Finset.product_eq_sprod, Finset.sum_product]
        rw [quadratic_dyadic_divisor_mass_total]
        exact quadratic_divisor_range_triangle M N₁ N₂ D a b
      _ ≤ J.card • F z := Finset.sum_le_card_nsmul J F (F z) hmax
      _ = _ := by simp [J, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  have hblock : 0 < F z := by
    by_contra! hn
    have hz' : ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * F z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    exact (not_lt_of_ge (hsum.trans hz')) hpos
  obtain ⟨h₁, h₂⟩ := quadratic_positive_block_product_bounds a b hblock
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hz
  exact ⟨z.1, by have := Finset.mem_range.mp hi; omega,
    z.2, by have := Finset.mem_range.mp hj; omega, hblock, h₁, h₂, hsum⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticBilinearComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_dyadic_divisor_mass_bound (M N₁ N₂ D i j : ℕ)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : QuadraticSieveBound M (N₁ / 2 ^ i) K₁)
    (h₂ : QuadraticSieveBound M (N₂ / 2 ^ j) K₂) (a b : ℕ → ℂ) :
    quadraticDyadicDivisorMass M N₁ N₂ D i j a b ≤
      Real.sqrt (2 * K₁ * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
      Real.sqrt (2 * K₂ * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) := by
  apply le_trans _ (quadratic_dyadic_divisor_family_bound M N₁ N₂ i j
    K₁ K₂ hK₁ hK₂ h₁ h₂ a b)
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · rfl
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

 theorem quadratic_bilinear_comparison (M N₁ N₂ D : ℕ) (a b : ℕ → ℂ)
    (hpos : 0 < ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) :
    ∃ i ≤ Nat.log 2 N₁, ∃ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) ∧ 2 ^ i * 2 ^ j ≤ 2 * D ∧
      ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ →
      QuadraticSieveBound M (N₁ / 2 ^ i) K₁ →
      QuadraticSieveBound M (N₂ / 2 ^ j) K₂ →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
      ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) *
        (Real.sqrt (2 * K₁ * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
          Real.sqrt (2 * K₂ * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b)) := by
  obtain ⟨i, hi, j, hj, _, hD₁, hD₂, hb⟩ := quadratic_divisor_block_selection
    M N₁ N₂ D a b hpos
  refine ⟨i, hi, j, hj, hD₁, hD₂, ?_⟩
  intro K₁ K₂ hK₁ hK₂ h₁ h₂
  exact hb.trans (mul_le_mul_of_nonneg_left
    (quadratic_dyadic_divisor_mass_bound M N₁ N₂ D i j K₁ K₂ hK₁ hK₂ h₁ h₂ a b)
    (by positivity))

 theorem quadratic_bilinear_comparison_epsilon (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N₁ N₂ D : ℕ, ∀ a b : ℕ → ℂ,
    (0 < ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) →
    ∃ i ≤ Nat.log 2 N₁, ∃ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) ∧ 2 ^ i * 2 ^ j ≤ 2 * D ∧
      ∀ K₁ K₂ : ℝ, 0 ≤ K₁ → 0 ≤ K₂ →
      QuadraticSieveBound M (N₁ / 2 ^ i) K₁ →
      QuadraticSieveBound M (N₂ / 2 ^ j) K₂ →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticDivisorBilinear N₁ N₂ d a b m‖) ≤
      ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) *
        (Real.sqrt (2 * K₁ * (2 ^ i : ℕ) *
          (C * (N₁ : ℝ) ^ ε * quadraticSieveEnergy N₁ a)) *
        Real.sqrt (2 * K₂ * (2 ^ j : ℕ) *
          (C * (N₂ : ℝ) ^ ε * quadraticSieveEnergy N₂ b))) := by
  obtain ⟨C, hC, hc⟩ := quadratic_divisor_moment_bound ε hε
  refine ⟨C, hC, ?_⟩
  intro M N₁ N₂ D a b hp
  obtain ⟨i, hi, j, hj, hD₁, hD₂, hb⟩ := quadratic_bilinear_comparison M N₁ N₂ D a b hp
  refine ⟨i, hi, j, hj, hD₁, hD₂, ?_⟩
  intro K₁ K₂ hK₁ hK₂ h₁ h₂
  apply (hb K₁ K₂ hK₁ hK₂ h₁ h₂).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hc N₁ a) (by positivity))
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hc N₂ b) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDyadicCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem quadratic_dyadic_count_bound (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤
      (1 + (ε * Real.log 2)⁻¹) * (N : ℝ) ^ ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast hN) hε.le
  have hb := Real.natLog_le_logb N 2
  change (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 at hb
  calc
    _ = (Nat.log 2 N : ℝ) + 1 := by push_cast; rfl
    _ ≤ Real.log (N : ℝ) / Real.log 2 + 1 := by linarith
    _ ≤ ((N : ℝ) ^ ε / ε) / Real.log 2 + (N : ℝ) ^ ε :=
      (add_le_add) (div_le_div_of_nonneg_right (Real.log_natCast_le_rpow_div N hε) hl.le) hp
    _ = _ := by field_simp; ring

 theorem quadratic_dyadic_pair_count_bound (ε : ℝ) (hε : 0 < ε)
    (N₁ N₂ : ℕ) (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) :
    ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) ≤
      (1 + (ε * Real.log 2)⁻¹) ^ 2 * ((N₁ : ℝ) * N₂) ^ ε := by
  have hh := mul_le_mul (quadratic_dyadic_count_bound ε hε N₁ hN₁)
    (quadratic_dyadic_count_bound ε hε N₂ hN₂) (by positivity)
    (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
  simp only [Nat.cast_add, Nat.cast_one] at hh ⊢
  apply hh.trans_eq
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDivisorDyadicPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

noncomputable def quadraticDivisorDyadicBlock (Q j : ℕ) : Finset ℕ :=
  (Finset.Icc 2 Q).filter (fun d => Nat.log 2 (d - 1) = j)

theorem quadraticDivisorDyadicBlock_subset (Q j : ℕ) :
    quadraticDivisorDyadicBlock Q j ⊆ Finset.Ioc (2 ^ j) (2 * 2 ^ j) := by
  intro d hd
  obtain ⟨hd, hj⟩ := Finset.mem_filter.mp hd
  have hd₂ := (Finset.mem_Icc.mp hd).1
  have hn : d - 1 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hn
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d - 1)
  rw [hj] at hlo hhi
  rw [pow_succ] at hhi
  apply Finset.mem_Ioc.mpr
  omega

theorem quadratic_divisor_dyadic_sum {R : Type*} [AddCommMonoid R] (Q : ℕ) (F : ℕ → R) :
    (∑ j ∈ Finset.range (Nat.log 2 Q + 1),
      ∑ d ∈ quadraticDivisorDyadicBlock Q j, F d) = ∑ d ∈ Finset.Icc 2 Q, F d := by
  simp only [quadraticDivisorDyadicBlock, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hle : Nat.log 2 (d - 1) < Nat.log 2 Q + 1 := by
    have hh := Nat.log_mono_right (b := 2)
      (show d - 1 ≤ Q by have := (Finset.mem_Icc.mp hd).2; omega)
    omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hle, ite_true]

theorem quadratic_divisor_sum_one_blocks {R : Type*} [AddCommMonoid R]
    {Q : ℕ} (hQ : 1 ≤ Q) (F : ℕ → R) :
    (∑ d ∈ Finset.Icc 1 Q, F d) = F 1 +
      ∑ j ∈ Finset.range (Nat.log 2 Q + 1), ∑ d ∈ quadraticDivisorDyadicBlock Q j, F d := by
  rw [quadratic_divisor_dyadic_sum]
  have hmem : 1 ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩
  have heq : (Finset.Icc 1 Q).erase 1 = Finset.Icc 2 Q := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← heq, Finset.add_sum_erase _ _ hmem]

theorem quadratic_divisor_sum_blocks_bound {Q : ℕ} (hQ : 1 ≤ Q)
    (F : ℕ → ℂ) (T : ℕ → ℝ)
    (hblocks : ∀ j < Nat.log 2 Q + 1,
      (∑ d ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), ‖F d‖) ≤ T j) :
    ‖∑ d ∈ Finset.Icc 1 Q, F d‖ ≤ ‖F 1‖ + ∑ j ∈ Finset.range (Nat.log 2 Q + 1), T j := by
  rw [quadratic_divisor_sum_one_blocks hQ]
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  apply (norm_sum_le _ _).trans
  apply le_trans _ (hblocks j (Finset.mem_range.mp hj))
  exact Finset.sum_le_sum_of_subset_of_nonneg (quadraticDivisorDyadicBlock_subset Q j)
    (fun d _ _ => norm_nonneg _)

end Ostmann

end OAI

end
