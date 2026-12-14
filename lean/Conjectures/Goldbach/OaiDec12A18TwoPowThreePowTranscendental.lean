import Mathlib
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
/-
Adapted from OpenAI/math, Apache-2.0 (see LICENSE)
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
The following specialization argument uses MixedTate/Four and FourSpec.
It is recast over the published B12 statement and version 4.36.
-/
namespace DeskOli1020

noncomputable section

def FourExponentials : Prop :=
  (∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j))) ∧
  (∀ x y : Fin 2 → ℂ, LinearIndependent (algebraicClosure ℚ ℂ) x → LinearIndependent (algebraicClosure ℚ ℂ) y →
    ∃ i j, x i * y j ∉ Submodule.span (algebraicClosure ℚ ℂ) (insert 1 {z | Complex.exp z ∈ (algebraicClosure ℚ ℂ)}))

variable {K : Type} [Field K] [Algebra K ℂ] {ι : Type}
variable {v : ι → ℂ} (h : AlgebraicIndependent K v)

open MvPolynomial

variable {a b c d : ℂ}
variable (ha : a ∈ Submodule.span K (insert 1 (Set.range v)))
    (hb : b ∈ Submodule.span K (insert 1 (Set.range v)))
    (hc : c ∈ Submodule.span K (insert 1 (Set.range v)))
    (hd : d ∈ Submodule.span K (insert 1 (Set.range v)))
    (eqn : a*d = b*c)

include h ha hb hc hd eqn in
private theorem specialize (f : ℂ →ₗ[K] ℂ) :
    f a * f d = f b * f c := by
  have aux (g : ℂ →ₗ[K] ℂ) (hg : g 1 ≠ 0) : g a * g d = g b * g c := by
    let w i := g (v i) / g 1
    have lift {x} (hx : x ∈ Submodule.span K (insert 1 (Set.range v))) :
        ∃ P : MvPolynomial ι K, aeval v P = x ∧ aeval w P * g 1 = g x := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        rcases hx with rfl | ⟨i,rfl⟩
        · exact ⟨1, by simp⟩
        · exact ⟨X i, aeval_X _ _, by rw [aeval_X]; exact div_mul_cancel₀ _ hg⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨P,hP,kP⟩ := hx
        obtain ⟨Q,hQ,kQ⟩ := hy
        exact ⟨P+Q, by rw [map_add, hP, hQ], by rw [map_add, add_mul, kP, kQ, map_add]⟩
      | smul r x _ hx =>
        obtain ⟨P,hP,kP⟩ := hx
        exact ⟨r • P, by rw [map_smul, hP], by rw [map_smul, smul_mul_assoc, kP, map_smul]⟩
    obtain ⟨A,hA,kA⟩ := lift ha
    obtain ⟨B,hB,kB⟩ := lift hb
    obtain ⟨C,hC,kC⟩ := lift hc
    obtain ⟨D,hD,kD⟩ := lift hd
    have e : A*D = B*C := h (by rw [map_mul, map_mul, hA, hB, hC, hD]; exact eqn)
    rw [← kA, ← kB, ← kC, ← kD, mul_mul_mul_comm, ← map_mul, e, map_mul]
    ring
  by_cases hz : f 1 = 0
  · have h1 := aux (f + LinearMap.id) (by simp [hz])
    have h2 := aux (f - LinearMap.id) (by simp [hz])
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply] at h1 h2
    linear_combination (h1 + h2) / 2 - eqn
  exact aux f hz

include h in
private theorem rectangle (x y : Fin 2 → ℂ) (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) :
    ∃ i j, x i * y j ∉ Submodule.span K (insert 1 (Set.range v)) := by
  by_contra! hall
  let z i j := x i * y j
  let S := Submodule.span K {z 1 1}
  obtain ⟨T, ht⟩ := S.exists_isCompl
  let f := T.projection S ht.symm
  have hf (x) : f x = 0 ↔ x ∈ S := by simp [f]
  have e := specialize h (hall 1 1) (hall 0 1) (hall 1 0) (hall 0 0) (by ring) f
  rw [(hf _).mpr (Submodule.mem_span_singleton_self _), zero_mul, eq_comm, mul_eq_zero,
    hf, hf] at e
  simp only [S, z, Submodule.mem_span_singleton] at e
  rcases e with ⟨q,hq⟩ | ⟨q,hq⟩
  · exact (linearIndependent_fin2.mp hx).2 q (mul_right_cancel₀ (hy.ne_zero 1)
      ((smul_mul_assoc q _ _).trans hq))
  · exact (linearIndependent_fin2.mp hy).2 q (mul_left_cancel₀ (hx.ne_zero 1)
      ((mul_smul_comm q _ _).trans hq))

theorem stepGold : (by
  classical
  exact
    ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ (algebraicClosure ℚ ℂ)) →
          LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) → FourExponentials := by
  intro logs
  let L := {z | Complex.exp z ∈ (algebraicClosure ℚ ℂ)}
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℚ L
  have ai := logs _ _ (fun i => hb i.2) hi
  constructor
  · intro x y hx hy
    obtain ⟨i,j,h⟩ := rectangle (ai.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective) x y hx hy
    rw [Subtype.range_coe_subtype] at h
    refine ⟨i,j,fun e => h ?_⟩
    apply Submodule.span_mono (Set.subset_insert _ b)
    rw [hs]
    exact Submodule.subset_span (show x i * y j ∈ L from mem_algebraicClosure_iff.mpr e)
  · intro x y hx hy
    obtain ⟨i,j,h⟩ := rectangle ai x y hx hy
    rw [Subtype.range_coe_subtype] at h
    have incl : Submodule.span (algebraicClosure ℚ ℂ) (insert 1 L) ≤ Submodule.span (algebraicClosure ℚ ℂ) (insert 1 b) := by
      rw [Submodule.span_le]
      rintro _ (rfl|hz)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · apply Submodule.span_mono (Set.subset_insert _ b)
        apply Submodule.span_le_restrictScalars ℚ (algebraicClosure ℚ ℂ)
        rw [hs]
        exact Submodule.subset_span hz
    exact ⟨i,j,fun e => h (incl e)⟩


end
-- Additional adapted modules for the last consequence are Shared/PrimeLogs,
-- Shared/TatePeriod and Exponential/FourExponentials.
noncomputable section
open Complex
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I
@[simp] lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
@[simp] lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I
variable {ι : Type*} {ℓ : ι → ℂ}


theorem linearIndependent_tatePeriod_iff :
    LinearIndependent ℚ (fun i : Option ι => i.elim tatePeriod ℓ) ↔
    ∀ (n : ι → ℤ) (s : Finset ι), ∏ i ∈ s, exp (ℓ i) ^ n i = 1 → ∀ i ∈ s, n i = 0 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  constructor
  · intro h n s he i hi
    simp only [← exp_int_mul, ← exp_sum] at he
    obtain ⟨z,hz⟩ := exp_eq_one_iff.mp he
    exact linearIndependent_iff'.mp h (Finset.insertNone s) (fun o => o.elim (-z) n)
      (by simp [Finset.sum_insertNone, hz, tatePeriod]) (some i) (by simpa)
  intro h
  rw [linearIndependent_iff'']
  intro s n hns he
  have sub : s ⊆ Finset.insertNone (Finset.eraseNone s) := by
    rw [Finset.insertNone_eraseNone]
    exact Finset.subset_insert ..
  rw [Finset.sum_subset sub (by intro i _ hi; rw [hns i hi, zero_smul]),
    Finset.sum_insertNone] at he
  simp only [Option.elim_none, Option.elim_some, zsmul_eq_mul] at he
  have hz := h (fun i => n (some i)) (Finset.eraseNone s)
    (by simpa [exp_add, exp_sum, exp_int_mul] using congrArg exp he)
  rintro (_ | i)
  · rw [Finset.sum_eq_zero (by intro i hi; simp [hz i hi])] at he
    simpa using he
  by_cases hi : some i ∈ s
  · exact hz i (by simpa)
  exact hns _ hi


/-- Natural logarithm of a prime. -/
def primeLog (p : Nat.Primes) : ℂ := ↑(Real.log (p.val : ℝ))

@[simp] theorem exp_primeLog (p : Nat.Primes) : exp (primeLog p) = p.val := by
  rw [primeLog, ← ofReal_exp, Real.exp_log (by exact_mod_cast p.prop.pos)]
  norm_cast

private theorem vp_prod (p : Nat.Primes) (s : Finset ι) (a : ι → ℚ) (ha : ∀ i, a i ≠ 0) :
    padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicValRat.mul (ha i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ha j), ih]

theorem prime_mult_independent (n : Nat.Primes → ℤ) (s : Finset Nat.Primes)
    (h : ∏ p ∈ s, (p.val : ℂ) ^ n p = 1) : ∀ p ∈ s, n p = 0 := by
  have h' : ∏ p ∈ s, (p.val : ℚ) ^ n p = 1 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    exact h
  intro p hp
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  have := congrArg (padicValRat p.val) h'
  rw [vp_prod p s _ (fun q => zpow_ne_zero _ (by exact_mod_cast q.prop.ne_zero)),
    padicValRat.one] at this
  simp only [padicValRat.zpow] at this

  rw [Finset.sum_eq_single_of_mem p hp, padicValRat.self p.prop.one_lt, mul_one] at this
  · exact this
  · intro q _ hq
    let : Fact (Nat.Prime q.val) := ⟨q.prop⟩
    have ne : p.val ≠ q.val := mt Subtype.ext hq.symm
    simp [multiplicity_primes ne]

theorem linearIndependent_tatePeriod_primeLog :
    LinearIndependent ℚ (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) := by
  rw [linearIndependent_tatePeriod_iff]
  simp only [exp_primeLog]
  exact prime_mult_independent


theorem two_pow_three_pow_transcendental (four_exponentials_conjecture : (by
  classical
  exact
    ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ)
        (h1 : LinearIndependent ℚ x) (h2 : LinearIndependent ℚ y), ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j)))) (t : ℝ) (h : Irrational t) :
    Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ) := by
  let p : Fin 2 → Nat.Primes := ![⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩]
  have hp : Function.Injective p := by
    intro i j hij
    have he := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [p] at he
  have hx : LinearIndependent ℚ (primeLog ∘ p) :=
    linearIndependent_tatePeriod_primeLog.comp (some ∘ p) (Option.some_injective _ |>.comp hp)
  have hy : LinearIndependent ℚ ![(t : ℂ), 1] := by
    refine linearIndependent_fin2.mpr ⟨one_ne_zero, ?_⟩
    intro q hq
    change q • (1 : ℂ) = (t : ℂ) at hq
    apply h
    refine ⟨q, Complex.ofReal_injective ?_⟩
    simpa [Rat.smul_def] using hq
  obtain ⟨i, j, hij⟩ := four_exponentials_conjecture _ _ hx hy
  fin_cases j
  · change Transcendental ℚ (Complex.exp (primeLog (p i) * (t : ℂ))) at hij
    have ht : Transcendental ℚ (((p i).val : ℝ) ^ t) := by
      apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
      change Transcendental ℚ ((((p i).val : ℝ) ^ t : ℝ) : ℂ)
      rw [Real.rpow_def_of_pos (by exact_mod_cast (p i).prop.pos), Complex.ofReal_exp,
        Complex.ofReal_mul]
      exact hij
    fin_cases i
    · left
      simpa [p] using ht
    · right
      simpa [p] using ht
  · change Transcendental ℚ (Complex.exp (primeLog (p i) * 1)) at hij
    rw [mul_one, exp_primeLog] at hij
    exact (hij (isAlgebraic_natCast _)).elim


end

end DeskOli1020

theorem Conjectures.Goldbach.OaiDec12A18TwoPowThreePowTranscendental : (by
  classical
  exact
    ∀ (t : ℝ) (h : Irrational t), Transcendental ℚ (2 ^ t : ℝ) ∨ Transcendental ℚ (3 ^ t : ℝ)) := by
  exact DeskOli1020.two_pow_three_pow_transcendental (DeskOli1020.stepGold Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms).1
