import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.FixedModulusZeroClassSquare
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics






































































namespace AquilaHinge

/-- The correction Euler coefficient at a positive prime power. The
factor is geometric after its first term. -/
noncomputable def correction (excluded : Bool) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (if excluded then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ - ((p : ℝ) - 1)⁻¹) *
      ((p : ℝ)⁻¹)^j

noncomputable def kernel (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -((p : ℝ)⁻¹)
  | _ + 2 => 0

/-- Convolution with the two nonzero coefficients of the local Möbius
factor recovers the coprime Möbius–totient factor at exponent one,
and cancels identically at higher exponents. -/
theorem primePower (excluded : Bool) (p : ℕ) (j : ℕ) :
    correction excluded p (j+1) + kernel p 1 * correction excluded p j =
      if j = 0 ∧ excluded = false then -((p : ℝ)-1)⁻¹ else 0 := by
  cases j with
  | zero => cases excluded <;> simp [correction,kernel]; ring
  | succ j => simp only [correction,kernel,Nat.succ_ne_zero,false_and,ite_false,pow_succ]; ring

/-- For a general geometric correction attached to an ordinary prime,
its local mass is the factor in the twin-prime Euler product. -/
theorem unexcluded_mass {p : ℕ} (hp : 1 < p) :
    1 + ((p : ℝ)⁻¹ - ((p : ℝ)-1)⁻¹) / (1-(p : ℝ)⁻¹) =
      1 - 1 / ((p : ℝ)-1)^2 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hm0 : (p:ℝ)-1 ≠ 0 := by linarith
  have hd : 1-(p:ℝ)⁻¹ ≠ 0 := by
    intro he
    have he' : (p:ℝ) * (1-(p:ℝ)⁻¹) = 0 := by rw [he,mul_zero]
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp0] at he'
    exact hm0 he'
  field_simp
  ring

theorem excluded_mass {p : ℕ} (hp : 1 < p) :
    1 + (p : ℝ)⁻¹ / (1-(p : ℝ)⁻¹) = (p:ℝ) / ((p:ℝ)-1) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hm0 : (p:ℝ)-1 ≠ 0 := by linarith
  have hd : 1-(p:ℝ)⁻¹ ≠ 0 := by
    intro he
    have he' : (p:ℝ) * (1-(p:ℝ)⁻¹) = 0 := by rw [he,mul_zero]
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp0] at he'
    exact hm0 he'
  field_simp
  ring

theorem oddPrime_ratio {p : ℕ} (hp : 2 < p) :
    (((p : ℝ) / ((p : ℝ)-1))) / (1 - 1/((p : ℝ)-1)^2) =
      ((p : ℝ)-1)/((p : ℝ)-2) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ)-2 ≠ 0 := by linarith
  have h3 : 1 - 1 / ((p:ℝ)-1)^2 ≠ 0 := by
    intro he
    have hh : ((p:ℝ)-1)^2 = 1 := by
      have hh' : 1 / ((p:ℝ)-1)^2 = 1 := by linarith only [he]
      exact by simpa using ((div_eq_iff (pow_ne_zero 2 h1)).mp hh').symm
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  apply (div_eq_iff h3).2
  field_simp [h1,h2]
  ring

end AquilaHinge






open scoped BigOperators

namespace AquilaHinge
open ArithmeticFunction

noncomputable def mobiusKernel : ArithmeticFunction ℝ where
  toFun n := (moebius n : ℝ) / (n : ℝ)
  map_zero' := by simp

noncomputable def sievedCoefficient (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime N then (moebius n : ℝ)/(n.totient : ℝ) else 0
  map_zero' := by simp

noncomputable def correctionSequence (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod
    (fun p k => correction (decide (p ∣ N)) p k)
  map_zero' := by simp

theorem correctionSequence_apply_prime_pow (N p k : ℕ) (hp : p.Prime) :
    correctionSequence N (p^k) = correction (decide (p ∣ N)) p k := by
  change (if p^k = 0 then 0 else (p^k).factorization.prod _) = _
  rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  rfl

theorem correctionSequence_mult (N : ℕ) : (correctionSequence N).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [correctionSequence], ?_⟩
  intro m n hm hn hcop
  change (if m*n = 0 then 0 else (m*n).factorization.prod _) =
    (if m = 0 then 0 else m.factorization.prod _) * (if n = 0 then 0 else n.factorization.prod _)
  rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.factorization_mul_of_coprime hcop,
    Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]

theorem mobiusKernel_mult : mobiusKernel.IsMultiplicative := by
  refine ⟨by simp [mobiusKernel], ?_⟩
  intro m n hcop
  change (moebius (m*n) : ℝ) / ((m*n : ℕ) : ℝ) = _
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  rfl

theorem sievedCoefficient_mult (N : ℕ) : (sievedCoefficient N).IsMultiplicative := by
  refine ⟨by simp [sievedCoefficient], ?_⟩
  intro m n hcop
  change (if (m*n).Coprime N then (moebius (m*n) : ℝ)/((m*n).totient : ℝ) else 0) =
    (if m.Coprime N then (moebius m : ℝ)/(m.totient : ℝ) else 0) *
    (if n.Coprime N then (moebius n : ℝ)/(n.totient : ℝ) else 0)
  by_cases hm : m.Coprime N
  · by_cases hn : n.Coprime N
    · have hmn : (m*n).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩
      simp only [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn]
      rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.totient_mul hcop,
        Nat.cast_mul, mul_div_mul_comm]
    · have hmn : ¬ (m*n).Coprime N := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
      simp only [ite_eq_right hmn, ite_eq_right hn, mul_zero]
  · have hmn : ¬ (m*n).Coprime N := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [ite_eq_right hmn, ite_eq_right hm, zero_mul]

private theorem mobiusKernel_apply_prime_pow {p k : ℕ} (hp : p.Prime) :
    mobiusKernel (p^k) = kernel p k := by
  rcases k with _ | _ | k
  · simp [mobiusKernel, kernel]
  · simp [mobiusKernel, kernel, moebius_apply_prime hp, neg_div, one_div]
  · simp [mobiusKernel, kernel, moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
      show k+2 ≠ 1 by omega]

theorem correctionConvolution (N : ℕ) : mobiusKernel * correctionSequence N = sievedCoefficient N := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (mobiusKernel_mult.mul (correctionSequence_mult N)) _ (sievedCoefficient_mult N)).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero]
    exact (mobiusKernel_mult.mul (correctionSequence_mult N)).map_one.trans
      (sievedCoefficient_mult N).map_one.symm
  | succ j =>
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d e => mobiusKernel d * correctionSequence N e), Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_range_succ']
    have hsingle : (∑ r ∈ Finset.range (j+1),
        mobiusKernel (p^(r+1)) * correctionSequence N (p^(j+1)/p^(r+1))) =
        mobiusKernel p * correctionSequence N (p^j) := by
      rw [Finset.sum_eq_single 0]
      · simp only [zero_add, pow_one]
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      · intro r _ hr
        rw [mobiusKernel_apply_prime_pow hp, show r+1 = (r-1)+2 by omega]
        simp [kernel]
      · simp
    have hb : mobiusKernel p = kernel p 1 := by
      simpa only [pow_one] using (mobiusKernel_apply_prime_pow (k := 1) hp)
    rw [hsingle, pow_zero, Nat.div_one, mobiusKernel_mult.map_one, one_mul, hb,
      correctionSequence_apply_prime_pow _ _ _ hp, correctionSequence_apply_prime_pow _ _ _ hp]
    rw [add_comm, primePower]
    have hcop : (p^(j+1)).Coprime N ↔ ¬ p ∣ N :=
      (Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).trans hp.coprime_iff_not_dvd
    by_cases hd : p ∣ N
    · simp [sievedCoefficient, hcop, hd]
    · cases j with
      | zero =>
        have hR : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := Nat.cast_sub hp.one_le
        simp [sievedCoefficient, hd, hp.coprime_iff_not_dvd, Nat.totient_prime hp, hR,
          moebius_apply_prime hp, neg_div, one_div]
      | succ j =>
        simp [sievedCoefficient, hd, hcop, moebius_apply_prime_pow hp (by omega : j+1+1 ≠ 0)]

end AquilaHinge








open scoped BigOperators

namespace AquilaHinge

private noncomputable def firstCorrection (b : Bool) (p : ℕ) : ℝ :=
  if b then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹

theorem correctionHasSum (b : Bool) {p : ℕ} (hp : 1 < p) :
    HasSum (correction b p) (1 + firstCorrection b p / (1-(p:ℝ)⁻¹)) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hq : ‖(p:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp0.le), inv_lt_one_iff₀]
    exact Or.inr hp'
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (firstCorrection b p)
  have h' : HasSum (fun k : ℕ => correction b p (k+1))
      (firstCorrection b p * (1-(p:ℝ)⁻¹)⁻¹) := h
  have hh := (hasSum_nat_add_iff (f := correction b p) 1).1 h'
  simpa [Finset.sum_range_one, correction, div_eq_mul_inv, add_comm] using hh

theorem correctionAbsHasSum (b : Bool) {p : ℕ} (hp : 1 < p) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => |correction b p k| * ((p:ℝ)^k)^β)
      (1 + |firstCorrection b p| * (p:ℝ)^β / (1-(p:ℝ)^(β-1))) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hq : ‖(p:ℝ)^(β-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp0.le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ)
  let w (k : ℕ) := |correction b p k| * ((p:ℝ)^k)^β
  have heq (k : ℕ) :
      w (k+1) = (|firstCorrection b p| * (p:ℝ)^β)*((p:ℝ)^(β-1))^k := by
    change |firstCorrection b p * ((p:ℝ)⁻¹)^k| * ((p:ℝ)^(k+1))^β = _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) _), pow_succ,
      Real.mul_rpow (pow_nonneg hp0.le _) hp0.le, ← Real.rpow_natCast_mul hp0.le,
      ← Real.rpow_natCast ((p:ℝ)⁻¹) k, ← Real.rpow_natCast ((p:ℝ)^(β-1)) k,
      ← Real.rpow_neg_one (p:ℝ), ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le]
    rw [show (β-1)*(k:ℝ) = (k:ℝ)*β+((-1:ℝ)*(k:ℝ)) by ring, Real.rpow_add hp0]
    ring
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left
    (|firstCorrection b p| * (p:ℝ)^β)
  have h' : HasSum (fun k : ℕ => w (k+1))
      ((|firstCorrection b p| * (p:ℝ)^β) * (1-(p:ℝ)^(β-1))⁻¹) := by
    simpa only [heq] using h
  have hh := (hasSum_nat_add_iff (f := w) 1).1 h'
  simpa [w, Finset.sum_range_one, correction, div_eq_mul_inv, add_comm] using hh

end AquilaHinge






open scoped BigOperators

namespace AquilaHinge

private theorem summableOfPrimeProduct (w : ℕ → ℝ) (B : ℝ)
    (h0 : w 0 = 0) (hnonneg : ∀ n, 0 ≤ w n) (h1 : w 1 = 1)
    (hmul : ∀ {m n}, m.Coprime n → w (m*n) = w m*w n)
    (hlocal : ∀ {p}, p.Prime → Summable (fun k : ℕ => w (p^k)))
    (hprod : ∀ s : Finset ℕ, (∏ p ∈ s.filter Nat.Prime, ∑' k : ℕ, w (p^k)) ≤ B) :
    Summable w ∧ (∑' n : ℕ, w n) ≤ B := by
  have hs (t : Finset ℕ) : ∑ n ∈ t, w n ≤ B := by
    classical
    let t₀ := t.erase 0
    let s := t₀.biUnion Nat.primeFactors
    have hfac (n : t₀) : (n:ℕ) ∈ Nat.factoredNumbers s := by
      have hmem := Finset.mem_erase.mp n.property
      refine Nat.mem_factoredNumbers.mpr ⟨hmem.1, ?_⟩
      intro p hp
      apply Finset.mem_biUnion.mpr
      exact ⟨n, n.property, by simpa using hp⟩
    let e : t₀ ↪ Nat.factoredNumbers s :=
      ⟨fun n => ⟨n, hfac n⟩, fun _ _ h => Subtype.ext (congrArg (fun n : Nat.factoredNumbers s => (n:ℕ)) h)⟩
    have hh := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      h1 hmul (fun hp => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hlocal hp)
      s
    have he : (∑ n ∈ t, w n) = (∑ n ∈ t₀, w n) := by
      apply (Finset.sum_subset (Finset.erase_subset 0 t) _).symm
      intro n hn ht
      have h : n = 0 := by
        by_contra hn0
        exact ht (Finset.mem_erase.mpr ⟨hn0, hn⟩)
      simpa only [h] using h0
    calc
      _ = ∑ n ∈ t₀.attach.map e, w (n:ℕ) := by
        rw [he, Finset.sum_map]
        exact (Finset.sum_attach t₀ w).symm
      _ ≤ ∑' n : Nat.factoredNumbers s, w n :=
        Summable.sum_le_tsum (t₀.attach.map e) (fun n _ => hnonneg n) hh.2.summable
      _ ≤ _ := hh.2.tsum_eq.trans_le (hprod s)
  exact ⟨summable_of_sum_le hnonneg hs, (summable_of_sum_le hnonneg hs).tsum_le_of_sum_le hs⟩

end AquilaHinge






namespace AquilaHinge

open scoped BigOperators

noncomputable def excludedWeight (δ : ℝ) (p : ℕ) : ℝ :=
  (1 - (p:ℝ)^(-δ))⁻¹

theorem excludedWeight_ge_one {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 1 < p) :
    1 ≤ excludedWeight δ p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hlt : (p:ℝ)^(-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp' (neg_lt_zero.mpr hδ)
  unfold excludedWeight
  rw [one_le_inv₀ (sub_pos.mpr hlt)]
  linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-δ)]

/-- The product over excluded primes grows more slowly than any fixed
positive power of the modulus. The small-prime contribution is fixed. -/
theorem excludedProduct (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∏ p ∈ N.primeFactors, excludedWeight δ p ≤ C*(N:ℝ)^η := by
  classical
  obtain ⟨P,hP⟩ := exists_nat_gt (max ((2:ℝ)^(1/δ)) ((2:ℝ)^(1/η)))
  let C : ℝ := ∏ p ∈ (Finset.range P).filter Nat.Prime, excludedWeight δ p
  have hC : 0 < C := by
    unfold C
    refine Finset.prod_pos fun p hp => lt_of_lt_of_le zero_lt_one ?_
    exact excludedWeight_ge_one hδ (Finset.mem_filter.mp hp).2.one_lt
  refine ⟨C,hC,?_⟩
  intro N hN
  have hlarge (p : ℕ) (hp : P ≤ p) : excludedWeight δ p ≤ (p:ℝ)^η := by
    have hp' : (P:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    have h₂δ : (2:ℝ)^(1/δ) ≤ p := (le_max_left _ _).trans (hP.le.trans hp')
    have h₂η : (2:ℝ)^(1/η) ≤ p := (le_max_right _ _).trans (hP.le.trans hp')
    have hl (v : ℝ) (hv : 0 < v) (hv' : (2:ℝ)^(1/v) ≤ p) : (2:ℝ) ≤ (p:ℝ)^v := by
      have hx := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/v)) hv' hv.le
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), one_div, inv_mul_cancel₀ hv.ne',
        Real.rpow_one] at hx
      exact hx
    have hh := hl δ hδ h₂δ
    have hpow : (p:ℝ)^(-δ) ≤ 1/2 := by
      rw [Real.rpow_neg (Nat.cast_nonneg p), ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hh
    have hD : 0 < 1 - (p:ℝ)^(-δ) := by linarith
    have hinv : excludedWeight δ p ≤ 2 := by
      unfold excludedWeight
      rw [← one_div]
      exact (div_le_iff₀ hD).2 (by linarith)
    exact hinv.trans (hl η hη h₂η)
  let S := N.primeFactors.filter (fun p => p < P)
  let T := N.primeFactors.filter (fun p => ¬ p < P)
  have hsmall : (∏ p ∈ S, excludedWeight δ p) ≤ C := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,Nat.prime_of_mem_primeFactors hm⟩
    · intro p hp
      exact zero_le_one.trans (excludedWeight_ge_one hδ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt)
    · intro p hp _
      exact excludedWeight_ge_one hδ (Finset.mem_filter.mp hp).2.one_lt
  have hratio : (∏ p ∈ T, excludedWeight δ p) ≤ ∏ p ∈ T, (p:ℝ)^η := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact zero_le_one.trans (excludedWeight_ge_one hδ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt)
    · intro p hp
      exact hlarge p (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hprod : (∏ p ∈ T, p) ≤ N := by
    apply Nat.le_of_dvd (by omega)
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd N)
  have hpower : (∏ p ∈ T, (p:ℝ)^η) ≤ (N:ℝ)^η := by
    rw [Real.finsetProd_rpow T (fun n => (n:ℝ)) (fun n _ => Nat.cast_nonneg n) η, ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod) hη.le
  calc
    _ = (∏ p ∈ S, excludedWeight δ p)*(∏ p ∈ T, excludedWeight δ p) :=
      (Finset.prod_filter_mul_prod_filter_not N.primeFactors
        (fun p => p < P) (excludedWeight δ)).symm
    _ ≤ C*(N:ℝ)^η := by
      apply mul_le_mul hsmall (hratio.trans hpower) _ hC.le
      refine Finset.prod_nonneg fun p hp => ?_
      exact zero_le_one.trans (excludedWeight_ge_one hδ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt)

end AquilaHinge





namespace AquilaHinge

open scoped BigOperators

noncomputable def ordinaryExtra (β : ℝ) (p : ℕ) : ℝ :=
  (p:ℝ)^β / ((p:ℝ)*((p:ℝ)-1)*(1-(p:ℝ)^(β-1)))

theorem ordinaryWeight (β : ℝ) (hβ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, (1 + ordinaryExtra β p) ≤ C := by
  let a : ℝ := 1 - (2:ℝ)^(β-1)
  have ha : 0 < a := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hterm (p : ℕ) (hp : 2 ≤ p) :
      0 ≤ ordinaryExtra β p ∧ ordinaryExtra β p ≤ (2/a)*(p:ℝ)^(β-2) := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    have hr : (p:ℝ)^(β-1) ≤ (2:ℝ)^(β-1) := by
      rw [show β-1 = -(1-β) by ring, Real.rpow_neg hp0.le, Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos (by norm_num) _)).2
        (Real.rpow_le_rpow (by norm_num) hp' (by linarith))
    have hgap : a ≤ 1-(p:ℝ)^(β-1) := by unfold a; linarith
    have hmid : (p:ℝ)/2 ≤ (p:ℝ)-1 := by linarith
    have hpos : 0 < 1-(p:ℝ)^(β-1) := ha.trans_le hgap
    have hpp : 0 < (p:ℝ)-1 := by linarith
    have hden : (p:ℝ)^2 * a/2 ≤ (p:ℝ)*((p:ℝ)-1)*(1-(p:ℝ)^(β-1)) := by
      calc
        _ = ((p:ℝ)*((p:ℝ)/2))*a := by ring
        _ ≤ (p:ℝ)*((p:ℝ)-1)*(1-(p:ℝ)^(β-1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid hp0.le) hgap ha.le (mul_nonneg hp0.le hpp.le)
    constructor
    · unfold ordinaryExtra
      positivity
    · unfold ordinaryExtra
      have hh := div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg p) β)
        (show 0 < (p:ℝ)^2*a/2 by positivity) hden
      apply hh.trans_eq
      rw [Real.rpow_sub hp0]
      norm_num
      field_simp
  have hs : Summable (fun p : ℕ => (2/a)*(p:ℝ)^(β-2)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show 1 < 2-β by linarith)
    refine (h.mul_left (2/a)).congr ?_
    intro n
    rw [show β-2 = -(2-β) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  let K := ∑' p : ℕ, (2/a)*(p:ℝ)^(β-2)
  refine ⟨Real.exp K, Real.exp_pos _,?_⟩
  intro S hS
  let u := fun n : ℕ => (2/a)*(n:ℝ)^(β-2)
  have hnon (n : ℕ) : 0 ≤ u n := by unfold u; positivity
  calc
    _ ≤ ∏ n ∈ S, (1 + u n) := by
      refine Finset.prod_le_prod₀ (fun n hn => ?_) (fun n hn => ?_)
      · linarith [(hterm n (hS n hn)).1]
      · exact add_le_add_right (hterm n (hS n hn)).2 1
    _ ≤ Real.exp (∑ n ∈ S, u n) := Real.prod_one_add_le_exp_sum S hnon
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum S (fun n _ => hnon n))

end AquilaHinge

namespace AquilaHinge
open scoped BigOperators

noncomputable def weightedCorrection (N : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  |correctionSequence N n| * (n:ℝ)^β

private theorem weightedPrimeHasSum (N p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => weightedCorrection N β (p^k))
      (if p ∣ N then excludedWeight (1-β) p else 1 + ordinaryExtra β p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  have hq : 0 < 1-(p:ℝ)^(β-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ))
  simp only [weightedCorrection, correctionSequence_apply_prime_pow N p _ hp, Nat.cast_pow]
  convert correctionAbsHasSum (decide (p ∣ N)) hp.one_lt β hβ using 1
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, excludedWeight, show -(1-β) = β-1 by ring]
    simp only [firstCorrection, decide_eq_true_eq, hd, ite_true,
      abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    have he : (p:ℝ)⁻¹ * (p:ℝ)^β = (p:ℝ)^(β-1) := by
      rw [← Real.rpow_neg_one (p:ℝ), ← Real.rpow_add hp0, show (-1:ℝ)+β=β-1 by ring]
    rw [he]
    field_simp
    ring
  · rw [ite_eq_right hd, ordinaryExtra]
    simp only [firstCorrection, decide_eq_true_eq, hd, ite_false]
    have he : (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹ = -(1/((p:ℝ)*((p:ℝ)-1))) := by
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/((p:ℝ)*((p:ℝ)-1)))]
    field_simp

theorem weightedCorrectionBound (β η : ℝ) (hβ : β < 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Summable (weightedCorrection N β) ∧ (∑' n : ℕ, weightedCorrection N β n) ≤ C*(N:ℝ)^η := by
  classical
  have hδ : 0 < 1-β := sub_pos.mpr hβ
  obtain ⟨C₁, hC₁, hn⟩ := excludedProduct (1-β) η hδ hη
  obtain ⟨C₂, hC₂, hp⟩ := ordinaryWeight β hβ
  refine ⟨C₁*C₂, mul_pos hC₁ hC₂, fun N hN => ?_⟩
  have hw0 : weightedCorrection N β 0 = 0 := by simp [weightedCorrection]
  have hw : ∀ n, 0 ≤ weightedCorrection N β n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hw1 : weightedCorrection N β 1 = 1 := by
    simp [weightedCorrection, (correctionSequence_mult N).map_one]
  apply summableOfPrimeProduct _ _ hw0 hw hw1
  · intro m n h
    simp only [weightedCorrection, (correctionSequence_mult N).map_mul_of_coprime h, abs_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  · exact fun hp => (weightedPrimeHasSum N _ hp β hβ).summable
  · intro S
    let T := S.filter Nat.Prime
    let E := T.filter (fun p => p ∣ N)
    let O := T.filter (fun p => ¬p ∣ N)
    let v (p : ℕ) := ∑' k : ℕ, weightedCorrection N β (p^k)
    have he : E ⊆ N.primeFactors := by
      intro p h
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr
        ⟨(Finset.mem_filter.mp hp).2, hd, Nat.ne_zero_of_lt hN⟩
    have hE : ∏ p ∈ E, v p ≤ C₁*(N:ℝ)^η := by
      have hE' : (∏ p ∈ E, v p) = ∏ p ∈ E, excludedWeight (1-β) p := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (Nat.prime_of_mem_primeFactors (he hp)) β hβ).tsum_eq,
          ite_eq_left (Finset.mem_filter.mp hp).2]
      rw [hE']
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ he ?_ ?_).trans (hn _ hN)
      · exact fun p hp => zero_le_one.trans
          (excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors (he hp)).one_lt)
      · exact fun p hp _ => excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors hp).one_lt
    have hO : ∏ p ∈ O, v p ≤ C₂ := by
      have ho (p : ℕ) (h : p ∈ O) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have hO' : (∏ p ∈ O, v p) = ∏ p ∈ O, (1 + ordinaryExtra β p) := by
        apply Finset.prod_congr rfl
        intro p h
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (ho p h) β hβ).tsum_eq,
          ite_eq_right (Finset.mem_filter.mp h).2]
      rw [hO']
      exact hp _ (fun p h => (ho p h).two_le)
    change ∏ p ∈ T, v p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ N) v]
    change (∏ p ∈ E, v p) * (∏ p ∈ O, v p) ≤ _
    have hnon : 0 ≤ ∏ p ∈ O, v p := Finset.prod_nonneg (fun _ _ => tsum_nonneg fun _ => hw _)
    calc
      _ ≤ (C₁*(N:ℝ)^η)*C₂ := mul_le_mul hE hO hnon (by positivity)
      _ = _ := by ring

end AquilaHinge


namespace AquilaHinge
open scoped BigOperators

noncomputable def ordinaryMass (p : Nat.Primes) : ℝ :=
  if 2 < p.1 then 1 - 1/((p.1:ℝ)-1)^2 else 1

noncomputable def singular (N : ℕ) : ℝ :=
  2 * (∏' p : Nat.Primes, ordinaryMass p) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

private theorem ordinaryMassMultipliable : Multipliable ordinaryMass := by
  let e (p : Nat.Primes) : ℝ := if 2 < p.1 then -(1/((p.1:ℝ)-1)^2) else 0
  have hmajor : Summable (fun p : Nat.Primes => 4*(p.1:ℝ)^(-2:ℝ)) := by
    have h : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    exact (h.comp_injective Subtype.val_injective).mul_left _
  have hs : Summable (fun p => |e p|) := by
    refine hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    intro p
    have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1:ℝ) := by linarith
    unfold e
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity), Real.rpow_neg hp0.le, Real.rpow_two]
      have hy : (0:ℝ) < ((p.1:ℝ)-1)^2 := by positivity [show (1:ℝ) < p.1 by linarith]
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hy (sq_pos_of_pos hp0)).2
      have h := mul_le_mul_of_nonneg_left (show (p.1:ℝ) ≤ 2*((p.1:ℝ)-1) by linarith [hp])
        (show (0:ℝ) ≤ (p.1:ℝ) + 2*((p.1:ℝ)-1) by linarith [hp])
      nlinarith only [h]
    · simp
  have hsm : Summable e := (show Summable (fun p => ‖e p‖) by
    simpa only [Real.norm_eq_abs] using hs).of_norm
  convert Real.multipliable_one_add_of_summable hsm using 1
  ext p
  by_cases hp : 2 < p.1 <;> simp [ordinaryMass, e, hp, sub_eq_add_neg]

theorem correctionMass (N : ℕ) (hN : 1 ≤ N) (hEven : Even N)
    (habs : Summable (fun n : ℕ => |correctionSequence N n|)) :
    (∑' n : ℕ, correctionSequence N n) = singular N := by
  classical
  let P := N.primeFactors.filter (fun p => 2 < p)
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let e : P ↪ Nat.Primes := ⟨fun p => ⟨p, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.1) h)⟩
  let T := P.attach.map e
  let A (p : Nat.Primes) := ordinaryMass p
  let B (p : Nat.Primes) : ℝ := if p = p₂ then 2 else 1
  let C (p : Nat.Primes) : ℝ := if 2 < p.1 ∧ p.1 ∣ N then ((p.1:ℝ)-1)/((p.1:ℝ)-2) else 1
  have hCfin (p : Nat.Primes) (hp : p ∉ T) : C p = 1 := by
    apply ite_eq_right
    intro h
    have hm : p.1 ∈ P := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨p.2, h.2, Nat.ne_zero_of_lt hN⟩, h.1⟩
    exact hp (Finset.mem_map.mpr ⟨⟨p.1,hm⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  have hC : Multipliable C := multipliable_of_ne_finset_one hCfin
  have hB : Multipliable B := multipliable_of_ne_finset_one (s := {p₂})
    (fun p hp => by simpa [B] using (show p ≠ p₂ by simpa using hp))
  have hA : Multipliable A := ordinaryMassMultipliable
  have hvalue (p : Nat.Primes) : (∑' k : ℕ, correctionSequence N (p.1^k)) = B p * A p * C p := by
    simp only [correctionSequence_apply_prime_pow N p.1 _ p.2]
    rw [(correctionHasSum (decide (p.1 ∣ N)) p.2.one_lt).tsum_eq]
    by_cases hp : p = p₂
    · subst p
      have hd : 2 ∣ N := even_iff_two_dvd.mp hEven
      simp only [p₂, hd, decide_true, firstCorrection, ite_true, B, A, C, ordinaryMass,
        lt_self_iff_false, false_and, ite_false]
      norm_num; rfl
    · have hp' : 2 < p.1 := by
        have h : p.1 ≠ 2 := fun he => hp (Subtype.ext he)
        exact lt_of_le_of_ne p.2.two_le h.symm
      by_cases hd : p.1 ∣ N
      · simp only [B, A, C, hp, hp', hd, true_and, ite_false, ite_true, one_mul,
          ordinaryMass, firstCorrection, decide_true]
        rw [excluded_mass p.2.one_lt]
        have h := oddPrime_ratio hp'
        have hR : (2:ℝ) < p.1 := by exact_mod_cast hp'
        have hA0 : (1:ℝ) - 1/((p.1:ℝ)-1)^2 ≠ 0 := by
          intro he
          have hDen : 0 < ((p.1:ℝ)-1)^2 := by positivity [show (1:ℝ) < p.1 by linarith]
          have he' : (1:ℝ)/((p.1:ℝ)-1)^2 = 1 := by linarith only [he]
          have hEq := (div_eq_iff hDen.ne').mp he'
          nlinarith [sq_nonneg ((p.1:ℝ)-2)]
        rw [div_eq_iff hA0] at h
        simpa only [mul_comm] using h
      · simp only [B, A, C, hp, hp', hd, and_false, ite_false, ite_true, one_mul, mul_one,
          ordinaryMass, firstCorrection, decide_false]
        exact unexcluded_mass p.2.one_lt
  have hn : Summable (fun n : ℕ => ‖correctionSequence N n‖) := by
    simpa only [Real.norm_eq_abs] using habs
  have hEuler := (EulerProduct.eulerProduct_hasProd (correctionSequence_mult N).map_one
    (correctionSequence_mult N).map_mul_of_coprime hn (ArithmeticFunction.map_zero (f := correctionSequence N))).tprod_eq
  rw [← hEuler, tprod_congr hvalue, (hB.mul hA).tprod_mul hC, hB.tprod_mul hA]
  have hBt : ∏' p, B p = 2 := by simp [B, tprod_ite_eq]
  have hCt : ∏' p, C p = ∏ p ∈ P, ((p:ℝ)-1)/((p:ℝ)-2) := by
    rw [tprod_eq_prod hCfin]
    change (∏ p ∈ P.attach.map e, C p) = _
    rw [Finset.prod_map, ← Finset.prod_attach P]
    apply Finset.prod_congr rfl
    intro p _
    obtain ⟨hp, hgt⟩ := Finset.mem_filter.mp p.property
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    change (if 2 < (p:ℕ) ∧ (p:ℕ) ∣ N then _ else 1) = _
    rw [ite_eq_left ⟨hgt,hd⟩]
    rfl
  rw [hBt, hCt]
  rfl

end AquilaHinge










namespace AquilaHinge

open scoped BigOperators

/-- A uniform bound for the power-weighted absolute mass of a correction
sequence transfers a hinge estimate through the truncated convolution.
The difference includes the full contribution from omitted coefficients. -/
theorem transfer (X β C : ℝ) (hX : 1 ≤ X) (hβ : 0 ≤ β) (hC : 1 ≤ C)
    (g : ℕ → ℝ) (H : ℝ → ℝ) (g0 : g 0 = 0)
    (hg : Summable g) (hm : Summable (fun n : ℕ => |g n| * (n:ℝ)^β))
    (hH : ∀ y : ℝ, 1 ≤ y → |H y - 1| ≤ C*y^(-β)) :
    |(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, g j * H (X/(j:ℝ))) - ∑' j : ℕ, g j| ≤
      C*X^(-β)*(∑' j : ℕ, |g j| *(j:ℝ)^β) := by
  classical
  let S := Finset.Icc 1 ⌊X⌋₊
  let f (j : ℕ) : ℝ := if j ∈ S then g j * H (X/(j:ℝ)) else 0
  let w (j : ℕ) : ℝ := C*X^(-β)*(|g j| *(j:ℝ)^β)
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hw : Summable w := hm.mul_left _
  have hsumf : HasSum f (∑ j ∈ S, g j * H (X/(j:ℝ))) := by
    have hh : HasSum f (∑ j ∈ S, f j) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by simp [f,hj])
    have he : (∑ j ∈ S, f j) = ∑ j ∈ S, g j * H (X/(j:ℝ)) :=
      Finset.sum_congr rfl (fun j hj => by simp [f,hj])
    rwa [he] at hh
  have hdom (j : ℕ) : |f j - g j| ≤ w j := by
    by_cases h0 : j = 0
    · subst j
      simp [f,g0,w,S]
    have hj0 : (0:ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    by_cases hj : j ∈ S
    · have hjX : (j:ℝ) ≤ X :=
        (Nat.le_floor_iff hX0.le).mp (Finset.mem_Icc.mp hj).2
      have harg : 1 ≤ X/(j:ℝ) := (le_div_iff₀ hj0).2 (by simpa using hjX)
      have heq : (X/(j:ℝ))^(-β) = X^(-β)*(j:ℝ)^β := by
        rw [Real.div_rpow hX0.le hj0.le, Real.rpow_neg hj0.le, div_inv_eq_mul]
      simp only [f,ite_eq_left hj]
      rw [← mul_sub_one, abs_mul]
      have h := mul_le_mul_of_nonneg_left (hH _ harg) (abs_nonneg (g j))
      rw [heq] at h
      exact h.trans_eq (by unfold w; ring)
    · have hjX : X ≤ (j:ℝ) := by
        have hgt : ⌊X⌋₊ < j := by
          apply lt_of_not_ge
          intro h
          exact hj (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0,h⟩)
        exact (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast hgt)
      have hp : X^β ≤ (j:ℝ)^β := Real.rpow_le_rpow hX0.le hjX hβ
      have hr : 1 ≤ X^(-β)*(j:ℝ)^β := by
        rw [Real.rpow_neg hX0.le, inv_mul_eq_div]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hX0 _)).2 (by simpa using hp)
      have hW : 1 ≤ C*X^(-β)*(j:ℝ)^β := by
        rw [mul_assoc]
        exact one_le_mul_of_one_le_of_one_le hC hr
      rw [show f j = 0 by simp [f,hj], zero_sub, abs_neg]
      have h := mul_le_mul_of_nonneg_right hW (abs_nonneg (g j))
      exact (by simpa only [one_mul] using h : |g j| ≤ (C*X^(-β)*(j:ℝ)^β)*|g j|)
        |>.trans_eq (by unfold w; ring)
  have hsub : ∑' j : ℕ, (f j - g j) = (∑ j ∈ S, g j*H (X/(j:ℝ))) - ∑' j : ℕ, g j :=
    (hsumf.sub hg.hasSum).tsum_eq
  rw [← hsub]
  have hnorm : Summable (fun j : ℕ => ‖f j - g j‖) := hw.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => by simpa only [Real.norm_eq_abs] using hdom j)
  calc
    _ ≤ ∑' j : ℕ, ‖f j - g j‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, w j := hnorm.tsum_le_tsum
      (fun j => by simpa only [Real.norm_eq_abs] using hdom j) hw
    _ = _ := tsum_mul_left

end AquilaHinge






open scoped BigOperators

namespace AquilaHinge

theorem hingeConvolution (g b : ℕ → ℝ) (X : ℝ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (∑ p ∈ n.divisorsAntidiagonal, g p.1 * b p.2) * (Real.log X - Real.log n)) =
    ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      g j * (∑ k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊,
        b k * (Real.log (X / (j : ℝ)) - Real.log k)) := by
  classical
  let A := Finset.Icc 1 ⌊X⌋₊
  let F (j k : ℕ) := g j * (b k * (Real.log (X / (j : ℝ)) - Real.log k))
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hmul (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hjk : j * k ∈ A) :
      j ∈ A ∧ k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊ := by
    have hjk' := (Finset.mem_Icc.mp hjk).2
    have hX' : (j : ℝ) * (k : ℝ) ≤ X := by
      exact_mod_cast (Nat.le_floor_iff hX0.le).mp hjk'
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    refine ⟨Finset.mem_Icc.mpr ⟨hj, (Nat.le_mul_of_pos_right j hk).trans hjk'⟩,
      Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff (div_nonneg hX0.le hjr.le)).mpr
        ((le_div_iff₀ hjr).mpr ?_)⟩⟩
    simpa only [mul_comm] using hX'
  have hback (j k : ℕ) (hj : j ∈ A) (hk : k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊) :
      j * k ∈ A := by
    have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
    have hkr : (k : ℝ) ≤ X / (j : ℝ) :=
      (Nat.le_floor_iff (div_nonneg hX0.le hjr.le)).mp (Finset.mem_Icc.mp hk).2
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hj0 hk0, (Nat.le_floor_iff hX0.le).mpr ?_⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ hjr).mp hkr
  calc
    _ = ∑ a ∈ A.sigma Nat.divisorsAntidiagonal,
        g a.2.1 * b a.2.2 * (Real.log X - Real.log a.1) := by
      rw [Finset.sum_sigma]
      simp only [A, Finset.sum_mul]
    _ = ∑ a ∈ A.sigma (fun j => Finset.Icc 1 ⌊X / (j : ℝ)⌋₊), F a.1 a.2 := by
      refine Finset.sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, j, k⟩ ha
        obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp ha
        obtain ⟨he : j * k = n, h0 : n ≠ 0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        subst n
        exact Finset.mem_sigma.mpr (hmul j k
          (Nat.pos_of_ne_zero (fun hj => h0 (by simp [hj])))
          (Nat.pos_of_ne_zero (fun hk => h0 (by simp [hk]))) hn)
      · rintro ⟨n, j, k⟩ ha ⟨m, u, v⟩ hb he
        have h₁ : j * k = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
        have h₂ : u * v = m := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hb).2).1
        have h : (j,k) = (u,v) := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => (x.1,x.2)) he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        subst n
        subst m
        rfl
      · rintro ⟨j, k⟩ ha
        obtain ⟨hj, hk⟩ := Finset.mem_sigma.mp ha
        have hh := hback j k hj hk
        refine ⟨⟨j*k, j, k⟩, Finset.mem_sigma.mpr ⟨hh, Nat.mem_divisorsAntidiagonal.mpr
          ⟨rfl, Nat.ne_zero_of_lt (Finset.mem_Icc.mp hh).1⟩⟩, rfl⟩
      · rintro ⟨n, j, k⟩ ha
        obtain ⟨he : j * k = n, h0 : n ≠ 0⟩ := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2
        subst n
        have hj : (j : ℝ) ≠ 0 := by
          exact_mod_cast (show j ≠ 0 from fun hj => h0 (by simp [hj]))
        have hk : (k : ℝ) ≠ 0 := by
          exact_mod_cast (show k ≠ 0 from fun hk => h0 (by simp [hk]))
        dsimp [F]
        rw [Nat.cast_mul, Real.log_mul hj hk, Real.log_div hX0.ne' hj]
        ring
    _ = _ := by
      rw [Finset.sum_sigma]
      simp only [A, F, Finset.mul_sum]

end AquilaHinge







open scoped BigOperators
open Filter MeasureTheory

namespace AquilaHinge

noncomputable def partialSum (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n

private theorem integralPowerBound (x y β C : ℝ) (hx : 0 < x) (hβ : 0 < β)
    (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Ioc x y, |f t| ≤ C*t^(-β-1)) :
    |∫ t in Set.Ioc x y, f t| ≤ (C/β)*x^(-β) := by
  have hpow : IntegrableOn (fun t : ℝ => t^(-β-1)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hx
  have hmaj : IntegrableOn (fun t : ℝ => C*t^(-β-1)) (Set.Ioi x) :=
    hpow.const_mul C
  have hsub : Set.Ioc x y ⊆ Set.Ioi x := fun _ ht => ht.1
  have hlocal := hmaj.mono_set hsub
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Set.Ioc x y, C*t^(-β-1) :=
      norm_integral_le_of_norm_le hlocal
        (by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc x y) measurableSet_Ioc]
            with t ht using (Real.norm_eq_abs _).symm ▸ hf t ht)
    _ ≤ ∫ t in Set.Ioi x, C*t^(-β-1) :=
      setIntegral_mono_set hmaj
        (by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi x) measurableSet_Ioi]
            with t ht using mul_nonneg hC (Real.rpow_nonneg (hx.le.trans ht.le) _))
        (Filter.Eventually.of_forall hsub)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -β-1 < -1) hx,
        show -β-1+1 = -β by ring]
      field_simp

private theorem cutSum (c : ℕ → ℝ) (x y : ℝ) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, c n) = partialSum c y - partialSum c x := by
  classical
  have he : Finset.Icc 0 ⌊y⌋₊ \ Finset.Icc 0 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and, not_le]
    tauto
  have hsub : Finset.Icc 0 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊y⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩
  unfold partialSum
  rw [← he, Finset.sum_sdiff_eq_sub hsub]

theorem inversePrefixBound (c : ℕ → ℝ) (β C : ℝ) (hβ : 0 < β) (hC : 0 ≤ C)
    (hM : ∀ t : ℝ, 1 ≤ t → |partialSum c t| ≤ C*t^(1-β))
    (hlim : Tendsto (partialSum (fun n => c n/(n:ℝ))) atTop (nhds 0)) :
    ∀ x : ℝ, 1 ≤ x → |partialSum (fun n => c n/(n:ℝ)) x| ≤ (C+C/β)*x^(-β) := by
  intro x hx
  let A := partialSum (fun n => c n/(n:ℝ))
  let f (t : ℝ) := t⁻¹
  let K (t : ℝ) := f t * partialSum c t
  have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f (-(t^2)⁻¹) t := by
    simpa only [f, neg_div, one_div, id_eq] using (hasDerivAt_id t).fun_inv (zero_lt_one.trans_le ht).ne'
  have hbound (t : ℝ) (ht : 1 ≤ t) : |K t| ≤ C*t^(-β) := by
    have ht0 := zero_lt_one.trans_le ht
    have h := mul_le_mul_of_nonneg_left (hM t ht) (inv_nonneg.mpr ht0.le)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc
      _ ≤ t⁻¹ * (C*t^(1-β)) := h
      _ = _ := by
        rw [show t⁻¹ = t^(-1:ℝ) by rw [Real.rpow_neg_one]]
        rw [show t^(-1:ℝ)*(C*t^(1-β)) = C*(t^(-1:ℝ)*t^(1-β)) by ring,
          ← Real.rpow_add ht0, show (-1:ℝ)+(1-β) = -β by ring]
  have hKlim : Tendsto K atTop (nhds 0) := by
    apply squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hβ).const_mul C)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht using
      (Real.norm_eq_abs _).symm ▸ hbound t ht
  have hlimit : Tendsto (fun y => |K y - A y + (A x - K x)|) atTop (nhds |A x-K x|) := by
    simpa using ((hKlim.sub hlim).add_const (A x-K x)).abs
  have hdiff : |A x - K x| ≤ (C/β)*x^(-β) := by
    apply le_of_tendsto hlimit
    filter_upwards [eventually_ge_atTop x] with y hy
    have hint : IntegrableOn (deriv f) (Set.Icc x y) := by
      apply IntegrableOn.congr_fun (f := fun t : ℝ => -(t^2)⁻¹) _ _ measurableSet_Icc
      · apply ContinuousOn.integrableOn_compact isCompact_Icc
        exact ((continuous_id.pow 2).continuousOn (s := Set.Icc x y) |>.inv₀
          (fun t ht => pow_ne_zero _ (zero_lt_one.trans_le (hx.trans ht.1)).ne')).neg
      · intro t ht
        exact (hder t (hx.trans ht.1)).deriv.symm
    have hab := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hx) hy
      (fun t ht => (hder t (hx.trans ht.1)).differentiableAt) hint
    have hsum : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * c n) = A y - A x := by
      simp_rw [show ∀ n : ℕ, f n * c n = c n / (n:ℝ) from
        fun n => by simp only [f, div_eq_mul_inv, mul_comm]]
      exact cutSum _ _ _ hy
    rw [hsum] at hab
    change A y - A x = K y - K x - (∫ t in Set.Ioc x y, deriv f t * partialSum c t) at hab
    rw [show K y - A y + (A x - K x) =
      ∫ t in Set.Ioc x y, deriv f t * partialSum c t by linarith only [hab]]
    apply integralPowerBound x y β C (zero_lt_one.trans_le hx) hβ hC
    intro t ht
    have ht1 := hx.trans ht.1.le
    have ht0 := zero_lt_one.trans_le ht1
    rw [(hder t ht1).deriv, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
    calc
      _ ≤ (t^2)⁻¹ * (C*t^(1-β)) := mul_le_mul_of_nonneg_left (hM t ht1) (by positivity)
      _ = _ := by
        rw [show (t^2)⁻¹ = t^(-2:ℝ) by
          rw [Real.rpow_neg ht0.le, Real.rpow_two]]
        rw [show t^(-2:ℝ)*(C*t^(1-β)) = C*(t^(-2:ℝ)*t^(1-β)) by ring,
          ← Real.rpow_add ht0, show (-2:ℝ)+(1-β) = -β-1 by ring]
  calc
    |A x| = |(A x-K x)+K x| := by ring_nf
    _ ≤ |A x-K x|+|K x| := abs_add_le _ _
    _ ≤ (C+C/β)*x^(-β) := by linarith only [hdiff,hbound x hx]

theorem logHingeBound (c : ℕ → ℝ) (β C L : ℝ) (hβ : 0 < β) (hC : 0 ≤ C)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum c t| ≤ C*t^(-β))
    (hlim : Tendsto (fun x : ℝ => partialSum (fun n => c n * (Real.log x - Real.log n)) x)
      atTop (nhds L)) :
    ∀ x : ℝ, 1 ≤ x →
      |partialSum (fun n => c n * (Real.log x - Real.log n)) x - L| ≤ (C/β)*x^(-β) := by
  intro x hx
  let H (t : ℝ) := partialSum (fun n => c n * (Real.log t - Real.log n)) t
  have heq (t : ℝ) : H t = Real.log t * partialSum c t -
      partialSum (fun n => Real.log n * c n) t := by
    simp only [H, partialSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hlim' : Tendsto (fun y => |H x - H y|) atTop (nhds |H x - L|) :=
    (tendsto_const_nhds.sub hlim).abs
  apply le_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop x] with y hy
  have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (zero_lt_one.trans_le ht).ne'
  have hint : IntegrableOn (deriv Real.log) (Set.Icc x y) := by
    apply IntegrableOn.congr_fun (f := fun t : ℝ => t⁻¹) _ _ measurableSet_Icc
    · exact ContinuousOn.integrableOn_compact isCompact_Icc
        (continuous_id.continuousOn.inv₀
          (fun t ht => (zero_lt_one.trans_le (hx.trans ht.1)).ne'))
    · intro t ht
      exact (hder t (hx.trans ht.1)).deriv.symm
  have hab := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hx) hy
    (fun t ht => (hder t (hx.trans ht.1)).differentiableAt) hint
  rw [cutSum _ _ _ hy] at hab
  change partialSum (fun n => Real.log n * c n) y -
      partialSum (fun n => Real.log n * c n) x =
    Real.log y * partialSum c y - Real.log x * partialSum c x -
      ∫ t in Set.Ioc x y, deriv Real.log t * partialSum c t at hab
  rw [abs_sub_comm, show H y - H x = ∫ t in Set.Ioc x y, deriv Real.log t * partialSum c t by
    rw [heq, heq]; linarith only [hab]]
  apply integralPowerBound x y β C (zero_lt_one.trans_le hx) hβ hC
  intro t ht
  have ht1 := hx.trans ht.1.le
  have ht0 := zero_lt_one.trans_le ht1
  rw [(hder t ht1).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
  calc
    _ ≤ t⁻¹ * (C*t^(-β)) := mul_le_mul_of_nonneg_left (hA t ht1) (inv_nonneg.mpr ht0.le)
    _ = _ := by
      rw [show t⁻¹ = t^(-1:ℝ) by rw [Real.rpow_neg_one]]
      rw [show t^(-1:ℝ)*(C*t^(-β)) = C*(t^(-1:ℝ)*t^(-β)) by ring,
        ← Real.rpow_add ht0, show (-1:ℝ)+(-β) = -β-1 by ring]

end AquilaHinge


namespace AquilaHinge
open scoped BigOperators

noncomputable def baseHinge (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, mobiusKernel n * (Real.log x - Real.log n)

theorem estimateFromBase
    (hbase : ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (z : ℝ), 4 ≤ N → Even N → (1/100 : ℝ) ≤ z →
        z ≤ (4999/10000 : ℝ) →
        |(∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ)^z⌋₊).filter (fun d => d.Coprime N),
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
            (z * Real.log N - Real.log d)) - singular N| ≤ C*(N : ℝ)^(-z/2+ε) := by
  classical
  intro ε hε
  let δ := min (ε/2) (1/4)
  let β := 1/2-δ
  let η := ε/2
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδle : δ ≤ ε/2 := min_le_left _ _
  have hβ : 0 < β := by
    have : δ ≤ 1/4 := min_le_right _ _
    unfold β
    linarith
  have hβ' : β < 1/2 := by unfold β; linarith
  have hη : 0 < η := by positivity
  obtain ⟨K,hK,hbase⟩ := hbase β hβ hβ'
  obtain ⟨D,hD,hW⟩ := weightedCorrectionBound β η (by linarith) hη
  obtain ⟨_,_,hAbs⟩ := weightedCorrectionBound 0 1 (by norm_num) (by norm_num)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K*D, mul_pos hK0 hD, ?_⟩
  intro N z hN hEven hz₁ hz₂
  have hN' : 1 ≤ N := by omega
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN'
  have hN0 : (0:ℝ) < N := zero_lt_one.trans_le hN1
  have hz₀ : 0 ≤ z := by linarith
  have hz₃ : z ≤ 1 := by linarith
  let X := (N:ℝ)^z
  have hX : 1 ≤ X := Real.one_le_rpow hN1 hz₀
  have hlog : Real.log X = z * Real.log N := by
    rw [Real.log_rpow hN0, mul_comm]
  have hgAbs : Summable (fun n : ℕ => |correctionSequence N n|) := by
    have hh : Summable (fun n : ℕ => weightedCorrection N 0 n) := (hAbs N hN').1
    simpa only [weightedCorrection, Real.rpow_zero, mul_one] using hh
  have hg := (show Summable (fun n : ℕ => ‖correctionSequence N n‖) by
    simpa only [Real.norm_eq_abs] using hgAbs).of_norm
  obtain ⟨hm, hmass⟩ := hW N hN'
  have hConv : ∀ d : ℕ, sievedCoefficient N d =
      ∑ p ∈ d.divisorsAntidiagonal, correctionSequence N p.1 * mobiusKernel p.2 := by
    intro d
    rw [← correctionConvolution, mul_comm, ArithmeticFunction.mul_apply]
  have hsum :
      (∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) * (z * Real.log N - Real.log d)) =
      ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, correctionSequence N j * baseHinge (X/(j:ℝ)) := by
    rw [← hlog, Finset.sum_filter]
    have he :
        (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, if d.Coprime N then
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
          (Real.log X - Real.log d) else 0) =
        ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, sievedCoefficient N d * (Real.log X - Real.log d) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.Coprime N <;> simp [sievedCoefficient, hd]
    rw [he]
    simp_rw [hConv]
    exact hingeConvolution (correctionSequence N) mobiusKernel X hX
  rw [hsum, ← correctionMass N hN' hEven hgAbs]
  calc
    _ ≤ K * X^(-β) * (∑' n : ℕ, weightedCorrection N β n) :=
      transfer X β K hX hβ.le hK (correctionSequence N) baseHinge
        ArithmeticFunction.map_zero hg hm hbase
    _ ≤ K * X^(-β) * (D*(N:ℝ)^η) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (K*D)*(N:ℝ)^(z*(-β)+η) := by
      dsimp only [X]
      rw [← Real.rpow_mul hN0.le, Real.rpow_add hN0]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK0.le hD.le)
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hzd : z*δ ≤ δ := mul_le_of_le_one_left hδ.le hz₃
      dsimp only [β,η]
      linarith only [hzd, hδle]

end AquilaHinge

namespace AquilaHinge
open scoped BigOperators
open Filter

private theorem dropZero (c : ℕ → ℝ) (hc : c 0 = 0) (x : ℝ) :
    partialSum c x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n := by
  rw [partialSum, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc, zero_add]
  simpa only [Nat.zero_add] using (congrArg (fun s : Finset ℕ => s.sum c)
    (Finset.Icc_add_one_left_eq_Ioc (a := 0) (b := ⌊x⌋₊))).symm

theorem baseFromMertens
    (hM : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ C*x^(1/2+ε))
    (hA : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius n : ℝ)/(n:ℝ)) atTop (nhds 0))
    (hH : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius n : ℝ)/(n:ℝ) * Real.log (x/(n:ℝ))) atTop (nhds 1)) :
    ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β) := by
  let c (n : ℕ) : ℝ := ArithmeticFunction.moebius n
  let b (n : ℕ) : ℝ := c n/(n:ℝ)
  have hc : c 0 = 0 := by simp [c]
  have hb : b 0 = 0 := by simp [b]
  have hA' : Tendsto (partialSum b) atTop (nhds 0) := by
    have h := hA.comp (tendsto_nat_floor_atTop (α := ℝ))
    refine h.congr (fun x => ?_)
    simp only [dropZero b hb, b, c, Function.comp_apply]
  have hHeq (x : ℝ) (hx : 1 ≤ x) :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * Real.log (x/(n:ℝ))) = baseHinge x := by
    unfold baseHinge
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div (zero_lt_one.trans_le hx).ne' hn'.ne']
    rfl
  have hHl : Tendsto (fun x : ℝ =>
      partialSum (fun n => b n * (Real.log x - Real.log n)) x) atTop (nhds 1) := by
    refine hH.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [dropZero _ (by simp [hb])]
    exact hHeq x hx
  intro β hβ hβ'
  obtain ⟨C,hC,hC'⟩ := hM (1/2-β) (by linarith)
  have hMp : ∀ x : ℝ, 1 ≤ x → |partialSum c x| ≤ C*x^(1-β) := by
    intro x hx
    rw [dropZero c hc, show (1:ℝ)-β = 1/2+(1/2-β) by ring]
    exact hC' x hx
  have hBp := inversePrefixBound c β C hβ hC.le hMp hA'
  have hCl : 0 ≤ C+C/β := add_nonneg hC.le (div_nonneg hC.le hβ.le)
  have hHp := logHingeBound b β (C+C/β) 1 hβ hCl hBp hHl
  refine ⟨max 1 ((C+C/β)/β), le_max_left _ _, ?_⟩
  intro y hy
  have hey : partialSum (fun n => b n * (Real.log y - Real.log n)) y = baseHinge y := by
    rw [dropZero _ (by simp [hb])]
    rfl
  rw [← hey]
  exact (hHp y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (zero_le_one.trans hy) _))

end AquilaHinge

/- Cutoff witness adapted from Conjectures.Goldbach.DyadicExceptionLittleOSqrt under Apache-2.0. -/
private noncomputable abbrev aquilaMajorCutoff : GoldbachMajorCutoff := by
  let P (X : ℕ) := ⌊((4 * X : ℕ) : ℝ) ^ (41 / 200 : ℝ)⌋₊
  have bounds (X : ℕ) (hX : 2 ^ 200 ≤ 4 * X) :
      let x : ℝ := (4 * X : ℕ)
      x ^ (203 / 1000 : ℝ) ≤ 2 * (P X : ℝ) ∧ x ^ (1 / 5 : ℝ) ≤ P X ∧
        (P X : ℝ) ≤ x ^ (41 / 200 : ℝ) := by
    intro x
    have hx : (2 : ℝ) ^ 200 ≤ x := by
      change (2 : ℝ) ^ 200 ≤ ((4 * X : ℕ) : ℝ)
      exact_mod_cast hX
    have hx1 : 1 ≤ x := (by norm_num : (1 : ℝ) ≤ 2 ^ 200).trans hx
    have h2 : (2 : ℝ) ≤ x ^ (1 / 200 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 ^ 200) hx
        (by norm_num : (0 : ℝ) ≤ 1 / 200)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      norm_num at h
      exact h
    have h1 : 1 ≤ x ^ (1 / 5 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hdouble : 2 * x ^ (1 / 5 : ℝ) ≤ x ^ (41 / 200 : ℝ) := calc
      _ ≤ x ^ (1 / 200 : ℝ) * x ^ (1 / 5 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add (by positivity : 0 < x)]; norm_num
    have hf : x ^ (41 / 200 : ℝ) < (P X : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsmall := Real.rpow_le_rpow_of_exponent_le hx1
      (by norm_num : (203 / 1000 : ℝ) ≤ 41 / 200)
    exact ⟨by linarith, by linarith, Nat.floor_le (Real.rpow_nonneg (by positivity) _)⟩
  exact ⟨P, fun X h => (bounds X h).1, fun X h => (bounds X h).2.1,
    fun X h => (bounds X h).2.2⟩

theorem Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving : (by
  classical
  exact
    let S := fun N : ℕ =>
      2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1/((p.1 : ℝ)-1)^2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (z : ℝ), 4 ≤ N → Even N → (1/100 : ℝ) ≤ z →
        z ≤ (4999/10000 : ℝ) →
        |(∑ d ∈ (Finset.Icc 1 ⌊(N : ℝ)^z⌋₊).filter (fun d => d.Coprime N),
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
            (z * Real.log N - Real.log d)) - S N| ≤ C*(N : ℝ)^(-z/2+ε)) := by
  letI : GoldbachMajorCutoff := aquilaMajorCutoff
  apply AquilaHinge.estimateFromBase
  apply AquilaHinge.baseFromMertens
  · intro ε hε
    obtain ⟨C, hC, hM⟩ :=
      AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
        (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
          riemannHypothesis) ε hε
    refine ⟨C, hC, fun x hx => ?_⟩
    simpa only [AnalyticNumberTheory.RiemannZeta.mertensM, Int.cast_sum] using hM x hx
  · exact GoldbachGrahamMoebius.hc_moebius_aux_axer GoldbachGrahamMoebius.hc_moebius_aux_mu_littleO
  · exact GoldbachMoebiusLog.tendsto_logMoebiusSum_one
