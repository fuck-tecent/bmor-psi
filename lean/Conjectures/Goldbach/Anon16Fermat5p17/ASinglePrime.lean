import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.Goldbach.Anon16Fermat5p17.AGenerator

section
/- Adapted from Anon16Fermat5p11.Part008 by bangbangcow. -/
/- Reworked from our verified (5,5,7) Part052. -/
noncomputable section
namespace F517Good
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

theorem common_exponent (v : HeightOneSpectrum (𝓞 K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : K, v.valuation K x = 1 → v.valuation K (x^m-1) < 1 := by
  let R := (𝓞 K) ⧸ v.asIdeal
  let : Field R := Ideal.Quotient.field _
  let : Fintype R := Fintype.ofFinite R
  let m := Fintype.card R - 1
  have hp : 0 < m := Nat.sub_pos_of_lt Fintype.one_lt_card
  refine ⟨m,hp,?_⟩
  intro x hx
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [←he,map_mul,hx,hb,one_mul]
  have pow1 (u : 𝓞 K) (hu : v.valuation K (algebraMap (𝓞 K) K u) = 1) :
      Ideal.Quotient.mk v.asIdeal u ^ m = 1 := by
    apply FiniteField.pow_card_sub_one_eq_one
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (v.valuation_eq_one_iff_notMem.mp hu)
  have hmem : a^m-(b:𝓞 K)^m ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,map_pow,map_pow,pow1 a ha,pow1 _ hb,sub_self]
  have hd : v.valuation K (algebraMap (𝓞 K) K (a^m-(b:𝓞 K)^m)) < 1 :=
    (v.valuation_lt_one_iff_mem _).mpr hmem
  rw [map_sub,map_pow,map_pow,←he,mul_pow,←sub_one_mul, map_mul,map_pow,hb,one_pow,mul_one] at hd
  exact hd

variable [Algebra K L] (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
  [w.asIdeal.LiesOver v.asIdeal]

theorem extend_lt {x : K} (hx : v.valuation K x < 1) :
    w.valuation L (algebraMap K L x) < 1 := by
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) < 1 := by
    rwa [←he,map_mul,hb,mul_one]
  have hb' : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) b)) = 1 :=
    w.valuation_eq_one_iff_notMem.mpr
      (mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mpr b.property)
  have ha' : w.valuation L (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)) < 1 :=
    (w.valuation_lt_one_iff_mem _).mpr ((Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mp
      ((v.valuation_lt_one_iff_mem _).mp ha))
  have h := congrArg (algebraMap K L) he
  rw [map_mul,← IsScalarTower.algebraMap_apply (𝓞 K) K L,
    ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L] at h
  rwa [←h,map_mul,hb',mul_one] at ha'

theorem extend_strict {x y : K} (h : v.valuation K x < v.valuation K y) :
    w.valuation L (algebraMap K L x) < w.valuation L (algebraMap K L y) := by
  have hy := lt_of_le_of_lt zero_le h
  have hn : y ≠ 0 := (v.valuation K).ne_zero_iff.mp hy.ne'
  have hw : 0 < w.valuation L (algebraMap K L y) :=
    pos_iff_ne_zero.mpr ((w.valuation L).ne_zero_iff.mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hn))
  have hv := extend_lt v w (x := x/y)
    (by rw [(v.valuation K).map_div]; exact (div_lt_one₀ hy).mpr h)
  rwa [map_div₀,(w.valuation L).map_div,div_lt_one₀ hw] at hv

theorem restrict_eq {x y : K} (h : w.valuation L (algebraMap K L x) =
    w.valuation L (algebraMap K L y)) : v.valuation K x = v.valuation K y := by
  rcases lt_trichotomy (v.valuation K x) (v.valuation K y) with hx|hx|hx
  · exact False.elim ((extend_strict v w hx).ne h)
  · exact hx
  · exact False.elim ((extend_strict v w hx).ne h.symm)

omit [NumberField K] in
theorem unit_extend {a : 𝓞 K} (ha : a ∉ v.asIdeal) :
    w.valuation L (algebraMap K L (algebraMap (𝓞 K) K a)) = 1 := by
  rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L,IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  exact w.valuation_eq_one_iff_notMem.mpr (mt (Ideal.mem_of_liesOver w.asIdeal v.asIdeal _).mpr ha)

end F517Good
end
end

section
/- Adapted from Anon16Fermat5p11.Part009 by bangbangcow. -/
/- Reworked from our verified (5,5,7) Part051. -/
namespace F517Good

open Finset

variable {E Γ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation E Γ) {x t y c q : E}

theorem slope {n : ℕ} (hn : v (n : E) = 1) (ht : v t = 1) (h : v (x - t) < 1) :
    v (∑ i ∈ range n, x ^ i * t ^ (n - 1 - i)) = 1 := by
  have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x - t) < v t)).trans ht
  have hdiff (k : ℕ) : v (x^k - t^k) < 1 := by
    rw [← geom_sum₂_mul, v.map_mul]
    have hbound : v (∑ i ∈ range k, x^i * t^(k - 1 - i)) ≤ 1 := by
      apply v.map_sum_le
      intro i _
      simp [v.map_mul, v.map_pow, hx, ht]
    exact (mul_le_of_le_one_left zero_le hbound).trans_lt h
  have hbase : v ((n:E) * t^(n-1)) = 1 := by simp [v.map_mul, v.map_pow, hn, ht]
  refine (v.map_eq_of_sub_lt ?_).trans hbase
  rw [hbase, show (n:E) * t^(n-1) = ∑ _i ∈ range n, t^(n-1) by simp,
    ← Finset.sum_sub_distrib]
  apply v.map_sum_lt one_ne_zero
  intro i hi
  have hi' := mem_range.mp hi
  have hpow : t^(n-1) = t^i * t^(n-1-i) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ n-1)]
  rw [hpow, ← sub_mul, v.map_mul, v.map_pow, ht, one_pow, mul_one]
  exact hdiff i


def pick (x y q : E) : E := (y*(1-q)^2+q^2)/(1+q*(q-1)*x^8)

theorem near_case (hx : v x ≤ 1) (hy : v y < 1) (hq : v q ≤ v y ^ 2) :
    v (pick x y q) = v y := by
  have hq1 : v q ≤ v y := hq.trans (by rw [pow_two];exact mul_le_of_le_one_right zero_le hy.le)
  have hq2 := hq1.trans_lt hy
  have he : v (q-1) = 1 := by rw [v.map_sub_eq_of_lt_right (by rwa [v.map_one]),v.map_one]
  have hden : v (1+q*(q-1)*x^8) = 1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,he,mul_one,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hq2
  have hn : v (y*(1-q)^2)=v y := by
    rw [v.map_mul,v.map_pow,v.map_sub_swap,he,one_pow,mul_one]
  rw [pick,v.map_div,hden,div_one]
  by_cases h0 : v y = 0
  · have hh := le_antisymm (hq1.trans_eq h0) zero_le
    have hz : q = 0 := v.zero_iff.mp hh
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero]
    simp
  · rw [v.map_add_eq_of_lt_left,hn]
    rw [hn,v.map_pow,pow_two]
    exact (mul_le_of_le_one_right zero_le hq2.le).trans_lt
      (hq.trans_lt (by rw [pow_two];exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr h0) hy))

theorem unit_case (hx : v x ≤ 1) (hy : v y ≤ 1) (hq : v q = 1) (hu : v (q-1) < 1) :
    v (pick x y q) = 1 := by
  have hden : v (1+q*(q-1)*x^8)=1 := by
    rw [v.map_add_eq_of_lt_left,v.map_one]
    rw [v.map_mul,v.map_mul,hq,one_mul,v.map_pow,v.map_one]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)).trans_lt hu
  rw [pick,v.map_div,hden,div_one,v.map_add_eq_of_lt_right,v.map_pow,hq,one_pow]
  rw [v.map_mul,v.map_pow,v.map_pow,hq,one_pow,v.map_sub_swap]
  exact (mul_le_of_le_one_left zero_le hy).trans_lt (pow_lt_one₀ zero_le hu (by decide))

theorem far_case (hx : 1 < v x) (hy : 1 < v y) (hq : 1 < v q) :
    v (pick x y q) = v y / v x^8 := by
  have he : v (q-1) = v q := by rw [v.map_sub_eq_of_lt_left (by rwa [v.map_one])]
  have hden : v (1+q*(q-1)*x^8) = v q ^ 2 * v x ^ 8 := by
    rw [v.map_add_eq_of_lt_right,v.map_mul,v.map_mul,he,pow_two,v.map_pow]
    rw [v.map_one,v.map_mul,v.map_mul,he,v.map_pow]
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hq hq.le)
      (one_le_pow₀ hx.le)
  have hn : v (y*(1-q)^2)=v y * v q ^ 2 := by rw [v.map_mul,v.map_pow,v.map_sub_swap,he]
  rw [pick,v.map_div,hden,v.map_add_eq_of_lt_left,hn,mul_comm (v q^2),mul_div_mul_right]
  · exact (pow_pos (zero_lt_one.trans hq) _).ne'
  · rw [hn,v.map_pow]
    exact lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans hq) _) hy

theorem pick_parity (h11 : v (17:E) = 1) (ht : v t = 1) (hc : v c = 1)
    (he : y ^ 2 = c * (x^17 - t^17)) {n : ℕ} (hn : 0 < n)
    (hunit : v (x-t) = 1 → v ((x-t)^n-1) < 1) :
    v (x-t) = v (pick x y ((x-t)^n)) ^ 2 := by
  have hv := congrArg v he
  rw [v.map_pow,v.map_mul,hc,one_mul] at hv
  rcases lt_trichotomy (v (x-t)) 1 with h|h|h
  · have hx : v x = 1 := (v.map_eq_of_sub_lt (ht ▸ h : v (x-t) < v t)).trans ht
    rw [← geom_sum₂_mul,v.map_mul,slope v (n:=17) (by simpa using h11) ht h,one_mul] at hv
    have hy : v y < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [hv,one_pow];exact h)
    rw [near_case v hx.le hy,hv]
    rw [v.map_pow,hv]
    exact (pow_le_pow_of_le_one zero_le h.le hn).trans_eq (pow_one _)
  · have hx : v x ≤ 1 := by
      simpa only [sub_add_cancel] using v.map_add_le h.le ht.le
    have hy : v y ≤ 1 := by
      by_contra! hg
      have h1 : v (x^17-t^17) ≤ 1 := v.map_sub_le (by rw [v.map_pow];exact pow_le_one₀ zero_le hx)
        (by rw [v.map_pow,ht,one_pow])
      exact (one_lt_pow₀ hg (by decide : 2 ≠ 0)).not_ge (hv.trans_le h1)
    rw [unit_case v hx hy (by rw [v.map_pow,h,one_pow]) (hunit h),h,one_pow]
  · have hx : 1 < v x := by
      by_contra! hw
      exact h.not_ge (v.map_sub_le hw ht.le)
    have hgt : v (t^17) < v (x^17) := by
      rw [v.map_pow,v.map_pow,ht,one_pow]
      exact one_lt_pow₀ hx (by decide)
    rw [v.map_sub_eq_of_lt_left hgt,v.map_pow] at hv
    have hy : 1 < v y := lt_of_pow_lt_pow_left₀ 2 zero_le
      (by rw [hv,one_pow]; exact one_lt_pow₀ hx (by decide))
    rw [far_case v hx hy (by rw [v.map_pow];exact one_lt_pow₀ h hn.ne'),
      v.map_sub_eq_of_lt_left (ht.trans_lt hx),div_pow,hv,← pow_mul]
    rw [show v x ^ 17 = v x * v x ^ (8*2) by rw [mul_comm,←pow_succ],
      mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hx) _).ne']

end F517Good
end

section
/- Adapted from Anon16Fermat5p11.Part028 by bangbangcow. -/
/- Reworked from our verified (5,5,7) Part100. -/
noncomputable section
namespace F517SinglePrime
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField
variable {K : Type*} [Field K] [NumberField K]

structure Witness (K : Type*) [Field K] [NumberField K] (p : ℕ) where
  prime : Nat.Prime p
  t : 𝓞 K
  norm : (Algebra.norm ℤ t).natAbs = p
  support : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p : 𝓞 K) ∈ P → t ∈ P


variable {p : ℕ} (W : Witness K p)

theorem Witness.isPrime : Prime W.t := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton, W.norm]
  exact (Nat.prime_iff.mp W.prime).irreducible

theorem Witness.unique {P : Ideal (𝓞 K)} (hm : P.IsMaximal) (hp : (p : 𝓞 K) ∈ P) :
    Ideal.span {W.t} = P := by
  have h := (Ideal.span_singleton_prime W.isPrime.ne_zero).mpr W.isPrime
  exact (h.isMaximal (by simpa using W.isPrime.ne_zero)).eq_of_le hm.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr (W.support _ hm hp))

theorem Witness.norm_detects (x : 𝓞 K) (hn : (p : ℤ) ∣ Algebra.norm ℤ x) :
    W.t ∣ x := by
  have hd : p ∣ Ideal.absNorm (Ideal.span {x}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natCast_dvd.mp hn
  obtain ⟨P, hm, he, hdiv⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' W.prime _ hd
  have hmem : (p : 𝓞 K) ∈ P := by
    have hi : (p : ℤ) ∈ P.under ℤ := he ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  rw [← W.unique hm hmem] at hdiv
  exact Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp
    (Ideal.dvd_iff_le.mp hdiv))


theorem Witness.tnorm :
    padicValRat p (Algebra.norm ℚ (W.t : K)) = 1 := by
  rw [← Algebra.coe_norm_int]
  rcases Int.natAbs_eq_iff.mp W.norm with h|h
  · rw [h, Int.cast_natCast, padicValRat.self W.prime.one_lt]
  · rw [h, Int.cast_neg, Int.cast_natCast, padicValRat.neg, padicValRat.self W.prime.one_lt]

omit [NumberField K] in
theorem int_ne {a : 𝓞 K} (h : a ≠ 0) : (a : K) ≠ 0 :=
  fun ha => h (Subtype.ext ha)

theorem norm_ne {a : 𝓞 K} (h : a ≠ 0) : Algebra.norm ℚ (a : K) ≠ 0 :=
  mt Algebra.norm_eq_zero_iff.mp (int_ne h)

variable (w : HeightOneSpectrum (𝓞 K))

theorem Witness.int_value (hp : (p : 𝓞 K) ∈ w.asIdeal) (a : 𝓞 K) (ha : a ≠ 0) :
    w.valuation K (a:K) =
    (w.valuation K (W.t:K)) ^ padicValRat p (Algebra.norm ℚ (a:K)) := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  obtain ⟨b,hb,harr⟩ := (FiniteMultiplicity.of_prime_left W.isPrime ha).exists_eq_pow_mul_and_not_dvd
  have hb0 : b ≠ 0 := by rintro rfl; exact harr (dvd_zero _)
  have hv : w.valuation K (b:K) = 1 := by
    apply (w.valuation_eq_one_iff_notMem (K:=K) (r:=b)).mpr
    rw [← W.unique (w.isPrime.isMaximal w.ne_bot) hp, Ideal.mem_span_singleton]
    exact harr
  have hbN : padicValRat p (Algebra.norm ℚ (b:K)) = 0 := by
    rw [← Algebra.coe_norm_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd
      (fun h => harr (W.norm_detects b h)), Nat.cast_zero]
  have hfrac : (a:K) = (W.t:K) ^ multiplicity W.t a * (b:K) := by
    simpa using congrArg (algebraMap (𝓞 K) K) hb
  rw [hfrac, Valuation.map_mul, Valuation.map_pow, hv, mul_one, map_mul, map_pow,
    padicValRat.mul (pow_ne_zero _ (norm_ne W.isPrime.ne_zero)) (norm_ne hb0),
    padicValRat.pow, W.tnorm, hbN, mul_one, add_zero, zpow_natCast]

theorem Witness.field_value (hp : (p : 𝓞 K) ∈ w.asIdeal) (x : K) (hx : x ≠ 0) :
    w.valuation K x = (w.valuation K (W.t:K)) ^ padicValRat p (Algebra.norm ℚ x) := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective (𝓞 K) x
  change (a : K) / (b : K) = x at hab
  have hb0 : b ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨b,hb⟩
  have ha0 : a ≠ 0 := by
    intro he
    apply hx
    rw [← hab, he]
    simp
  have hn := (w.valuation K).ne_zero_iff.mpr (int_ne W.isPrime.ne_zero)
  have norm_div : Algebra.norm ℚ ((a:K)/(b:K)) =
      Algebra.norm ℚ (a:K) / Algebra.norm ℚ (b:K) := by
    apply (eq_div_iff (norm_ne hb0)).mpr
    rw [← map_mul, div_mul_cancel₀ _ (int_ne hb0)]
  rw [← hab, Valuation.map_div, W.int_value w hp a ha0, W.int_value w hp b hb0,
    norm_div, padicValRat.div (norm_ne ha0) (norm_ne hb0), zpow_sub₀ hn]

include W in
theorem Witness.parity (hp : (p : 𝓞 K) ∈ w.asIdeal) (x : K)
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, w.valuation K x = w.valuation K z ^ 2 := by
  let _ : Fact p.Prime := ⟨W.prime⟩
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨y,he⟩ := h
  refine ⟨(W.t : K) ^ padicValRat p y, ?_⟩
  rw [W.field_value w hp x hx, he, ← pow_two, padicValRat.pow, mul_comm,
    zpow_mul, zpow_natCast, map_zpow₀]


end F517SinglePrime
end
end

section
/- Adapted from Anon16Fermat5p11.Part029 by bangbangcow. -/
section
/- Reworked from our verified (5,5,7) Part053. -/
noncomputable section
namespace F517Good
open NumberField IsDedekindDomain Polynomial
open scoped NumberField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {A B : K[X]}

def top (B : K[X]) (t : K) (n : ℕ) :=
  B * (1 - (X-C t)^n)^2 + ((X-C t)^n)^2

def bot (t : K) (n : ℕ) :=
  1 + (X-C t)^n * ((X-C t)^n - 1) * X^8

theorem resultant_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (P : K[X]) : algebraMap K L (A.resultant P) =
      ((A.map (algebraMap K L)).roots.map (fun x => aeval x P)).prod := by
  rw [←resultant_map_map,←natDegree_map_eq_of_injective (algebraMap K L).injective A,
    resultant_eq_prod_eval _ _ _ natDegree_map_le hs,(hm.map _).leadingCoeff,one_pow,one_mul]
  simp only [eval_map_algebraMap]

theorem signed_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) :
    algebraMap K L ((-1)^A.natDegree * eval t A) =
    ((A.map (algebraMap K L)).roots.map (fun x => x-algebraMap K L t)).prod := by
  have he := resultant_prod hm hs (X-C t)
  rw [natDegree_X_sub_C,resultant_X_sub_C_right A _ _ le_rfl] at he
  simpa only [map_sub,aeval_X,aeval_C] using he

theorem pick_prod (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (t : K) (B : K[X]) (n : ℕ) :
    algebraMap K L (A.resultant (top B t n) / A.resultant (bot t n)) =
      ((A.map (algebraMap K L)).roots.map (fun x =>
        pick x (aeval x B) ((x-algebraMap K L t)^n))).prod := by
  rw [map_div₀,resultant_prod hm hs,resultant_prod hm hs,← Multiset.prod_map_div]
  simp only [pick,top,bot,map_add,map_one,map_mul,map_pow,map_sub,aeval_X,aeval_C]

theorem root_eq {x : L} {t c : K}
    (hdiv : A ∣ C c * (X^17-C (t^17)) - B^2)
    (hx : x ∈ (A.map (algebraMap K L)).roots) :
    aeval x B ^ 2 = algebraMap K L c * (x^17-(algebraMap K L t)^17) := by
  have ha : aeval x A = 0 := by rw [←eval_map_algebraMap]; exact isRoot_of_mem_roots hx
  obtain ⟨g,hg⟩ := hdiv
  have h := congrArg (aeval x) hg
  rw [map_sub,map_mul,aeval_C,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_pow,map_mul,
    ha,zero_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem product_parity {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (s : Multiset L) (f g : L → L)
    (h : ∀ x ∈ s, v (f x) = v (g x)^2) :
    v (s.map f).prod = v (s.map g).prod ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
        map_mul,map_mul,mul_pow,h a (Multiset.mem_cons_self _ _),
        ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))]

variable [NumberField K] [NumberField L] (v : HeightOneSpectrum (𝓞 K))
  (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

theorem extend_unit {x : K} (hx : v.valuation K x = 1) :
    w.valuation L (algebraMap K L x) = 1 := by
  obtain ⟨a,b,he⟩ := v.exists_primeCompl_mul_eq_of_integer x hx.le
  have hb : v.valuation K (algebraMap (𝓞 K) K b) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr b.property
  have ha : v.valuation K (algebraMap (𝓞 K) K a) = 1 := by
    rw [← he,map_mul,hx,hb,one_mul]
  have h := congrArg (algebraMap K L) he
  rw [map_mul] at h
  have hv := congrArg (w.valuation L) h
  rwa [map_mul,unit_extend v w b.property,mul_one,
    unit_extend v w (v.valuation_eq_one_iff_notMem.mp ha)] at hv

include w in
theorem parity_splits {t c : K} (h11 : v.valuation K (17:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hs : (A.map (algebraMap K L)).Splits)
    (hdiv : A ∣ C c * (X^17-C (t^17)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  obtain ⟨n,hn,hpow⟩ := common_exponent w
  refine ⟨A.resultant (top B t n) / A.resultant (bot t n), ?_⟩
  rw [←map_pow]
  apply restrict_eq v w
  rw [signed_prod hm hs,map_pow,pick_prod hm hs,map_pow]
  apply product_parity
  intro x hx
  exact pick_parity (w.valuation L) (by simpa only [map_ofNat] using extend_unit v w h11)
    (extend_unit v w ht) (extend_unit v w hc) (root_eq hdiv hx) hn (hpow _)

theorem parity {t c : K} (h11 : v.valuation K (17:K) = 1)
    (ht : v.valuation K t = 1) (hc : v.valuation K c = 1)
    (hm : A.Monic) (hdiv : A ∣ C c * (X^17-C (t^17)) - B^2) :
    ∃ z : K, v.valuation K ((-1)^A.natDegree * eval t A) = v.valuation K z ^ 2 := by
  let M := A.SplittingField
  let _ : NumberField M := NumberField.of_module_finite K M
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal (S:=𝓞 M)
  let u : HeightOneSpectrum (𝓞 M) := ⟨P,hP.isPrime,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  let _ : u.asIdeal.LiesOver v.asIdeal := hL
  exact parity_splits v u h11 ht hc hm (SplittingField.splits A) hdiv

end F517Good

end
end

section
/- Adapted from our (5,5,7) Part101 to the monic twisted degree seventeen model. -/
namespace F517Good
open NumberField Polynomial IsDedekindDomain
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem twist_equality (hf : F = X^17-C (-(5^17/4))) :
    (AdjoinRoot.root F)^17 = -(5^17/4) := by
  have h := (congrArg (AdjoinRoot.mk F) hf.symm).trans AdjoinRoot.mk_self
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

theorem c17_good (hf : F = X^17-C (-(5^17/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (170:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  let t : K := AdjoinRoot.root F
  have hu (a : 𝓞 K) (h : a ∣ 170) :
      v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr (fun h' => hv (v.asIdeal.mem_of_dvd h h'))
  have h2 : v.valuation K 2 = 1 := by simpa only [map_ofNat] using hu 2 ⟨85,by ring⟩
  have h5 : v.valuation K 5 = 1 := by simpa only [map_ofNat] using hu 5 ⟨34,by ring⟩
  have h11 : v.valuation K 17 = 1 := by simpa only [map_ofNat] using hu 17 ⟨10,by ring⟩
  have heq : t^17 = -(5^17/4:K) := twist_equality hf
  have ht : v.valuation K t = 1 := by
    have he : (v.valuation K t)^17 = 1 := by
      rw [←map_pow,heq,(v.valuation K).map_neg,(v.valuation K).map_div,
        show (4:K) = 2^2 by ring,map_pow,map_pow,h5,h2,one_pow,one_pow,div_one]
    rcases lt_trichotomy (v.valuation K t) 1 with h|h|h
    · exact False.elim ((pow_lt_one₀ zero_le h (by decide : 17 ≠ 0)).ne he)
    · exact h
    · exact False.elim ((one_lt_pow₀ h (by decide : 17 ≠ 0)).ne he.symm)
  let ι := algebraMap ℚ K
  have h : A.map ι ∣ C (1:K) * (X^17-C (t^17)) - (V.map ι)^2 := by
    rw [hf] at hp
    have h' := Polynomial.map_dvd ι hp
    rw [Polynomial.map_sub,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_pow,map_X,map_C,map_neg,map_div₀,map_pow,map_ofNat,map_ofNat] at h'
    rw [heq,C_1,one_mul]
    exact h'
  obtain ⟨z,hz⟩ := parity v h11 ht (map_one _) (ha.map ι) h
  rw [natDegree_map_eq_of_injective ι.injective,eval_map_algebraMap] at hz
  refine ⟨z,?_⟩
  rw [map_mul,map_pow,map_neg,map_one,←AdjoinRoot.aeval_eq]
  exact hz
end
end F517Good

end
end

section
/- Adapted from Anon16Fermat5p11.Part010 by bangbangcow. -/
/-! Signed norms and the resultant identity over the rational numbers. -/
noncomputable section
namespace F517Norm
open Polynomial


theorem resultant_prod {P : ℚ[X]} (hp : P.Monic) (Q : ℚ[X]) {n : ℕ}
    (hq : Q.natDegree ≤ n) :
    algebraMap ℚ (AlgebraicClosure ℚ) (resultant P Q P.natDegree n) =
      ((P.aroots (AlgebraicClosure ℚ)).map (fun z => aeval z Q)).prod := by
  let ι := algebraMap ℚ (AlgebraicClosure ℚ)
  have he := resultant_eq_prod_eval (P.map ι) (Q.map ι) n (natDegree_map_le.trans hq)
    (IsAlgClosed.splits _)
  rw [hp.natDegree_map,resultant_map_map,(hp.map ι).leadingCoeff,one_pow,one_mul] at he
  simpa only [ι,aroots_def,eval_map_algebraMap] using he

theorem norm_resultant {f : ℚ[X]} [Fact (Irreducible f)] (hf : f.Monic) (A : ℚ[X]) {n : ℕ} (ha : A.natDegree ≤ n) :
    Algebra.norm ℚ (AdjoinRoot.mk f A) = resultant f A f.natDegree n := by
  classical
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let _ : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hf.ne_zero
    rw [hf.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [Algebra.norm_eq_prod_embeddings,resultant_prod hf _ ha]
  let e : (AdjoinRoot f →ₐ[ℚ] (AlgebraicClosure ℚ)) ≃ {z // z ∈ (minpoly ℚ pb.gen).aroots (AlgebraicClosure ℚ)} := pb.liftEquiv'
  rw [Fintype.prod_equiv e (fun σ => σ (AdjoinRoot.mk f A)) (fun z => aeval z.val A) ?_]
  · rw [Finset.prod_mem_multiset _ _ (fun z => aeval z A) (by intro z; rfl),
      Finset.prod_eq_multiset_prod,Multiset.toFinset_val,he,Multiset.dedup_eq_self.mpr]
    exact nodup_roots (Fact.out : Irreducible f).separable.map
  · intro σ
    rw [show (e σ).val = σ pb.gen from pb.liftEquiv'_apply_coe _,
      aeval_algHom_apply,show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    exact congrArg σ (AdjoinRoot.aeval_eq A).symm

theorem resultant_square {f A V : ℚ[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    resultant A f = (resultant A V)^2 := by
  apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
  rw [map_pow,resultant_prod ha _ le_rfl,resultant_prod ha _ le_rfl,←Multiset.prod_map_pow]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have hzero : aeval z A = 0 := by
    rw [aroots_def,mem_roots (ha.map _).ne_zero,IsRoot.def,eval_map_algebraMap] at hz
    exact hz
  obtain ⟨W,hw⟩ := hv
  have hm := congrArg (aeval z) hw
  rw [map_sub,map_pow,map_mul,hzero,zero_mul] at hm
  exact sub_eq_zero.mp hm

theorem signed_norm_square {f : ℚ[X]} [Fact (Irreducible f)] (hf : f.Monic)
    {A V : ℚ[X]} (ha : A.Monic) (hv : A ∣ f - V^2) :
    IsSquare (Algebra.norm ℚ (AdjoinRoot.mk f ((-1)^A.natDegree*A))) := by
  have hd : (C ((-1:ℚ)^A.natDegree)*A).natDegree ≤ A.natDegree := natDegree_C_mul_le _ _
  rw [show ((-1:ℚ[X])^A.natDegree*A)=C ((-1:ℚ)^A.natDegree)*A by
    rw [map_pow,map_neg,map_one],norm_resultant hf _ hd,resultant_C_mul_right,
    resultant_comm f A,← pow_mul,Nat.mul_comm A.natDegree,←mul_assoc,←sq,←pow_mul,
    mul_comm _ 2,pow_mul,neg_one_sq,one_pow,one_mul,resultant_square ha hv]
  exact ⟨_,sq _⟩

end F517Norm
end
end

section
/- Adapted from Anon16Fermat5p11.Part063 by bangbangcow. -/
noncomputable section
namespace F517Good
open F517SinglePrime NumberField IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ}

theorem norm_uniformizer (hd : Module.finrank ℚ K = 17) {t : 𝓞 K}
    (h : Associated (t^17) (p:𝓞 K)) : (Algebra.norm ℤ t).natAbs = p := by
  have hnorm := h.map (Algebra.norm ℤ)
  rw [map_pow,Algebra.norm_natCast,RingOfIntegers.rank,hd] at hnorm
  have ha := Int.associated_iff_natAbs.mp hnorm
  rw [Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at ha
  exact Nat.pow_left_injective (by decide : 17 ≠ 0) ha

def witness_uniformizer (hd : Module.finrank ℚ K = 17) (hp : p.Prime)
    {t : 𝓞 K} (h : Associated (t^17) (p:𝓞 K)) : Witness K p where
  prime := hp
  t := t
  norm := norm_uniformizer hd h
  support := fun P hm hP => hm.isPrime.mem_of_pow_mem 17 (P.mem_of_dvd h.symm.dvd hP)

set_option maxHeartbeats 1800000 in
theorem uniformizer_seventeen {R : Type*} [CommRing R] [IsDomain R] {b : R} (h : b^17 = 2) :
    Associated ((-b^4 - 1)^17) (17:R) := by
  let t := -b^4 - 1
  have h2 : t^2 = b^8 + 2*b^4 + 1 := by
    unfold t
    ring
  have h4 : t^4 = b^16 + 4*b^12 + 6*b^8 + 4*b^4 + 1 := by
    rw [show t^4 = t^(2*2) by rfl,pow_mul,h2]
    ring
  have h8 : t^8 = 70*b^16 + 2*b^15 + 56*b^12 + 16*b^11 + 28*b^8 + 56*b^7 + 8*b^4 + 112*b^3 + 1 := by
    rw [show t^8 = t^(4*2) by rfl,pow_mul,h4]
    linear_combination (b^15 + 8*b^11 + 28*b^7 + 56*b^3)*h
  have h16 : t^16 = 1820*b^16 + 25740*b^15 + 7280*b^14 + 8*b^13 + 560*b^12 + 22880*b^11 + 17472*b^10 + 128*b^9 + 120*b^8 + 16016*b^7 + 32032*b^6 + 960*b^5 + 16*b^4 + 8736*b^3 + 45760*b^2 + 4480*b + 1 := by
    rw [show t^16 = t^(8*2) by rfl,pow_mul,h8]
    linear_combination (4900*b^15 + 280*b^14 + 4*b^13 + 7840*b^11 + 2464*b^10 + 64*b^9 + 7056*b^7 + 9744*b^6 + 480*b^5 + 4256*b^3 + 22880*b^2 + 2240*b)*h
  have h17 : t^17 = -2380*b^16 - 48620*b^15 - 24752*b^14 - 136*b^13 - 680*b^12 - 38896*b^11 - 49504*b^10 - 1088*b^9 - 136*b^8 - 24752*b^7 - 77792*b^6 - 5440*b^5 - 17*b^4 - 12376*b^3 - 97240*b^2 - 19040*b - 17 := by
    rw [show t^17 = t^(16+1) by rfl,pow_succ,h16]
    unfold t
    linear_combination (-1820*b^3 - 25740*b^2 - 7280*b - 8)*h
  change Associated (t^17) (17:R)
  rw [h17]
  apply associated_of_dvd_dvd
  · exact ⟨-2819822045*b^16 + 1325938818*b^15 + 5100713940*b^14 + 6414094928*b^13 + 4340588153*b^12 - 276620374*b^11 - 5135238052*b^10 - 7605712104*b^9 - 6137663433*b^8 - 1197163466*b^7 + 4816075492*b^6 + 8713347304*b^5 + 8189181121*b^4 + 3153790170*b^3 - 4029627204*b^2 - 9625451560*b - 10446657201, by linear_combination -(6711176467100*b^15 + 133944013441060*b^14 - 6810609250520*b^13 - 295698399516456*b^12 - 446699615335028*b^11 - 261058254396356*b^10 + 1910863045928*b^9 + 8703193581608*b^8 + 5543289315836*b^7 + 68116984086212*b^6 + 177940288726072*b^5 - 225477875040040*b^4 - 570968613372623*b^3 - 599585023795054*b^2 - 99533992891780*b - 88796586200)*h⟩
  · exact ⟨-140*b^16 - 2860*b^15 - 1456*b^14 - 8*b^13 - 40*b^12 - 2288*b^11 - 2912*b^10 - 64*b^9 - 8*b^8 - 1456*b^7 - 4576*b^6 - 320*b^5 - b^4 - 728*b^3 - 5720*b^2 - 1120*b - 1, by ring⟩
end F517Good
end
end

section
/- Adapted from Anon16Fermat5p11.Part071 by bangbangcow. -/
namespace F517Good
open NumberField Polynomial IsDedekindDomain Fermat517.NormCert
open scoped NumberField
noncomputable section

variable {F : ℚ[X]} [Fact (Irreducible F)]

theorem c17_parity_except_five (hf : F = X^17-C (-(5^17/4))) {A V : ℚ[X]} (ha : A.Monic)
    (hp : A ∣ F - V^2) (v : HeightOneSpectrum (𝓞 (AdjoinRoot F)))
    (hv : (5:𝓞 (AdjoinRoot F)) ∉ v.asIdeal) :
    ∃ z : AdjoinRoot F, v.valuation (AdjoinRoot F) (AdjoinRoot.mk F ((-1)^A.natDegree*A)) =
      v.valuation (AdjoinRoot F) z ^ 2 := by
  let K := AdjoinRoot F
  by_cases h : (170:𝓞 K) ∈ v.asIdeal
  · have hm : F.Monic := by rw [hf]; monicity!
    have hd : Module.finrank ℚ K = 17 := by
      have hdeg : F.natDegree = 17 := by rw [hf,natDegree_X_pow_sub_C]
      exact (AdjoinRoot.powerBasis hm.ne_zero).finrank.trans
        ((AdjoinRoot.powerBasis_dim hm.ne_zero).trans hdeg)
    have hn := F517Norm.signed_norm_square hm ha hp
    have hβ := twist_to_pure (twist_equality hf)
    let b : 𝓞 K := ⟨_,integral_generator hβ⟩
    have hb : b^17 = 2 := by
      apply RingOfIntegers.ext
      rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
      exact hβ
    rw [show (170:𝓞 K) = 2*(5*17) by ring] at h
    rcases v.isPrime.mem_or_mem h with h2|hrest
    · have h2a : Associated (b^17) (↑(2:ℕ):𝓞 K) := by rw [hb,Nat.cast_ofNat]
      exact (witness_uniformizer hd (by decide : Nat.Prime 2) h2a).parity v h2 _ hn
    rcases v.isPrime.mem_or_mem hrest with h5|h11
    · exact (hv h5).elim
    · exact (witness_uniformizer hd (by decide : Nat.Prime 17)
        (uniformizer_seventeen hb)).parity v h11 _ hn
  · exact c17_good hf ha hp v h
end
end F517Good
end
