import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit11
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

section
namespace Erdos408.TypeII
open Finset Real
noncomputable def cmul (loc : ℕ → ℝ) : ℕ →* ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p e => loc p ^ e
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [mul_eq_zero, hm, hn, or_self, ite_false, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem cmul_apply {loc: ℕ → ℝ} {n: ℕ} (hn: n ≠ 0) :
    cmul loc n = n.factorization.prod fun p e => loc p ^ e := by
  simp [cmul, hn]
theorem cmul_prime_pow (loc: ℕ → ℝ) {p: ℕ} (hp: p.Prime) (e: ℕ) :
    cmul loc (p ^ e) = loc p ^ e := by
  rw [cmul_apply (pow_ne_zero _ hp.ne_zero), hp.factorization_pow]
  exact Finsupp.prod_single_index (pow_zero _)
theorem cmul_prime (loc: ℕ → ℝ) {p: ℕ} (hp: p.Prime): cmul loc p = loc p := by
  simpa using cmul_prime_pow loc hp 1
theorem cmul_nonneg {loc: ℕ → ℝ} (h0: ∀ p, p.Prime → 0 ≤ loc p) (n: ℕ) :
    0 ≤ cmul loc n := by
  by_cases hn : n = 0
  · simp [cmul, hn]
  rw [cmul_apply hn]
  exact Finset.prod_nonneg fun p hp =>
    pow_nonneg (h0 p (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp))) _
theorem cmul_mul_loc (loc loc' : ℕ → ℝ) (n: ℕ) :
    cmul (fun p => loc p * loc' p) n = cmul loc n * cmul loc' n := by
  by_cases hn : n = 0
  · simp [cmul, hn]
  rw [cmul_apply hn, cmul_apply hn, cmul_apply hn, ← Finsupp.prod_mul]
  exact Finsupp.prod_congr fun p _ => mul_pow _ _ _
theorem natCast_eq_factorization_prod {n: ℕ} (hn: n ≠ 0) :
    (n : ℝ) = n.factorization.prod fun p e => (p : ℝ) ^ e := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  push_cast
  rfl
theorem cmul_rpow (θ: ℝ) {n: ℕ} (hn: n ≠ 0) :
    cmul (fun p => (p : ℝ) ^ θ) n = (n : ℝ) ^ θ := by
  rw [cmul_apply hn, natCast_eq_factorization_prod hn, Finsupp.prod, Finsupp.prod,
    ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  exact prod_congr rfl fun p _ => (Real.rpow_pow_comm (Nat.cast_nonneg p) θ _)
theorem cmul_inv {n: ℕ} (hn: n ≠ 0): cmul (fun p => (p: ℝ)⁻¹) n = (n: ℝ)⁻¹ := by
  have h := cmul_rpow (-1) hn
  simp only [Real.rpow_neg_one] at h
  exact h
theorem cmul_div {loc: ℕ → ℝ} {n: ℕ} (hn: n ≠ 0) :
    cmul loc n / n = cmul (fun p => loc p / p) n := by
  rw [div_eq_mul_inv, ← cmul_inv hn, ← cmul_mul_loc]
  rfl
theorem cmul_congr {loc loc' : ℕ → ℝ} {n: ℕ} (h: ∀ p ∈ n.primeFactors, loc p = loc' p) :
    cmul loc n = cmul loc' n := by
  by_cases hn : n = 0
  · simp [cmul, hn]
  rw [cmul_apply hn, cmul_apply hn]
  exact Finsupp.prod_congr fun p hp => by
    rw [h p (Nat.support_factorization n ▸ hp)]
theorem cmul_eq_zero {loc: ℕ → ℝ} {n p: ℕ} (hp: p ∈ n.primeFactors) (h: loc p = 0) :
    cmul loc n = 0 := by
  have hn : n ≠ 0 := (Nat.mem_primeFactors.1 hp).2.2
  rw [cmul_apply hn, Finsupp.prod]
  refine Finset.prod_eq_zero (Nat.support_factorization n ▸ hp) ?_
  rw [h, zero_pow]
  exact ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)).ne'
theorem sum_cmul_le_prod {loc: ℕ → ℝ} (h0: ∀ p, p.Prime → 0 ≤ loc p)
    (h1 : ∀ p, p.Prime → loc p < 1) (N : ℕ) :
    ∑ m ∈ Icc 1 N, cmul loc m ≤ ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - loc p)⁻¹ := by
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖cmul loc p‖ < 1 := fun {p} hp => by
    rw [cmul_prime loc hp, Real.norm_of_nonneg (h0 p hp)]
    exact h1 p hp
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    hnorm (range (N + 1))).2
  have hprod : ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - cmul loc p)⁻¹ =
      ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - loc p)⁻¹ :=
    prod_congr rfl fun p hp => by rw [cmul_prime loc (mem_filter.1 hp).2]
  rw [hprod] at hsum
  have hmem : ∀ m ∈ Icc 1 N, m ∈ Nat.factoredNumbers (range (N + 1)) := by
    intro m hm
    obtain ⟨h1m, hmN⟩ := mem_Icc.1 hm
    refine ⟨by omega, fun p hp => mem_range.2 ?_⟩
    have := Nat.le_of_mem_primeFactorsList hp
    omega
  let s : Finset (Nat.factoredNumbers (range (N + 1))) :=
    (Icc 1 N).attach.map ⟨fun m => ⟨m.1, hmem m.1 m.2⟩, fun a b h => by
      exact Subtype.ext (congrArg Subtype.val h :)⟩
  have hs : ∑ m ∈ Icc 1 N, cmul loc m = ∑ m ∈ s, cmul loc m := by
    rw [sum_map, ← sum_attach]
    rfl
  rw [hs]
  exact sum_le_hasSum s (fun m _ => cmul_nonneg h0 m) hsum
theorem prod_inv_one_sub_le_exp {ι: Type*} (S: Finset ι) (y: ι → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ y i) (h1 : ∀ i ∈ S, y i ≤ 1 / 2) :
    ∏ i ∈ S, (1 - y i)⁻¹ ≤ Real.exp (2 * ∑ i ∈ S, y i) := by
  rw [mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => inv_nonneg.2 (by linarith [h1 i hi])) fun i hi => ?_
  have hy0 := h0 i hi
  have hy1 := h1 i hi
  have hpos : 0 < 1 - y i := by linarith
  calc (1 - y i)⁻¹ ≤ 1 + 2 * y i := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        nlinarith
    _ ≤ Real.exp (2 * y i) := by linarith [Real.add_one_le_exp (2 * y i)]
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
theorem mem_primesIcc {a b: ℝ} {p: ℕ} :
    p ∈ primesIcc a b ↔ p.Prime ∧ ⌈a⌉₊ ≤ p ∧ p ≤ ⌊b⌋₊ := by
  simp only [primesIcc, mem_filter, mem_Icc]
  tauto
theorem primesIcc_two_eq (y: ℝ): primesIcc 2 y = (Ioc 0 ⌊y⌋₊).filter Nat.Prime := by
  ext p
  rw [mem_primesIcc, mem_filter, mem_Ioc]
  have h2 : ⌈(2 : ℝ)⌉₊ = 2 := by norm_num
  rw [h2]
  constructor
  · rintro ⟨hp, -, h⟩
    exact ⟨⟨hp.pos, h⟩, hp⟩
  · rintro ⟨⟨-, h⟩, hp⟩
    exact ⟨hp, hp.two_le, h⟩
theorem mertens_third_lower: ∃ c₃: ℝ, 0 < c₃ ∧ ∀ y: ℝ, 2 ≤ y →
    c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p) := by
  obtain ⟨C, hC⟩ := Mertens.E₃.abs_le
  refine ⟨Real.exp (-eulerMascheroniConstant) * Real.exp (-(|C| / Real.log 2)), by positivity,
    fun y hy => ?_⟩
  have hly : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlpos : 0 < Real.log y := lt_of_lt_of_le hl2 hly
  rw [primesIcc_two_eq, Mertens.prod_one_minus_div_prime_eq (by linarith)]
  have hE := hC y hy
  have hE' : -(|C| / Real.log 2) ≤ Mertens.E₃ y := by
    have h1 : C / Real.log y ≤ |C| / Real.log 2 := by
      calc C / Real.log y ≤ |C| / Real.log y := by gcongr; exact le_abs_self C
        _ ≤ |C| / Real.log 2 := div_le_div_of_nonneg_left (abs_nonneg C) hl2 hly
    have := neg_abs_le (Mertens.E₃ y)
    rw [abs_le] at hE
    linarith
  gcongr
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
section Strip
variable (P: Finset ℕ)
noncomputable def partPrimes (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p ∈ P, p ^ n.factorization p
theorem stripPrimes_eq_prod (n: ℕ) :
    stripPrimes P n = (n.factorization.filter (· ∉ P)).prod (· ^ ·) := by
  rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
  rfl
theorem factorization_stripPrimes (n: ℕ) :
    (stripPrimes P n).factorization = n.factorization.filter (· ∉ P) := by
  rw [stripPrimes_eq_prod]
  refine Nat.prod_pow_factorization_eq_self fun p hp => ?_
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1
theorem primeFactors_stripPrimes (n: ℕ) :
    (stripPrimes P n).primeFactors = n.primeFactors.filter (· ∉ P) := by
  rw [← Nat.support_factorization, factorization_stripPrimes, Finsupp.support_filter,
    Nat.support_factorization]
theorem stripPrimes_ne_zero (n: ℕ): stripPrimes P n ≠ 0 := by
  unfold stripPrimes
  exact prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
theorem partPrimes_ne_zero (n: ℕ): partPrimes P n ≠ 0 := by
  unfold partPrimes
  exact prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
theorem stripPrimes_mul_partPrimes {n: ℕ} (hn: n ≠ 0) :
    stripPrimes P n * partPrimes P n = n := by
  have h := Finsupp.prod_filter_mul_prod_filter_not (f := n.factorization) (p := (· ∉ P))
    (g := (· ^ ·))
  have hpart : (n.factorization.filter fun a => ¬a ∉ P).prod (· ^ ·) = partPrimes P n := by
    rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
    unfold partPrimes
    simp only [not_not]
  rw [Nat.prod_factorization_pow_eq_self hn, ← stripPrimes_eq_prod, hpart] at h
  exact h
theorem stripPrimes_dvd (n: ℕ): stripPrimes P n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  exact Dvd.intro _ (stripPrimes_mul_partPrimes P hn)
theorem stripPrimes_le {n: ℕ} (hn: n ≠ 0): stripPrimes P n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (stripPrimes_dvd P n)
theorem partPrimes_eq_prod (n: ℕ) :
    partPrimes P n = (n.factorization.filter (· ∈ P)).prod (· ^ ·) := by
  rw [Finsupp.prod_filter_index, Finsupp.support_filter, Nat.support_factorization]
  rfl
theorem factorization_partPrimes (n: ℕ) :
    (partPrimes P n).factorization = n.factorization.filter (· ∈ P) := by
  rw [partPrimes_eq_prod]
  refine Nat.prod_pow_factorization_eq_self fun p hp => ?_
  rw [Finsupp.support_filter, mem_filter, Nat.support_factorization] at hp
  exact Nat.prime_of_mem_primeFactors hp.1
theorem primeFactors_partPrimes (n: ℕ) :
    (partPrimes P n).primeFactors = n.primeFactors.filter (· ∈ P) := by
  rw [← Nat.support_factorization, factorization_partPrimes, Finsupp.support_filter,
    Nat.support_factorization]
theorem partPrimes_le {n: ℕ} (hn: n ≠ 0): partPrimes P n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Dvd.intro_left _ (stripPrimes_mul_partPrimes P hn))
theorem log_eq_log_stripPrimes_add {n: ℕ} (hn: n ≠ 0) :
    Real.log n = Real.log (stripPrimes P n) +
      ∑ p ∈ n.primeFactors with p ∈ P, (n.factorization p : ℝ) * Real.log p := by
  conv_lhs => rw [← stripPrimes_mul_partPrimes P hn]
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast stripPrimes_ne_zero P n)
    (by exact_mod_cast partPrimes_ne_zero P n)]
  congr 1
  unfold partPrimes
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).ne_zero
    positivity)]
  refine sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow]
end Strip
noncomputable def proxyLoc (x : ℝ) (j : ℕ) (p : ℕ) : ℝ :=
  if p ∈ candidatePrimes x then (j : ℝ)⁻¹ else if (p : ℝ) ≤ proxyCutoff x then 0 else 1
theorem dampedWeight_eq_cmul (x: ℝ) (j: ℕ) {n: ℕ} (hn: n ≠ 0) :
    dampedWeight x j n = cmul (proxyLoc x j) n := by
  rw [cmul_apply hn, Finsupp.prod, Nat.support_factorization,
    ← prod_filter_mul_prod_filter_not n.primeFactors (· ∈ candidatePrimes x)]
  have h1 : ∏ p ∈ n.primeFactors with p ∈ candidatePrimes x,
      proxyLoc x j p ^ n.factorization p = ((j : ℝ)⁻¹) ^ candidateOmega x n := by
    rw [candidateOmega, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun p hp => by simp [proxyLoc, (mem_filter.1 hp).2]
  rw [h1, dampedWeight, candidateStrip, primeFactors_stripPrimes]
  split_ifs with h
  · rw [prod_eq_one fun p hp => ?_, mul_one]
    obtain ⟨hpn, hpP⟩ := mem_filter.1 hp
    have := h p (mem_filter.2 ⟨hpn, hpP⟩)
    simp [proxyLoc, hpP, not_le.2 this]
  · push Not at h
    obtain ⟨p, hp, hpY⟩ := h
    rw [prod_eq_zero hp, mul_zero]
    obtain ⟨hpn, hpP⟩ := mem_filter.1 hp
    have hv : n.factorization p ≠ 0 :=
      (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hpn) |>.ne'
    simp [proxyLoc, hpP, hpY, hv]
theorem dampedWeight_nonneg (x: ℝ) (j n: ℕ): 0 ≤ dampedWeight x j n := by
  unfold dampedWeight
  split_ifs
  · positivity
  · exact le_rfl
theorem dampedWeight_le_one (x: ℝ) {j: ℕ} (hj: 1 ≤ j) (n: ℕ): dampedWeight x j n ≤ 1 := by
  unfold dampedWeight
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hj')
  · exact zero_le_one
theorem mem_candidatePrimes {x: ℝ} (hL: 1 ≤ Real.log x) {p: ℕ} (hp: p ∈ candidatePrimes x) :
    p.Prime ∧ Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
  unfold candidatePrimes at hp
  obtain ⟨G, hG, hpG⟩ := mem_biUnion.1 hp
  have key : ∀ a b : ℝ, 28 / 100 ≤ a → b ≤ 45 / 100 → G ∈ doublingGroups x a b →
      p.Prime ∧ Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
    intro a b ha hb hGab
    unfold doublingGroups at hGab
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hGab
    have hi2 := (mem_filter.1 hi).2
    unfold dyadicGroup at hpG
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIcc.1 hpG
    have hLa : Real.log x ^ (28 / 100 : ℝ) ≤ Real.log x ^ a :=
      Real.rpow_le_rpow_of_exponent_le hL ha
    have hLb : Real.log x ^ b ≤ Real.log x ^ (45 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL hb
    have h2i : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hLa0 : 0 ≤ Real.log x ^ a := by positivity
    refine ⟨hpp, ?_, ?_⟩
    · calc Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ Real.exp (2 ^ i * Real.log x ^ a) := by
            gcongr; nlinarith
        _ ≤ ⌈Real.exp (2 ^ i * Real.log x ^ a)⌉₊ := Nat.le_ceil _
        _ ≤ p := by exact_mod_cast hlo
    · rw [Nat.floor_natCast] at hhi
      have hlt : p < ⌈Real.exp (2 * (2 ^ i * Real.log x ^ a))⌉₊ := by
        have := Nat.ceil_pos.2 (Real.exp_pos (2 * (2 ^ i * Real.log x ^ a)))
        omega
      have hlt' := Nat.lt_ceil.1 hlt
      calc (p : ℝ) ≤ Real.exp (2 * (2 ^ i * Real.log x ^ a)) := hlt'.le
        _ ≤ Real.exp (Real.log x ^ (45 / 100 : ℝ)) := by
          gcongr
          calc 2 * (2 ^ i * Real.log x ^ a) = 2 ^ (i + 1) * Real.log x ^ a := by ring
            _ ≤ Real.log x ^ b := hi2
            _ ≤ _ := hLb
  rcases mem_union.1 hG with h | h
  · exact key _ _ le_rfl (by norm_num) h
  · exact key _ _ (by norm_num) le_rfl h
theorem prod_le_dampedDensity {x: ℝ} (hL: 1 ≤ Real.log x) {j: ℕ} (hj: 1 ≤ j) :
    0 < ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) ∧
      ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) ≤ dampedDensity x j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpos : 0 < ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
    prod_pos fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
  refine ⟨hpos, ?_⟩
  unfold dampedDensity
  refine le_mul_of_one_le_right hpos.le (one_le_prod₀ fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
  have ht : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have := inv_le_one_of_one_le₀ hj'
    linarith
  have ht0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
  rw [one_le_inv₀ (by linarith)]
  linarith
theorem dampedDensity_pos {x: ℝ} (hL: 1 ≤ Real.log x) {j: ℕ} (hj: 1 ≤ j) :
    0 < dampedDensity x j :=
  lt_of_lt_of_le (prod_le_dampedDensity hL hj).1 (prod_le_dampedDensity hL hj).2
theorem unstrippedProxy_le {x γ: ℝ} (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ) {j: ℕ}
    (hj : 1 ≤ j) (n : ℕ) :
    0 ≤ unstrippedProxy x γ j n ∧ unstrippedProxy x γ j n ≤
      (if x ^ γ < n then dampedWeight x j n else 0) /
        (dampedDensity x j * (γ * Real.log x)) := by
  have hD := dampedDensity_pos hL hj
  have hg := dampedWeight_nonneg x j n
  unfold unstrippedProxy
  split_ifs with h
  · have hn : γ * Real.log x < Real.log n := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_lt_log (by positivity) h
    have hγL : 0 < γ * Real.log x := by positivity
    refine ⟨div_nonneg hg (mul_nonneg hD.le (hγL.trans hn).le), ?_⟩
    exact div_le_div_of_nonneg_left hg (by positivity)
      (mul_le_mul_of_nonneg_left hn.le hD.le)
  · simp
theorem strippedProxy_le {x γ: ℝ} (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ) {j: ℕ}
    (hj : 1 ≤ j) (n : ℕ) :
    0 ≤ strippedProxy x γ j n ∧ strippedProxy x γ j n ≤
      (if x ^ γ < n then dampedWeight x j n else 0) /
        (dampedDensity x j * (γ * Real.log x)) := by
  have hD := dampedDensity_pos hL hj
  have hg := dampedWeight_nonneg x j n
  have hxγ : 1 ≤ x ^ γ := Real.one_le_rpow hx.le hγ.le
  unfold strippedProxy
  split_ifs with h h'
  · have hn : γ * Real.log x < Real.log (candidateStrip x n) := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_lt_log (by positivity) h
    have hγL : 0 < γ * Real.log x := by positivity
    refine ⟨div_nonneg hg (mul_nonneg hD.le (hγL.trans hn).le), ?_⟩
    exact div_le_div_of_nonneg_left hg (by positivity)
      (mul_le_mul_of_nonneg_left hn.le hD.le)
  · exfalso
    apply h'
    rcases eq_or_ne n 0 with rfl | hn
    · simp [candidateStrip, stripPrimes] at h
      linarith
    exact lt_of_lt_of_le h (by exact_mod_cast stripPrimes_le _ hn)
  · exact ⟨le_rfl, div_nonneg hg (mul_nonneg hD.le (by positivity))⟩
  · simp
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Filter Real
theorem tendsto_logLog: Tendsto logLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_log_atTop
theorem tendsto_logLogLog: Tendsto logLogLog atTop atTop :=
  tendsto_log_atTop.comp tendsto_logLog
theorem exp_logLogLog {x: ℝ} (h: 0 < logLog x): Real.exp (logLogLog x) = logLog x :=
  Real.exp_log h
theorem log_rpow_eq_exp {x: ℝ} (h: 0 < Real.log x) (ε: ℝ) :
    Real.log x ^ ε = Real.exp (ε * logLog x) := by
  rw [rpow_def_of_pos h, logLog, mul_comm]
theorem eventually_le_logLogLog (A: ℝ): ∀ᶠ x: ℝ in atTop, A ≤ logLogLog x :=
  tendsto_logLogLog.eventually_ge_atTop A
theorem eventually_le_logLog (A: ℝ): ∀ᶠ x: ℝ in atTop, A ≤ logLog x :=
  tendsto_logLog.eventually_ge_atTop A
theorem eventually_le_log (A: ℝ): ∀ᶠ x: ℝ in atTop, A ≤ Real.log x :=
  tendsto_log_atTop.eventually_ge_atTop A
theorem eventually_sq_le_logLog (A ε: ℝ) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, A * (logLogLog x ^ 2 + 1) ≤ ε * logLog x := by
  have hlim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_logLogLog
  have hA : 0 < |A| + 1 := by positivity
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * (|A| + 1)) by positivity))
  filter_upwards [hev, eventually_le_logLogLog 1, eventually_le_logLog 1,
    eventually_le_logLog (2 * (|A| + 1) / ε)] with x hx hs hT hT'
  simp only [Function.comp] at hx
  have hTpos : 0 < logLog x := by linarith
  rw [Real.exp_neg, exp_logLogLog hTpos, ← div_eq_mul_inv, div_lt_iff₀ hTpos] at hx
  have hs2 : 1 ≤ logLogLog x ^ 2 := by nlinarith
  have hAA : A * (logLogLog x ^ 2 + 1) ≤ (|A| + 1) * (2 * logLogLog x ^ 2) := by
    have := le_abs_self A
    nlinarith
  have h2 : (|A| + 1) * (2 * logLogLog x ^ 2) ≤ ε * logLog x := by
    have := mul_lt_mul_of_pos_left hx (show 0 < 2 * (|A| + 1) by positivity)
    have hε' : 2 * (|A| + 1) * (ε / (2 * (|A| + 1)) * logLog x) = ε * logLog x := by
      field_simp
    nlinarith
  linarith
theorem eventually_exp_le_log_rpow (A ε: ℝ) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.exp (A * (logLogLog x ^ 2 + 1)) ≤ Real.log x ^ ε := by
  filter_upwards [eventually_sq_le_logLog A ε hε, eventually_le_log 1] with x hx hL
  rw [log_rpow_eq_exp (by linarith)]
  exact Real.exp_le_exp.2 hx
theorem logLog_rpow_le_exp {x: ℝ} (hT: 0 < logLog x) (hs: 0 ≤ logLogLog x) (A: ℝ) :
    logLog x ^ A ≤ Real.exp (|A| * (logLogLog x ^ 2 + 1)) := by
  rw [rpow_def_of_pos hT]
  apply Real.exp_le_exp.2
  rw [show Real.log (logLog x) = logLogLog x from rfl]
  have h1 : logLogLog x ≤ logLogLog x ^ 2 + 1 := by nlinarith
  calc logLogLog x * A ≤ logLogLog x * |A| :=
        mul_le_mul_of_nonneg_left (le_abs_self A) hs
    _ ≤ (logLogLog x ^ 2 + 1) * |A| := mul_le_mul_of_nonneg_right h1 (abs_nonneg A)
    _ = _ := mul_comm _ _
theorem eventually_logLog_rpow_le (A ε: ℝ) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ A ≤ Real.log x ^ ε := by
  filter_upwards [eventually_exp_le_log_rpow |A| ε hε, eventually_le_logLog 1,
    eventually_le_logLogLog 0] with x hx hT hs
  exact (logLog_rpow_le_exp (by linarith) hs A).trans hx
theorem sieveDepth_le {Ch x: ℝ} (hs: 0 ≤ logLogLog x) :
    (sieveDepth Ch x : ℝ) ≤ 2 * (|Ch| * logLogLog x + 1) := by
  unfold sieveDepth
  push_cast
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ |Ch| * logLogLog x by positivity)
  have h2 : ⌈Ch * logLogLog x⌉₊ ≤ ⌈|Ch| * logLogLog x⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right (le_abs_self Ch) hs)
  have h3 : (⌈Ch * logLogLog x⌉₊ : ℝ) ≤ ⌈|Ch| * logLogLog x⌉₊ := by exact_mod_cast h2
  linarith
theorem eventually_presieveExponent_bounds (c Ch: ℝ) (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop, logLog x ^ (-21 : ℝ) ≤ presieveExponent c Ch x ∧
      presieveExponent c Ch x ≤ 1 := by
  filter_upwards [eventually_sq_le_logLog (4 * (8 * |Ch| + 11) / c) 1 one_pos,
    eventually_le_logLog c, eventually_le_logLog 1, eventually_le_logLogLog 0]
    with x hx hTc hT hs
  have hTpos : 0 < logLog x := by linarith
  have hd := sieveDepth_le (Ch := Ch) hs
  have hd0 : (0 : ℝ) ≤ sieveDepth Ch x := Nat.cast_nonneg _
  have hT20 : 0 < logLog x ^ 20 := by positivity
  have h1T20 : 1 ≤ logLog x ^ 20 := one_le_pow₀ hT
  unfold presieveExponent
  set h : ℝ := (sieveDepth Ch x : ℝ)
  have hden : 0 < 4 * h + 3 := by linarith
  constructor
  ·
    have hs1 : logLogLog x ≤ logLogLog x ^ 2 + 1 := by nlinarith
    have hh : 4 * h + 3 ≤ c * logLog x / 4 := by
      have : 4 * (8 * |Ch| + 11) / c * (logLogLog x ^ 2 + 1) ≤ logLog x := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hc] at this
      have habs : 0 ≤ |Ch| := abs_nonneg _
      nlinarith
    rw [Real.rpow_neg hTpos.le, show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [div_div, div_div, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    have h4 : 4 * (4 * h + 3) ≤ c * logLog x := by linarith
    calc logLog x ^ 20 * (4 * (4 * h + 3)) / c ≤ logLog x ^ 20 * (c * logLog x) / c :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hT20.le) hc.le
      _ = logLog x ^ 21 := by field_simp
  · rw [div_div, div_div, div_le_one (by positivity)]
    have hT20' : logLog x ≤ logLog x ^ 20 := le_self_pow₀ hT (by norm_num)
    nlinarith
theorem eventually_mul_log_rpow_le (C r s: ℝ) (hs: 0 < s) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ r ≤ x ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound (show (0 : ℝ) < 1 / (|C| + 1) by
    positivity)
  filter_upwards [h, eventually_ge_atTop 1, eventually_le_log 1] with x hx hx1 hL
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hpos : 0 ≤ Real.log x ^ r := by positivity
  calc C * Real.log x ^ r ≤ (|C| + 1) * Real.log x ^ r := mul_le_mul_of_nonneg_right hC hpos
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * x ^ s) := by gcongr
    _ = x ^ s := by field_simp
theorem eventually_log_rpow_le_mul (a b ε: ℝ) (hab: a < b) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ a ≤ ε * Real.log x ^ b := by
  have hlim : Tendsto (fun y : ℝ => y ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [tendsto_log_atTop.eventually (hlim.eventually_ge_atTop (1 / ε)),
    eventually_le_log 1] with x hx hL
  have hL0 : 0 < Real.log x := by linarith
  have : Real.log x ^ b = Real.log x ^ (b - a) * Real.log x ^ a := by
    rw [← Real.rpow_add hL0]; ring_nf
  rw [this]
  have hpos : 0 < Real.log x ^ a := by positivity
  have : 1 ≤ ε * Real.log x ^ (b - a) := by
    rw [div_le_iff₀ hε] at hx; linarith
  nlinarith
theorem eventually_pow_le_logLog (k: ℕ) (A ε: ℝ) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, A * (logLogLog x ^ k + 1) ≤ ε * logLog x := by
  have hlim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp tendsto_logLogLog
  have hA : 0 < |A| + 1 := by positivity
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * (|A| + 1)) by positivity))
  filter_upwards [hev, eventually_le_logLogLog 1, eventually_le_logLog 1,
    eventually_le_logLog (2 * (|A| + 1) / ε)] with x hx hs hT hT'
  simp only [Function.comp] at hx
  have hTpos : 0 < logLog x := by linarith
  rw [Real.exp_neg, exp_logLogLog hTpos, ← div_eq_mul_inv, div_lt_iff₀ hTpos] at hx
  have hsk : 1 ≤ logLogLog x ^ k := one_le_pow₀ hs
  have hAA : A * (logLogLog x ^ k + 1) ≤ (|A| + 1) * (2 * logLogLog x ^ k) := by
    have := le_abs_self A
    nlinarith
  have h2 : (|A| + 1) * (2 * logLogLog x ^ k) ≤ ε * logLog x := by
    have := mul_lt_mul_of_pos_left hx (show 0 < 2 * (|A| + 1) by positivity)
    have hε' : 2 * (|A| + 1) * (ε / (2 * (|A| + 1)) * logLog x) = ε * logLog x := by
      field_simp
    nlinarith
  linarith
theorem eventually_exp_pow_le_log_rpow (k: ℕ) (A ε: ℝ) (hε: 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Real.exp (A * (logLogLog x ^ k + 1)) ≤ Real.log x ^ ε := by
  filter_upwards [eventually_pow_le_logLog k A ε hε, eventually_le_log 1] with x hx hL
  rw [log_rpow_eq_exp (by linarith)]
  exact Real.exp_le_exp.2 hx
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Filter Real Finset
def ProxyTwistAt (c Ch Cj A Cm Kan κ x: ℝ): Prop :=
  ∀ (j : ℕ), 1 ≤ j → (j : ℝ) ≤ Cj * logLogLog x + 1 →
  ∀ H lo hi : ℝ, x ^ presieveExponent c Ch x / 2 ≤ H → H ≤ x ^ Kan → H ≤ lo →
    hi ≤ 2 * H →
  ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm → ∀ (χ : DirichletCharacter ℂ k)
    (t : ℝ), |t| ≤ x ^ Kan →
    ‖(H : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊,
        χ n * (n : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((if n.Prime ∧ x ^ presieveExponent c Ch x < n then 1 else 0 : ℝ) : ℂ) -
            (unstrippedProxy x (presieveExponent c Ch x) j n : ℂ))‖ ≤
      κ * Real.log x ^ (-A)
def ProxyTwistPremise (c Ch Cj: ℝ): Prop :=
  ∀ A Cm Kan : ℝ, ∃ κ : ℝ, ∀ᶠ x : ℝ in atTop, ProxyTwistAt c Ch Cj A Cm Kan κ x
def KernelPremise: Prop :=
  ∀ CX B : ℝ, ∃ cG : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ γ Hm Hn : ℝ, Real.log x ^ (-(1 / 100 : ℝ)) ≤ γ → x ^ γ ≤ Hm → x ^ γ ≤ Hn →
      Hm * Hn ≤ CX * x → ∀ Δ : ℝ, 1 ≤ |Δ| → |Δ| ≤ 4 * (Hm * Hn) * Real.log x ^ B + 2 →
        Hn⁻¹ * ‖∑ n ∈ Finset.Icc ⌈Hn⌉₊ ⌊2 * Hn⌋₊, (n : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ ≤
          cG * (|Δ|⁻¹ + Real.exp (-Real.log x ^ (0.95 : ℝ)))
noncomputable def primeProxyDiff (x γ : ℝ) (j m : ℕ) : ℝ :=
  (if m.Prime ∧ x ^ γ < m then 1 else 0) - unstrippedProxy x γ j m
theorem abs_log_sub_le {x x' κ: ℝ} (hx: 0 < x) (hκ: 1 < κ) (h1: x / κ ≤ x')
    (h2 : x' ≤ κ * x) : |Real.log x' - Real.log x| ≤ Real.log κ := by
  have hκ0 : 0 < κ := by linarith
  have hx' : 0 < x' := lt_of_lt_of_le (by positivity) h1
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by positivity) h1
    rw [Real.log_div hx.ne' hκ0.ne'] at this
    linarith
  · have := Real.log_le_log hx' h2
    rw [Real.log_mul hκ0.ne' hx.ne'] at this
    linarith
theorem band_rescale {x x' : ℝ} (hL: 0 < Real.log x) (hL' : 0 < Real.log x')
    (hT' : Real.log (Real.log x') ≠ 0) (a : ℝ) :
    band x' (a * (logLog x / Real.log (Real.log x'))) = band x a := by
  have h : Real.log x' ^ (a * (logLog x / Real.log (Real.log x'))) = Real.log x ^ a := by
    rw [Real.rpow_def_of_pos hL', Real.rpow_def_of_pos hL, logLog]
    congr 1
    field_simp
  unfold band
  rw [h]
theorem unstrippedProxy_le_one {x γ: ℝ} (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ)
    {j : ℕ} (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (n : ℕ) : 0 ≤ unstrippedProxy x γ j n ∧ unstrippedProxy x γ j n ≤ 1 := by
  obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj n
  refine ⟨h0, h1.trans ?_⟩
  obtain ⟨-, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  have hg : (if x ^ γ < n then dampedWeight x j n else 0) ≤ 1 := by
    split_ifs
    · exact dampedWeight_le_one x hj n
    · exact zero_le_one
  rw [div_le_one (by positivity)]
  calc (if x ^ γ < n then dampedWeight x j n else 0) ≤ 1 := hg
    _ ≤ _ := hY
    _ ≤ dampedDensity x j * (γ * Real.log x) := mul_le_mul_of_nonneg_right hPiD hγL.le
theorem primeFactors_ge_of_primeProxyDiff {x γ: ℝ} (hL: 1 ≤ Real.log x) {j m: ℕ}
    (hγ : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ)
    (hY : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x)
    (h : primeProxyDiff x γ j m ≠ 0) :
    ∀ p ∈ m.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p := by
  intro p hp
  unfold primeProxyDiff at h
  by_cases hm : m.Prime ∧ x ^ γ < m
  · rw [Nat.Prime.primeFactors hm.1, mem_singleton] at hp
    subst hp
    exact hγ.trans hm.2.le
  · simp only [hm, ↓reduceIte, zero_sub, neg_ne_zero] at h
    unfold unstrippedProxy at h
    split_ifs at h with hxm
    · have hg : dampedWeight x j m ≠ 0 := fun h0 => h (by rw [h0, zero_div])
      by_cases hpP : p ∈ candidatePrimes x
      · exact (mem_candidatePrimes hL hpP).2.1
      · unfold dampedWeight at hg
        split_ifs at hg with hrough
        · have hpm : p ∈ (candidateStrip x m).primeFactors := by
            rw [candidateStrip, primeFactors_stripPrimes, mem_filter]
            exact ⟨hp, hpP⟩
          exact hY.trans (hrough p hpm).le
        · exact absurd rfl hg
    · exact absurd rfl h
theorem rpow_le_two_rpow_abs {r: ℝ} (h1: 1 / 2 ≤ r) (h2: r ≤ 2) (e: ℝ) :
    r ^ e ≤ 2 ^ |e| := by
  have hr : 0 < r := by linarith
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    exact Real.rpow_le_rpow hr.le h2 he
  · rw [abs_of_neg he]
    have : r⁻¹ ≤ 2 := by rw [inv_le_comm₀ hr (by norm_num)]; linarith
    calc r ^ e = (r⁻¹) ^ (-e) := by rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
      _ ≤ 2 ^ (-e) := Real.rpow_le_rpow (by positivity) this (by linarith)
theorem rpow_le_of_near {a b: ℝ} (hb: 0 < b) (h1: b / 2 ≤ a) (h2: a ≤ 2 * b) (e: ℝ) :
    a ^ e ≤ 2 ^ |e| * b ^ e := by
  have ha : 0 < a := by linarith
  have hr1 : 1 / 2 ≤ a / b := by rw [le_div_iff₀ hb]; linarith
  have hr2 : a / b ≤ 2 := by rw [div_le_iff₀ hb]; linarith
  have := rpow_le_two_rpow_abs hr1 hr2 e
  rw [Real.div_rpow ha.le hb.le, div_le_iff₀ (by positivity)] at this
  exact this
section Scale
variable {x x' κ γ: ℝ}
theorem log_scale_bounds (hx: 0 < x) (hκ: 1 < κ) (h1: x / κ ≤ x') (h2: x' ≤ κ * x)
    (hLκ : 2 * Real.log κ ≤ Real.log x) :
    Real.log x / 2 ≤ Real.log x' ∧ Real.log x' ≤ 2 * Real.log x := by
  have h := abs_log_sub_le hx hκ h1 h2
  rw [abs_le] at h
  have := Real.log_nonneg hκ.le
  constructor <;> linarith
theorem ratio_bounds (hL: 0 < Real.log x) (hp1: Real.log x / 2 ≤ Real.log x')
    (hp2 : Real.log x' ≤ 2 * Real.log x) (hT : 50 ≤ logLog x) :
    0 < Real.log (Real.log x') ∧ 96 / 100 ≤ logLog x / Real.log (Real.log x') ∧
      logLog x / Real.log (Real.log x') ≤ 102 / 100 := by
  have hLp0 : 0 < Real.log x' := by linarith
  have hTp1 : logLog x - Real.log 2 ≤ Real.log (Real.log x') := by
    have := Real.log_le_log (by positivity) hp1
    rw [Real.log_div hL.ne' (by norm_num)] at this
    unfold logLog; linarith
  have hTp2 : Real.log (Real.log x') ≤ logLog x + Real.log 2 := by
    have := Real.log_le_log hLp0 hp2
    rw [Real.log_mul (by norm_num) hL.ne'] at this
    unfold logLog; linarith
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTp0 : 0 < Real.log (Real.log x') := by linarith
  refine ⟨hTp0, ?_, ?_⟩
  · rw [le_div_iff₀ hTp0]; linarith
  · rw [div_le_iff₀ hTp0]; linarith
theorem rescale_window {ρ a: ℝ} (hρ1: 96 / 100 ≤ ρ) (hρ2: ρ ≤ 102 / 100)
    (ha1 : 11 / 100 ≤ a) (ha2 : a ≤ 19 / 100) :
    21 / 200 ≤ a * ρ ∧ a * ρ ≤ 39 / 200 := by
  constructor
  · have := mul_le_mul ha1 hρ1 (by norm_num) (by linarith); linarith
  · have := mul_le_mul ha2 hρ2 (by linarith) (by norm_num); linarith
theorem rescale_gap {ρ a a' K: ℝ} (hK: 0 < K) (hρ1: 96 / 100 ≤ ρ)
    (h : a + 4 / 100 / K ≤ a') : a * ρ + 2 / 100 / K ≤ a' * ρ := by
  have h4 : 2 / 100 / K ≤ ρ * (4 / 100 / K) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hK.le
  have h5 := mul_le_mul_of_nonneg_right h (show 0 ≤ ρ by linarith)
  rw [add_mul] at h5
  linarith
theorem log_rpow_le_half (hL: 0 < Real.log x) (hp1: Real.log x / 2 ≤ Real.log x')
    (hT : 0 < logLog x) (hγ : logLog x ^ (-21 : ℝ) ≤ γ)
    (h1 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (1 / 200 : ℝ))
    (h2 : Real.log x ^ (1 / 200 : ℝ) ≤ 1 / 4 * Real.log x ^ (1 / 100 : ℝ)) :
    Real.log x' ^ (-(1 / 100 : ℝ)) ≤ γ / 2 := by
  have hLp0 : 0 < Real.log x' := by linarith
  have hT21 : 0 < logLog x ^ (21 : ℝ) := by positivity
  have hγ0 : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have h3 : Real.log x ^ (1 / 100 : ℝ) / 2 ≤ Real.log x' ^ (1 / 100 : ℝ) := by
    calc Real.log x ^ (1 / 100 : ℝ) / 2
        ≤ Real.log x ^ (1 / 100 : ℝ) / 2 ^ (1 / 100 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
      _ = (Real.log x / 2) ^ (1 / 100 : ℝ) := by rw [Real.div_rpow hL.le (by norm_num)]
      _ ≤ Real.log x' ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) hp1 (by norm_num)
  rw [Real.rpow_neg hLp0.le, inv_le_comm₀ (by positivity) (by positivity)]
  have h4 : (γ / 2)⁻¹ ≤ 2 * logLog x ^ (21 : ℝ) := by
    rw [inv_div, div_le_iff₀ hγ0]
    have := mul_le_mul_of_nonneg_left hγ hT21.le
    rw [Real.rpow_neg hT.le, mul_inv_cancel₀ hT21.ne'] at this
    linarith
  linarith
theorem rpow_half_le (hx: 0 < x) (hx' : 0 < x') (hxx: x' ≤ x ^ 2) (hγ: 0 ≤ γ) :
    x' ^ (γ / 2) ≤ x ^ γ := by
  calc x' ^ (γ / 2) ≤ (x ^ 2) ^ (γ / 2) := Real.rpow_le_rpow hx'.le hxx (by positivity)
    _ = x ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; ring_nf
theorem roughLevel_lt (hL: 0 < Real.log x) (hp2: Real.log x' ≤ 2 * Real.log x)
    (hLp : 0 < Real.log x')
    (h24 : Real.log x ^ (24 / 100 : ℝ) ≤ 1 / 2 * Real.log x ^ (28 / 100 : ℝ)) {p : ℝ}
    (hp : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) : roughLevel x' < p := by
  refine lt_of_lt_of_le ?_ hp
  unfold roughLevel
  rw [Real.exp_lt_exp]
  have h1 : Real.log x' ^ (0.24 : ℝ) ≤ (2 * Real.log x) ^ (0.24 : ℝ) :=
    Real.rpow_le_rpow hLp.le hp2 (by norm_num)
  have h2 : (2 * Real.log x) ^ (0.24 : ℝ) = 2 ^ (0.24 : ℝ) * Real.log x ^ (0.24 : ℝ) :=
    Real.mul_rpow (by norm_num) hL.le
  have h3 : (2 : ℝ) ^ (0.24 : ℝ) < 2 := by
    calc (2 : ℝ) ^ (0.24 : ℝ) < 2 ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 < Real.log x ^ (0.24 : ℝ) := by positivity
  have h5 : Real.log x ^ (0.24 : ℝ) = Real.log x ^ (24 / 100 : ℝ) := by norm_num
  calc Real.log x' ^ (0.24 : ℝ) ≤ (2 * Real.log x) ^ (0.24 : ℝ) := h1
    _ = 2 ^ (0.24 : ℝ) * Real.log x ^ (0.24 : ℝ) := h2
    _ < 2 * Real.log x ^ (0.24 : ℝ) := mul_lt_mul_of_pos_right h3 h4
    _ = 2 * Real.log x ^ (24 / 100 : ℝ) := by rw [h5]
    _ ≤ Real.log x ^ (28 / 100 : ℝ) := by linarith
theorem exp_le_rpow_gamma (hx: 0 < x) (hL: 0 < Real.log x) (hT: 0 < logLog x)
    (hγ : logLog x ^ (-21 : ℝ) ≤ γ) (h21 : logLog x ^ (21 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ)) :
    Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ := by
  rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
  have hT21 : 0 < logLog x ^ (21 : ℝ) := by positivity
  have h1 : Real.log x ^ (28 / 100 : ℝ) * logLog x ^ (21 : ℝ) ≤ Real.log x := by
    calc Real.log x ^ (28 / 100 : ℝ) * logLog x ^ (21 : ℝ)
        ≤ Real.log x ^ (28 / 100 : ℝ) * Real.log x ^ (72 / 100 : ℝ) := by gcongr
      _ = Real.log x := by rw [← Real.rpow_add hL]; norm_num
  have h2 : Real.log x * logLog x ^ (-21 : ℝ) ≤ Real.log x * γ :=
    mul_le_mul_of_nonneg_left hγ hL.le
  rw [Real.rpow_neg hT.le] at h2
  have h1' : Real.log x ^ (28 / 100 : ℝ) ≤ Real.log x * (logLog x ^ (21 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv]; exact (le_div_iff₀ hT21).2 h1
  linarith
theorem exp_le_proxyCutoff (hL: 0 < Real.log x) (hT: 0 < logLog x)
    (h25 : logLog x ^ (25 : ℝ) ≤ Real.log x ^ (72 / 100 : ℝ)) :
    Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x := by
  unfold proxyCutoff
  rw [Real.exp_le_exp]
  have hT25pos : 0 < logLog x ^ (25 : ℕ) := by positivity
  rw [le_div_iff₀ hT25pos]
  rw [show logLog x ^ (25 : ℝ) = logLog x ^ (25 : ℕ) by norm_cast] at h25
  calc Real.log x ^ (28 / 100 : ℝ) * logLog x ^ 25
      ≤ Real.log x ^ (28 / 100 : ℝ) * Real.log x ^ (72 / 100 : ℝ) := by gcongr
    _ = Real.log x := by rw [← Real.rpow_add hL]; norm_num
theorem one_le_prod_mul {c₃: ℝ} (hc₃: 0 < c₃)
    (hmert : ∀ y : ℝ, 2 ≤ y → c₃ / Real.log y ≤ ∏ p ∈ primesIcc 2 y, (1 - (1 : ℝ) / p))
    (hL : 1 ≤ Real.log x) (hT : 0 < logLog x) (hγ : logLog x ^ (-21 : ℝ) ≤ γ)
    (hY2 : 2 ≤ proxyCutoff x) (hTc : 1 / c₃ ≤ logLog x ^ (4 : ℕ)) :
    1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x) := by
  have hm := hmert (proxyCutoff x) hY2
  have hlogY : Real.log (proxyCutoff x) = Real.log x / logLog x ^ 25 := by
    unfold proxyCutoff; rw [Real.log_exp]
  rw [hlogY] at hm
  have hγT : logLog x ^ (-21 : ℝ) * logLog x ^ (25 : ℕ) = logLog x ^ (4 : ℕ) := by
    rw [show logLog x ^ (25 : ℕ) = logLog x ^ (25 : ℝ) by norm_cast, ← Real.rpow_add hT]
    norm_num
  have hPi0 : 0 ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p) :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIcc.1 hp).1.two_le
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hL0 : 0 < Real.log x := by linarith
  calc (1 : ℝ) ≤ c₃ * logLog x ^ 4 := by rw [div_le_iff₀ hc₃] at hTc; linarith
    _ = c₃ / (Real.log x / logLog x ^ 25) * (logLog x ^ (-21 : ℝ) * Real.log x) := by
        rw [← hγT]; field_simp
    _ ≤ _ := by gcongr
end Scale
theorem box_P4 {c Ch Cj A A₀ B κp κ: ℝ} {x x' lam lo hi: ℝ} {j: ℕ}
    (hκpx : ProxyTwistAt c Ch Cj A (|A₀| + 1) 3 κp x) (hκ : 0 < κ) (hx1 : 1 < x)
    (hL : 0 < Real.log x) (hp1 : Real.log x / 2 ≤ Real.log x')
    (hp2 : Real.log x' ≤ 2 * Real.log x) (hLp1 : 1 ≤ Real.log x')
    (hLA₀ : 2 ^ |A₀| ≤ Real.log x) (hBx : 2 * κ * 2 ^ |B| * Real.log x ^ |B| ≤ x)
    (hx2 : x' ≤ κ * x) (hlamx : lam ≤ x ^ (3 : ℝ))
    (hH : x ^ presieveExponent c Ch x / 2 ≤ lam) (hlo : lam ≤ lo) (hhi : hi ≤ 2 * lam)
    (hj1 : 1 ≤ j) (hj2 : (j : ℝ) ≤ Cj * logLogLog x + 1) :
    ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log x' ^ A₀ → ∀ (χ : DirichletCharacter ℂ k)
      (t : ℝ), |t| ≤ 2 * x' * Real.log x' ^ B →
      ‖(lam : ℂ)⁻¹ * ∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((if m.Prime ∧ x ^ presieveExponent c Ch x < m then 1 else 0 : ℝ) : ℂ) -
            (unstrippedProxy x (presieveExponent c Ch x) j m : ℂ))‖ ≤
        |κp| * 2 ^ |A| * Real.log x' ^ (-A) := by
  intro k hk1 hk χ t ht
  have hx0 : 0 < x := by linarith
  have hLp0 : 0 < Real.log x' := by linarith
  have hk' : (k : ℝ) ≤ Real.log x ^ (|A₀| + 1) := by
    refine hk.trans ?_
    rcases le_or_gt 0 A₀ with hA | hA
    · calc Real.log x' ^ A₀ ≤ (2 * Real.log x) ^ A₀ := Real.rpow_le_rpow hLp0.le hp2 hA
        _ = 2 ^ A₀ * Real.log x ^ A₀ := Real.mul_rpow (by norm_num) hL.le
        _ ≤ Real.log x * Real.log x ^ A₀ := by
            gcongr
            calc (2 : ℝ) ^ A₀ ≤ 2 ^ |A₀| :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self _)
              _ ≤ Real.log x := hLA₀
        _ = Real.log x ^ (|A₀| + 1) := by
            rw [abs_of_nonneg hA, Real.rpow_add hL, Real.rpow_one, mul_comm]
    · have : (1 : ℝ) ≤ Real.log x := by
        have := Real.one_le_rpow (show (1 : ℝ) ≤ 2 by norm_num) (abs_nonneg A₀); linarith
      calc Real.log x' ^ A₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLp1 hA.le
        _ ≤ Real.log x ^ (|A₀| + 1) := Real.one_le_rpow this (by positivity)
  have ht' : |t| ≤ x ^ (3 : ℝ) := by
    have h1L : (1 : ℝ) ≤ 2 * Real.log x := by linarith
    have hB' : Real.log x' ^ B ≤ (2 * Real.log x) ^ |B| := by
      rcases le_or_gt 0 B with hB | hB
      · calc Real.log x' ^ B ≤ (2 * Real.log x) ^ B := Real.rpow_le_rpow hLp0.le hp2 hB
          _ ≤ (2 * Real.log x) ^ |B| := Real.rpow_le_rpow_of_exponent_le h1L (le_abs_self _)
      · calc Real.log x' ^ B ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLp1 hB.le
          _ ≤ (2 * Real.log x) ^ |B| := Real.one_le_rpow h1L (abs_nonneg _)
    have h2L : (2 * Real.log x) ^ |B| = 2 ^ |B| * Real.log x ^ |B| :=
      Real.mul_rpow (by norm_num) hL.le
    have hx3 : x * x ≤ x ^ (3 : ℝ) := by
      rw [show x ^ (3 : ℝ) = x ^ (3 : ℕ) by norm_cast, pow_succ, sq]
      exact le_mul_of_one_le_right (by positivity) hx1.le
    have hBpos : 0 ≤ Real.log x' ^ B := by positivity
    calc |t| ≤ 2 * x' * Real.log x' ^ B := ht
      _ ≤ 2 * (κ * x) * (2 * Real.log x) ^ |B| :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by norm_num)) hB' hBpos (by positivity)
      _ = x * (2 * κ * 2 ^ |B| * Real.log x ^ |B|) := by rw [h2L]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left hBx hx0.le
      _ ≤ x ^ (3 : ℝ) := hx3
  have hbound := hκpx j hj1 hj2 lam lo hi hH hlamx hlo hhi k hk1 hk' χ t ht'
  have hLA : Real.log x ^ (-A) ≤ 2 ^ |-A| * Real.log x' ^ (-A) :=
    rpow_le_of_near hLp0 (by linarith) (by linarith) (-A)
  rw [abs_neg] at hLA
  have hLA0 : 0 ≤ Real.log x ^ (-A) := by positivity
  calc _ ≤ κp * Real.log x ^ (-A) := hbound
    _ ≤ |κp| * Real.log x ^ (-A) := mul_le_mul_of_nonneg_right (le_abs_self _) hLA0
    _ ≤ |κp| * (2 ^ |A| * Real.log x' ^ (-A)) := mul_le_mul_of_nonneg_left hLA (abs_nonneg _)
    _ = _ := by ring
theorem log_cube_le {x x' : ℝ} (hL16: 16 ≤ Real.log x) (hp1: Real.log x / 2 ≤ Real.log x') :
    Real.log x ^ (3 : ℝ) ≤ Real.log x' ^ (4 : ℝ) := by
  have e3 : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log x) 3
  have e4 : Real.log x' ^ (4 : ℝ) = Real.log x' ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (Real.log x') 4
  rw [e3, e4]
  have hL0 : 0 ≤ Real.log x := by linarith
  have h16 : Real.log x ^ 3 * 16 ≤ Real.log x ^ 3 * Real.log x :=
    mul_le_mul_of_nonneg_left hL16 (by positivity)
  have hL4 : (Real.log x / 2) ^ 4 = Real.log x ^ 3 * Real.log x / 16 := by ring
  calc Real.log x ^ 3 ≤ (Real.log x / 2) ^ 4 := by
        rw [hL4, le_div_iff₀ (by norm_num)]; linarith only [h16]
    _ ≤ Real.log x' ^ 4 := pow_le_pow_left₀ (by positivity) hp1 4
theorem sum_Icc_ite_Ioc {lam lo hi: ℝ} (hlo: lam ≤ lo) (hhi: hi ≤ 2 * lam) (hlam: 0 ≤ lam)
    (f G : ℕ → ℂ) :
    ∑ m ∈ Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, (if m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊ then f m else 0) * G m =
      ∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, f m * G m := by
  have hsub : Ioc ⌊lo⌋₊ ⌊hi⌋₊ ⊆ Icc ⌈lam⌉₊ ⌊2 * lam⌋₊ := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hm
    have : lo < m := (Nat.floor_lt (by linarith)).1 h1
    exact mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), h2.trans (Nat.floor_le_floor (by linarith))⟩
  rw [← sum_subset hsub fun m _ hm => by simp only [hm, ↓reduceIte, zero_mul]]
  exact sum_congr rfl fun m hm => by simp only [hm, ↓reduceIte]
def BoxBound (q: ℝ) (K: ℕ) (c Ch Cj κ C₂ x: ℝ): Prop :=
  ∀ (a : Fin K → ℝ) (F : ℕ → ℂ) (lam mu lo hi : ℝ) (j : ℕ) (β : ℕ → ℂ),
    (∀ i, 11 / 100 ≤ a i ∧ a i ≤ 19 / 100) →
    (∀ i i' : Fin K, i < i' → a i + 4 / 100 / K ≤ a i') →
    (∀ h, ‖F h‖ ≤ 1) → (∀ i h, ∀ p ∈ band x (a i), F (p * h) = F h) →
    x ^ presieveExponent c Ch x ≤ lam → x ^ presieveExponent c Ch x ≤ mu →
    x / κ ≤ lam * mu → lam * mu ≤ κ * x → lam ≤ lo → hi ≤ 2 * lam →
    1 ≤ j → (j : ℝ) ≤ Cj * logLogLog x + 1 →
    (∀ n, β n ≠ 0 → mu < n ∧ (n : ℝ) ≤ 2 * mu ∧
      (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
      ‖β n‖ ≤ Real.log x ^ (3 : ℝ)) →
    ‖∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        (primeProxyDiff x (presieveExponent c Ch x) j m : ℂ) * β n * F (m * n - 1) *
          markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1)‖ ≤
      C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ)
theorem typeII_box (h₁: OneSidedTypeII) {q: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hKer : KernelPremise) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (c Ch Cj κ : ℝ), 0 < c → 1 < κ →
      ProxyTwistPremise c Ch Cj → ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ x : ℝ in atTop,
        BoxBound q K c Ch Cj κ C₂ x := by
  obtain ⟨K₀, A₀, B, A, hTII⟩ := h₁ q 4 12 1 (21 / 200) (39 / 200) hq hq₁ (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c₃, hc₃, hmert⟩ := mertens_third_lower
  refine ⟨max K₀ 1, fun K hK c Ch Cj κ hc hκ hPT => ?_⟩
  have hK0 : (0 : ℝ) < K := by
    have : 1 ≤ K := le_of_max_le_right hK
    exact_mod_cast this
  obtain ⟨κp, hκp⟩ := hPT A (|A₀| + 1) 3
  obtain ⟨cG, hcG⟩ := hKer 1 B
  obtain ⟨C₁, hC₁⟩ := hTII K (le_of_max_le_left hK) (2 / 100 / K) (|κp| * 2 ^ |A|) cG
    (by positivity)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hC₁
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.1 hcG
  refine ⟨|C₁| * 2 ^ (12 : ℝ), by positivity, ?_⟩
  have hκ0 : 0 < κ := by linarith
  filter_upwards [hκp, eventually_ge_atTop (κ * max (max X₁ X₂) 1 + κ),
    eventually_le_log 16, eventually_le_log (2 * Real.log κ), eventually_le_logLog 50,
    eventually_presieveExponent_bounds c Ch hc,
    eventually_logLog_rpow_le 21 (72 / 100) (by norm_num),
    eventually_logLog_rpow_le 25 (72 / 100) (by norm_num),
    eventually_log_rpow_le_mul (24 / 100) (28 / 100) (1 / 2) (by norm_num) (by norm_num),
    eventually_le_logLog ((1 / c₃) ^ (1 / 4 : ℝ) + 1),
    eventually_le_log (2 ^ |A₀|),
    eventually_mul_log_rpow_le (2 * κ * 2 ^ |B|) |B| 1 one_pos,
    eventually_logLog_rpow_le 21 (1 / 200) (by norm_num),
    eventually_log_rpow_le_mul (1 / 200) (1 / 100) (1 / 4) (by norm_num) (by norm_num)]
    with x hκpx hxX hL16 hLκ hT50 hγb hT21 hT25 hL24 hTc₃ hLA₀ hBx hT21' hL200
  intro a F lam mu lo hi j β ha hgap hF hFinv hlam hmu hx1 hx2 hlo hhi hj1 hj2 hβ
  obtain ⟨hγlow, hγ1⟩ := hγb
  have hmax1 : 1 ≤ max (max X₁ X₂) 1 := le_max_right _ _
  have hκmax : κ ≤ κ * max (max X₁ X₂) 1 := by
    have := mul_le_mul_of_nonneg_left hmax1 hκ0.le; linarith
  have hxκ : κ ≤ x := by linarith
  have hx1' : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hT0 : 0 < logLog x := by linarith
  have hγ0 : 0 < presieveExponent c Ch x := lt_of_lt_of_le (by positivity) hγlow
  have hxγ1 : 1 ≤ x ^ presieveExponent c Ch x := Real.one_le_rpow hx1'.le hγ0.le
  have hlam0 : 0 < lam := lt_of_lt_of_le (by linarith) hlam
  have hmu0 : 0 < mu := lt_of_lt_of_le (by linarith) hmu
  have hx'0 : 0 < lam * mu := by positivity
  have hx'X : max X₁ X₂ ≤ lam * mu := by
    have : max (max X₁ X₂) 1 ≤ x / κ := by
      rw [le_div_iff₀ hκ0]; linarith [mul_comm (max (max X₁ X₂) 1) κ]
    exact (le_max_left _ _).trans (this.trans hx1)
  obtain ⟨hp1, hp2⟩ := log_scale_bounds hx0 hκ hx1 hx2 hLκ
  have hLp0 : 0 < Real.log (lam * mu) := by linarith
  have hLp1' : 1 ≤ Real.log (lam * mu) := by linarith
  obtain ⟨hTp0, hρ1, hρ2⟩ := ratio_bounds hL0 hp1 hp2 hT50
  have hxx : lam * mu ≤ x ^ 2 := by
    calc lam * mu ≤ κ * x := hx2
      _ ≤ x * x := mul_le_mul_of_nonneg_right hxκ hx0.le
      _ = x ^ 2 := (sq x).symm
  have hx'γ := rpow_half_le hx0 hx'0 hxx hγ0.le
  have hγ' := log_rpow_le_half hL0 hp1 hT0 hγlow hT21' hL200
  have hexpγ := exp_le_rpow_gamma hx0 hL0 hT0 hγlow hT21
  have hexpY := exp_le_proxyCutoff hL0 hT0 hT25
  have hY2 : 2 ≤ proxyCutoff x := by
    have : (1 : ℝ) ≤ Real.log x ^ (28 / 100 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have := Real.add_one_le_exp (Real.log x ^ (28 / 100 : ℝ))
    linarith
  have hTc : 1 / c₃ ≤ logLog x ^ (4 : ℕ) := by
    have h1 : (1 / c₃) ^ (1 / 4 : ℝ) ≤ logLog x := by linarith
    calc 1 / c₃ = ((1 / c₃) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ logLog x ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) h1 _
  have hprodY := one_le_prod_mul hc₃ hmert (by linarith) hT0 hγlow hY2 hTc
  have hdiff : ∀ m, |primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1 := by
    intro m
    obtain ⟨h0, h1⟩ := unstrippedProxy_le_one hx1' (by linarith) hγ0 hj1 hprodY m
    unfold primeProxyDiff
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  set a' : Fin K → ℝ := fun i => a i * (logLog x / Real.log (Real.log (lam * mu))) with ha'def
  have hband : ∀ i, band (lam * mu) (a' i) = band x (a i) := fun i =>
    band_rescale hL0 hLp0 hTp0.ne' (a i)
  have ha' : ∀ i, 21 / 200 ≤ a' i ∧ a' i ≤ 39 / 200 := fun i =>
    rescale_window hρ1 hρ2 (ha i).1 (ha i).2
  have hgap' : ∀ i i' : Fin K, i < i' → a' i + 2 / 100 / K ≤ a' i' := fun i i' h =>
    rescale_gap hK0 hρ1 (hgap i i' h)
  set α : ℕ → ℂ := fun m => if m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊ then
    (primeProxyDiff x (presieveExponent c Ch x) j m : ℂ) else 0 with hαdef
  have hα : ∀ m, α m ≠ 0 → lam ≤ m ∧ (m : ℝ) ≤ 2 * lam ∧ IsRough (lam * mu) m ∧
      ‖α m‖ ≤ Real.log (lam * mu) ^ (4 : ℝ) := by
    intro m hm
    have hmI : m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊ := by
      by_contra h
      exact hm (by simp only [hαdef, h, ↓reduceIte])
    have hαm : α m = (primeProxyDiff x (presieveExponent c Ch x) j m : ℂ) := by
      simp only [hαdef, hmI, ↓reduceIte]
    rw [hαm] at hm ⊢
    have hd : primeProxyDiff x (presieveExponent c Ch x) j m ≠ 0 := fun h =>
      hm (by rw [h, Complex.ofReal_zero])
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hmI
    have hlom : lo < m := (Nat.floor_lt (by linarith)).1 h1
    have hmhi : (m : ℝ) ≤ hi := (Nat.le_floor_iff' (by omega)).1 h2
    refine ⟨by linarith, by linarith, fun p hp => roughLevel_lt hL0 hp2 hLp0 hL24
      (primeFactors_ge_of_primeProxyDiff (by linarith) hexpγ hexpY hd p hp), ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (hdiff m).trans (Real.one_le_rpow hLp1' (by norm_num))
  have hlamx : lam ≤ x ^ (3 : ℝ) := by
    have hmu1 : 1 ≤ mu := hxγ1.trans hmu
    have : lam ≤ lam * mu := le_mul_of_one_le_right hlam0.le hmu1
    have hx23 : x ^ (2 : ℕ) ≤ x ^ (3 : ℕ) := pow_le_pow_right₀ hx1'.le (by norm_num)
    calc lam ≤ x ^ (2 : ℕ) := this.trans hxx
      _ ≤ x ^ (3 : ℕ) := hx23
      _ = x ^ (3 : ℝ) := by norm_cast
  have hH : x ^ presieveExponent c Ch x / 2 ≤ lam := by
    have : 0 ≤ x ^ presieveExponent c Ch x := by positivity
    linarith
  have hBx' : 2 * κ * 2 ^ |B| * Real.log x ^ |B| ≤ x := by
    have := hBx; rwa [Real.rpow_one] at this
  have hP4' := box_P4 hκpx hκ0 hx1' hL0 hp1 hp2 hLp1' hLA₀ hBx' hx2 hlamx hH hlo hhi hj1 hj2
  have hP4 : ∀ (k : ℕ), 1 ≤ k → (k : ℝ) ≤ Real.log (lam * mu) ^ A₀ →
      ∀ (χ : DirichletCharacter ℂ k) (t : ℝ), |t| ≤ 2 * (lam * mu) * Real.log (lam * mu) ^ B →
      ‖(lam : ℂ)⁻¹ * ∑ m ∈ Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, α m * χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤
        |κp| * 2 ^ |A| * Real.log (lam * mu) ^ (-A) := by
    intro k hk1 hk χ t ht
    have hsum : ∑ m ∈ Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, α m * χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I) =
        ∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, χ m * (m : ℂ) ^ ((t : ℂ) * Complex.I) *
          (((if m.Prime ∧ x ^ presieveExponent c Ch x < m then 1 else 0 : ℝ) : ℂ) -
            (unstrippedProxy x (presieveExponent c Ch x) j m : ℂ)) := by
      simp only [mul_assoc]
      rw [sum_Icc_ite_Ioc hlo hhi hlam0.le]
      refine sum_congr rfl fun m _ => ?_
      simp only [primeProxyDiff, Complex.ofReal_sub]
      ring
    rw [hsum]
    exact hP4' k hk1 hk χ t ht
  have hβ' : ∀ n, β n ≠ 0 → mu ≤ n ∧ (n : ℝ) ≤ 2 * mu ∧ IsRough (lam * mu) n ∧
      ‖β n‖ ≤ Real.log (lam * mu) ^ (4 : ℝ) := by
    intro n hn
    obtain ⟨h1, h2, h3, h4⟩ := hβ n hn
    exact ⟨h1.le, h2, fun p hp => roughLevel_lt hL0 hp2 hLp0 hL24 (h3 p hp),
      h4.trans (log_cube_le hL16 hp1)⟩
  have hHm := hx'γ.trans hlam
  have hHn := hx'γ.trans hmu
  have hker := hX₂ (lam * mu) ((le_max_right _ _).trans hx'X) (presieveExponent c Ch x / 2)
    lam mu hγ' hHm hHn (by rw [one_mul])
  have hFinv' : ∀ i h, ∀ p ∈ band (lam * mu) (a' i), F (p * h) = F h := by
    intro i h p hp; rw [hband i] at hp; exact hFinv i h p hp
  have key := hX₁ (lam * mu) ((le_max_left _ _).trans hx'X) a' (presieveExponent c Ch x / 2)
    lam mu F α β ha' hgap' hγ' hHm hHn (by rw [div_one]) (by rw [one_mul]) hF hFinv' hα hP4
    hβ' hker
  have hW : (fun i => band (lam * mu) (a' i)) = fun i => band x (a i) := funext hband
  rw [hW] at key
  have hconv : ∑ m ∈ Icc ⌈lam⌉₊ ⌊2 * lam⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
      α m * β n * F (m * n - 1) *
        (markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1) : ℂ) =
      ∑ m ∈ Ioc ⌊lo⌋₊ ⌊hi⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        (primeProxyDiff x (presieveExponent c Ch x) j m : ℂ) * β n * F (m * n - 1) *
          (markedWeight Finset.univ q (fun i => band x (a i)) (m * n - 1) : ℂ) := by
    simp only [mul_assoc]
    simp only [← mul_sum]
    exact sum_Icc_ite_Ioc hlo hhi hlam0.le _ _
  rw [hconv] at key
  have hLp12 : Real.log (lam * mu) ^ (-12 : ℝ) ≤ 2 ^ (12 : ℝ) * Real.log x ^ (-12 : ℝ) := by
    have := rpow_le_of_near hL0 hp1 (by linarith) (-12)
    rwa [show |(-12 : ℝ)| = 12 by norm_num] at this
  have hLp0' : 0 ≤ Real.log (lam * mu) ^ (-12 : ℝ) := by positivity
  calc _ ≤ C₁ * (lam * mu) * Real.log (lam * mu) ^ (-12 : ℝ) := key
    _ ≤ |C₁| * (lam * mu) * Real.log (lam * mu) ^ (-12 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hx'0.le) hLp0'
    _ ≤ |C₁| * (lam * mu) * (2 ^ (12 : ℝ) * Real.log x ^ (-12 : ℝ)) :=
        mul_le_mul_of_nonneg_left hLp12 (by positivity)
    _ = _ := by ring
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real ArithmeticFunction
noncomputable def roughCount (Y : ℝ) (n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun b => ∀ p : ℕ, p ∈ b.primeFactors → Y < p).card
theorem roughCount_le_one {Y: ℝ} {n: ℕ} (h: (n: ℝ) < Y): roughCount Y n ≤ 1 := by
  unfold roughCount
  refine (card_le_card fun b hb => ?_).trans (card_singleton 1).le
  obtain ⟨hb1, hrough⟩ := mem_filter.1 hb
  obtain ⟨h1, hbn⟩ := mem_Icc.1 hb1
  rw [mem_singleton]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hmem : b.minFac ∈ b.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, Nat.minFac_dvd b, by omega⟩
  have hle : (b.minFac : ℝ) ≤ n := by exact_mod_cast (Nat.minFac_le (by omega)).trans hbn
  linarith [hrough _ hmem]
theorem sum_log_div_le (n: ℕ): ∑ b ∈ Icc 1 n, Real.log ((n: ℝ) / b) ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hge := Mertens.sum_log_ge (x := (n : ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at hge
  have hIcc : Icc 1 n = Ioc 0 n := by
    ext b; simp only [mem_Icc, mem_Ioc]; omega
  have hsplit : ∑ b ∈ Icc 1 n, Real.log ((n : ℝ) / b) =
      n * Real.log n - ∑ b ∈ Ioc 0 n, Real.log b := by
    rw [hIcc, Finset.sum_congr rfl fun b hb => Real.log_div (by positivity)
      (by have := (mem_Ioc.1 hb).1; positivity), sum_sub_distrib]
    simp
  rw [hsplit]
  linarith
theorem card_rough_dvd_le {Y: ℝ} {n d: ℕ} (hd: 0 < d) :
    (((Icc 1 n).filter fun b => ∀ p : ℕ, p ∈ b.primeFactors → Y < p).filter (d ∣ ·)).card ≤
      roughCount Y (n / d) := by
  unfold roughCount
  refine card_le_card_of_injOn (fun b => b / d) (fun b hb => ?_) ?_
  · rw [mem_coe, mem_filter, mem_filter, mem_Icc] at hb
    rw [mem_coe, mem_filter, mem_Icc]
    obtain ⟨⟨⟨h1, hbn⟩, hr⟩, hdb⟩ := hb
    obtain ⟨c, rfl⟩ := hdb
    dsimp only
    rw [Nat.mul_div_cancel_left c hd]
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at h1
      · exact h
    refine ⟨⟨hc, (Nat.le_div_iff_mul_le hd).2 (by linarith [Nat.mul_comm d c])⟩, fun p hp => ?_⟩
    exact hr p (Nat.primeFactors_mono (Dvd.intro_left d rfl) (by positivity) hp)
  · intro b hb b' hb' h
    rw [mem_coe, mem_filter] at hb hb'
    obtain ⟨c, rfl⟩ := hb.2
    obtain ⟨c', rfl⟩ := hb'.2
    simp only [Nat.mul_div_cancel_left _ hd] at h
    rw [h]
theorem roughCount_le: ∃ A C₁: ℝ, 0 < A ∧ ∀ Y: ℝ, 2 ≤ Y → C₁ ≤ Real.log Y →
    ∀ n : ℕ, (roughCount Y n : ℝ) ≤ A * n / Real.log Y + 1 := by
  set E : ℝ := Real.log 4 + 4 with hE
  have hE0 : 0 < E := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  refine ⟨2 * (2 + E), 4 * E + 1, by positivity, fun Y hY hlY n => ?_⟩
  have hℓ : 0 < Real.log Y := by linarith
  set A : ℝ := 2 * (2 + E) with hA
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hnY : (n : ℝ) < Y
  · have := roughCount_le_one hnY
    have : (roughCount Y n : ℝ) ≤ 1 := by exact_mod_cast this
    have : 0 ≤ A * n / Real.log Y := by positivity
    linarith
  push Not at hnY
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hlogn : Real.log Y ≤ Real.log n := Real.log_le_log (by linarith) hnY
  set R := (Icc 1 n).filter fun b => ∀ p : ℕ, p ∈ b.primeFactors → Y < p with hR
  have hsplit : Real.log n * (R.card : ℝ) ≤ ∑ b ∈ R, Real.log b + 2 * n := by
    have h1 : Real.log n * (R.card : ℝ) =
        ∑ b ∈ R, Real.log b + ∑ b ∈ R, Real.log ((n : ℝ) / b) := by
      rw [← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun b hb => ?_
      have hb0 : (0 : ℝ) < b := by
        have := (mem_Icc.1 (mem_filter.1 hb).1).1; exact_mod_cast this
      rw [Real.log_div (by positivity) hb0.ne']
      ring
    have h2 : ∑ b ∈ R, Real.log ((n : ℝ) / b) ≤ ∑ b ∈ Icc 1 n, Real.log ((n : ℝ) / b) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b hb _ => ?_
      obtain ⟨h1, hbn⟩ := mem_Icc.1 hb
      have hb0 : (0 : ℝ) < b := by exact_mod_cast h1
      exact Real.log_nonneg ((one_le_div hb0).2 (by exact_mod_cast hbn))
    linarith [sum_log_div_le n]
  have hswap : ∑ b ∈ R, Real.log b =
      ∑ d ∈ Icc 1 n, Λ d * ((R.filter (d ∣ ·)).card : ℝ) := by
    have : ∑ b ∈ R, Real.log b = ∑ b ∈ R, ∑ d ∈ b.divisors, Λ d :=
      sum_congr rfl fun b _ => vonMangoldt_sum.symm
    rw [this, sum_comm' (t' := Icc 1 n) (s' := fun d => R.filter (d ∣ ·))]
    · refine sum_congr rfl fun d _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro b d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hR]
      constructor
      · rintro ⟨⟨⟨h1, hbn⟩, hr⟩, hdb, hb0⟩
        exact ⟨⟨⟨⟨h1, hbn⟩, hr⟩, hdb⟩, Nat.pos_of_dvd_of_pos hdb (by omega),
          (Nat.le_of_dvd (by omega) hdb).trans hbn⟩
      · rintro ⟨⟨⟨⟨h1, hbn⟩, hr⟩, hdb⟩, -⟩
        exact ⟨⟨⟨h1, hbn⟩, hr⟩, hdb, by omega⟩
  have hterm : ∀ d ∈ Icc 1 n, Λ d * ((R.filter (d ∣ ·)).card : ℝ) ≤
      if Y < d then Λ d * (A * n / (d * Real.log Y) + 1) else 0 := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := mem_Icc.1 hd
    by_cases hΛ : Λ d = 0
    · rw [hΛ, zero_mul]; split_ifs <;> simp
    have hpp : IsPrimePow d := vonMangoldt_ne_zero_iff.1 hΛ
    have hd2 : d ≠ 1 := hpp.ne_one
    have hp := Nat.minFac_prime hd2
    by_cases hpY : (d.minFac : ℝ) ≤ Y
    ·
      have hempty : R.filter (d ∣ ·) = ∅ := by
        refine filter_eq_empty_iff.2 fun b hb hdb => ?_
        obtain ⟨hb1, hr⟩ := mem_filter.1 hb
        have hb0 : b ≠ 0 := by have := (mem_Icc.1 hb1).1; omega
        have := hr _ (Nat.mem_primeFactors.2 ⟨hp, (Nat.minFac_dvd d).trans hdb, hb0⟩)
        linarith
      rw [hempty, card_empty, Nat.cast_zero, mul_zero]
      split_ifs
      · exact mul_nonneg vonMangoldt_nonneg (by positivity)
      · exact le_rfl
    push Not at hpY
    have hYd : Y < d := lt_of_lt_of_le hpY (by exact_mod_cast Nat.minFac_le (by omega))
    simp only [hYd, ite_true]
    refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    have hdiv : n / d < n := Nat.div_lt_self hn0 (by omega)
    have hcard := (card_rough_dvd_le (Y := Y) (n := n) (d := d) (by omega))
    have hih := ih (n / d) hdiv
    have hnd : ((n / d : ℕ) : ℝ) ≤ n / d := Nat.cast_div_le
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    calc ((R.filter (d ∣ ·)).card : ℝ) ≤ roughCount Y (n / d) := by exact_mod_cast hcard
      _ ≤ A * ((n / d : ℕ) : ℝ) / Real.log Y + 1 := hih
      _ ≤ A * (n / d) / Real.log Y + 1 := by gcongr
      _ = A * n / (d * Real.log Y) + 1 := by field_simp
  have hmert : ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => Y < d), Λ d / d ≤
      Real.log n - Real.log Y + 2 * E := by
    have hn := Mertens.sum_mangoldt_div_eq_log (x := (n : ℝ)) hn1
    have hy := Mertens.sum_mangoldt_div_eq_log (x := Y) (by linarith)
    rw [Nat.floor_natCast] at hn
    have hfl : ⌊Y⌋₊ ≤ n := Nat.floor_le_of_le hnY
    have hsplit : ∑ d ∈ Ioc 0 n, Λ d / d =
        ∑ d ∈ Ioc 0 ⌊Y⌋₊, Λ d / d + ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => Y < d), Λ d / d := by
      rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
      congr 1
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [mem_Ioc, mem_filter, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by omega, h2⟩, (Nat.floor_lt' (by omega)).1 h1⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨(Nat.floor_lt' (by omega)).2 h3, h2⟩
    rw [abs_le] at hn hy
    linarith [hn.2, hy.1]
  have hpsi : ∑ d ∈ Icc 1 n, Λ d ≤ E * n := by
    have := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at this
    have hIcc : Icc 1 n = Ioc 0 n := by ext b; simp only [mem_Icc, mem_Ioc]; omega
    rw [hIcc]
    linarith
  have hsum : ∑ b ∈ R, Real.log b ≤
      A * n / Real.log Y * (Real.log n - Real.log Y + 2 * E) + E * n := by
    rw [hswap]
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_filter]
    have : ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => Y < d), Λ d * (A * n / (d * Real.log Y) + 1) =
        A * n / Real.log Y * ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => Y < d), Λ d / d +
          ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => Y < d), Λ d := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      have : (0 : ℝ) < d := by
        have := (mem_Icc.1 (mem_filter.1 hd).1).1; exact_mod_cast this
      field_simp
    rw [this]
    have h1 : ∑ d ∈ (Icc 1 n).filter (fun d : ℕ => Y < d), Λ d ≤ ∑ d ∈ Icc 1 n, Λ d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
    have h2 : 0 ≤ A * n / Real.log Y := by positivity
    have := mul_le_mul_of_nonneg_left hmert h2
    linarith
  have hfinal : (R.card : ℝ) ≤ A * n / Real.log Y := by
    have hlogn0 : 0 < Real.log n := lt_of_lt_of_le hℓ hlogn
    rw [← mul_le_mul_iff_of_pos_left hlogn0]
    have hkey : 2 * E * A ≤ A / 2 * Real.log Y := by
      have : 4 * E ≤ Real.log Y := by linarith
      nlinarith
    have : A * n / Real.log Y * (2 * E) ≤ A / 2 * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]
      nlinarith
    have hAn : A * n / Real.log Y * Real.log Y = A * n := by field_simp
    nlinarith
  show ((roughCount Y n : ℕ) : ℝ) ≤ _
  unfold roughCount
  rw [← hR]
  linarith
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
theorem candidate_lt_cutoff {x: ℝ} (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {p : ℕ}
    (hp : p ∈ candidatePrimes x) : (p : ℝ) < proxyCutoff x :=
  lt_of_le_of_lt (mem_candidatePrimes hL hp).2.2 hYP
theorem prod_primes_split {x: ℝ} (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) (loc : ℕ → ℝ)
    (hloc : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ proxyCutoff x → p ∉ candidatePrimes x → loc p = 0) :
    ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - loc p)⁻¹ =
      (∏ p ∈ candidatePrimes x, (1 - loc p)⁻¹) *
        ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - loc p)⁻¹ := by
  have hdisj : Disjoint (candidatePrimes x) (primesIoc (proxyCutoff x) N) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    have := (mem_primesIoc.1 hp').2.1
    linarith [candidate_lt_cutoff hL hYP hp]
  rw [← prod_union hdisj]
  symm
  refine prod_subset (fun p hp => ?_) fun p hp hnot => ?_
  · rw [mem_filter, mem_range]
    rcases mem_union.1 hp with h | h
    · obtain ⟨hpp, -, hle⟩ := mem_candidatePrimes hL h
      have : (p : ℝ) ≤ N := (candidate_lt_cutoff hL hYP h).le.trans hYN
      exact ⟨by exact_mod_cast (show (p : ℝ) < N + 1 by linarith), hpp⟩
    · obtain ⟨hpp, -, hle⟩ := mem_primesIoc.1 h
      exact ⟨by exact_mod_cast (show (p : ℝ) < N + 1 by linarith), hpp⟩
  · rw [mem_filter, mem_range] at hp
    rw [mem_union, not_or] at hnot
    have hpY : (p : ℝ) ≤ proxyCutoff x := by
      by_contra h
      push Not at h
      exact hnot.2 (mem_primesIoc.2 ⟨hp.2, h, by exact_mod_cast (by omega : p ≤ N)⟩)
    rw [hloc p hp.2 hpY hnot.1, sub_zero, inv_one]
theorem proxyLoc_nonneg (x: ℝ) (j p: ℕ): 0 ≤ proxyLoc x j p := by
  unfold proxyLoc; split_ifs <;> positivity
theorem proxyLoc_le_one (x: ℝ) {j: ℕ} (hj: 1 ≤ j) (p: ℕ): proxyLoc x j p ≤ 1 := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold proxyLoc; split_ifs
  · exact inv_le_one_of_one_le₀ hj'
  · exact zero_le_one
  · exact le_rfl
theorem proxyLoc_of_candidate {x: ℝ} {j p: ℕ} (hp: p ∈ candidatePrimes x) :
    proxyLoc x j p = (j : ℝ)⁻¹ := by simp [proxyLoc, hp]
theorem proxyLoc_of_gt {x: ℝ} (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {j p : ℕ}
    (hp : proxyCutoff x < p) : proxyLoc x j p = 1 := by
  have hP : p ∉ candidatePrimes x := fun h => by linarith [candidate_lt_cutoff hL hYP h]
  simp [proxyLoc, hP, not_le.2 hp]
theorem proxyLoc_of_le {x: ℝ} {j p: ℕ} (hpY: (p: ℝ) ≤ proxyCutoff x)
    (hP : p ∉ candidatePrimes x) : proxyLoc x j p = 0 := by
  simp [proxyLoc, hP, hpY]
theorem dampedWeight_prime {x: ℝ} (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {j p : ℕ} (hpp : p.Prime)
    (hp : proxyCutoff x < p) : dampedWeight x j p = 1 := by
  rw [dampedWeight_eq_cmul x j hpp.ne_zero, cmul_prime _ hpp, proxyLoc_of_gt hL hYP hp]
set_option maxHeartbeats 800000 in
theorem sum_dampedWeight_div_le {x: ℝ} (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) {j : ℕ} (hj : 1 ≤ j) :
    ∑ m ∈ Icc 1 N, dampedWeight x j m / m ≤
      (∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
        ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := by
  have hsum : ∑ m ∈ Icc 1 N, dampedWeight x j m / m =
      ∑ m ∈ Icc 1 N, cmul (fun p => proxyLoc x j p / p) m := by
    refine sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    rw [dampedWeight_eq_cmul x j hm0, cmul_div hm0]
  rw [hsum]
  refine (sum_cmul_le_prod (fun p hp => by have := proxyLoc_nonneg x j p; positivity)
    (fun p hp => ?_) N).trans (le_of_eq ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]
    linarith [proxyLoc_le_one x hj p]
  · rw [prod_primes_split hL hYP hYN _ fun p hp hpY hP => by
      rw [proxyLoc_of_le hpY hP, zero_div]]
    apply congrArg₂ (fun (u v : ℝ) => u * v)
    · exact prod_congr rfl fun p hp => by rw [proxyLoc_of_candidate hp]
    · exact prod_congr rfl fun p hp => by
        rw [proxyLoc_of_gt hL hYP (mem_primesIoc.1 hp).2.1]
set_option maxHeartbeats 800000 in
theorem sum_dampedWeight_sq_div_le {x: ℝ} (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ j)
    (hrY : r < proxyCutoff x) :
    ∑ m ∈ Icc 1 N, dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m ≤
      (∏ p ∈ candidatePrimes x, (1 - r * ((j : ℝ)⁻¹) ^ 2 / p)⁻¹) *
        ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hsum : ∑ m ∈ Icc 1 N, dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m =
      ∑ m ∈ Icc 1 N, cmul (fun p => proxyLoc x j p * proxyLoc x j p * r / p) m := by
    refine sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    rw [dampedWeight_eq_cmul x j hm0, sq, ← cmul_mul_loc, ← cmul_mul_loc, cmul_div hm0]
  rw [hsum]
  refine (sum_cmul_le_prod (fun p hp => by have := proxyLoc_nonneg x j p; positivity)
    (fun p hp => ?_) N).trans (le_of_eq ?_)
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]
    unfold proxyLoc
    split_ifs with h1 h2
    · have : (j : ℝ)⁻¹ * (j : ℝ)⁻¹ * r ≤ 1 := by
        rw [mul_assoc, inv_mul_le_iff₀ (by linarith), mul_one]
        calc (j : ℝ)⁻¹ * r ≤ (j : ℝ)⁻¹ * j := by gcongr
          _ = 1 := inv_mul_cancel₀ (by linarith)
          _ ≤ j := hj'
      linarith
    · simp only [mul_zero, zero_mul]; linarith
    · have : proxyCutoff x < p := by push Not at h2; exact h2
      linarith
  · rw [prod_primes_split hL hYP hYN _ fun p hp hpY hP => by
      rw [proxyLoc_of_le hpY hP, zero_mul, zero_mul, zero_div]]
    apply congrArg₂ (fun (u v : ℝ) => u * v)
    · exact prod_congr rfl fun p hp => by rw [proxyLoc_of_candidate hp]; ring_nf
    · exact prod_congr rfl fun p hp => by
        rw [proxyLoc_of_gt hL hYP (mem_primesIoc.1 hp).2.1, one_mul, one_mul]
theorem dampedWeight_pow_mul {x: ℝ} {j p: ℕ} (hp: p ∈ candidatePrimes x) (hpp: p.Prime)
    (a : ℕ) {m : ℕ} (hm : m ≠ 0) :
    dampedWeight x j (p ^ a * m) = ((j : ℝ)⁻¹) ^ a * dampedWeight x j m := by
  rw [dampedWeight_eq_cmul x j (mul_ne_zero (pow_ne_zero _ hpp.ne_zero) hm),
    dampedWeight_eq_cmul x j hm, map_mul, cmul_prime_pow _ hpp, proxyLoc_of_candidate hp]
theorem factorization_eq_sum_dvd {p m N: ℕ} (hp: p.Prime) (hm: m ≠ 0) (hmN: m ≤ N) :
    (m.factorization p : ℝ) = ∑ a ∈ Icc 1 N, if p ^ a ∣ m then (1 : ℝ) else 0 := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
  have : (Icc 1 N).filter (fun a => p ^ a ∣ m) = Icc 1 (m.factorization p) := by
    ext a
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hm]
    have := Nat.factorization_lt p hm
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]
theorem sum_dampedWeight_log_div_le {x: ℝ} (hL: 1 ≤ Real.log x) {j: ℕ} (hj: 1 ≤ j)
    (N : ℕ) :
    ∑ m ∈ Icc 1 N, dampedWeight x j m *
        (Real.log m - Real.log (candidateStrip x m)) / m ≤
      2 * (j : ℝ)⁻¹ * (∑ p ∈ candidatePrimes x, Real.log p / p) *
        ∑ m ∈ Icc 1 N, dampedWeight x j m / m := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
  have ht1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj'
  set S := ∑ m ∈ Icc 1 N, dampedWeight x j m / m with hS
  have hexp : ∀ m ∈ Icc 1 N, Real.log m - Real.log (candidateStrip x m) =
      ∑ p ∈ candidatePrimes x, ∑ a ∈ Icc 1 N, if p ^ a ∣ m then Real.log p else 0 := by
    intro m hm
    obtain ⟨h1, hmN⟩ := mem_Icc.1 hm
    have hm0 : m ≠ 0 := by omega
    rw [candidateStrip, log_eq_log_stripPrimes_add _ hm0, add_sub_cancel_left,
      filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    split_ifs with hpm
    · rw [factorization_eq_sum_dvd (Nat.prime_of_mem_primeFactors hpm) hm0 hmN, sum_mul]
      exact sum_congr rfl fun a _ => by split_ifs <;> simp
    · refine (sum_eq_zero fun a ha => ?_).symm
      rw [ite_eq_right_iff]
      intro hdvd
      have hpp := (mem_candidatePrimes hL hp).1
      have ha1 := (mem_Icc.1 ha).1
      exact absurd (Nat.mem_primeFactors.2 ⟨hpp, (dvd_pow_self p (by omega)).trans hdvd, hm0⟩)
        hpm
  have hinner : ∀ p ∈ candidatePrimes x, ∀ a ∈ Icc 1 N,
      ∑ m ∈ Icc 1 N, dampedWeight x j m * (if p ^ a ∣ m then Real.log p else 0) / m ≤
        Real.log p * ((j : ℝ)⁻¹ / p) ^ a * S := by
    intro p hp a ha
    have hpp := (mem_candidatePrimes hL hp).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have h1 : ∑ m ∈ Icc 1 N, dampedWeight x j m * (if p ^ a ∣ m then Real.log p else 0) / m =
        Real.log p * ∑ m ∈ (Icc 1 N).filter (p ^ a ∣ ·), dampedWeight x j m / m := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [h1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlogp
    have hsub : (Icc 1 N).filter (p ^ a ∣ ·) ⊆ (Icc 1 N).image (p ^ a * ·) := by
      intro m hm
      obtain ⟨hmI, ⟨c, rfl⟩⟩ := mem_filter.1 hm
      obtain ⟨h1, h2⟩ := mem_Icc.1 hmI
      have hc : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | h
        · simp at h1
        · exact h
      exact mem_image.2 ⟨c, mem_Icc.2 ⟨hc, le_trans (Nat.le_mul_of_pos_left c
        (pow_pos hpp.pos a)) h2⟩, rfl⟩
    have hnn : ∀ m, 0 ≤ dampedWeight x j m / m := fun m =>
      div_nonneg (dampedWeight_nonneg x j m) (Nat.cast_nonneg m)
    calc ∑ m ∈ (Icc 1 N).filter (p ^ a ∣ ·), dampedWeight x j m / m
        ≤ ∑ m ∈ (Icc 1 N).image (p ^ a * ·), dampedWeight x j m / m :=
          sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnn m
      _ = ∑ c ∈ Icc 1 N, dampedWeight x j (p ^ a * c) / ((p ^ a * c : ℕ) : ℝ) :=
          sum_image fun c _ c' _ h =>
            Nat.eq_of_mul_eq_mul_left (pow_pos hpp.pos a) h
      _ = ((j : ℝ)⁻¹ / p) ^ a * S := by
          rw [hS, mul_sum]
          refine sum_congr rfl fun c hc => ?_
          have hc0 : c ≠ 0 := by have := (mem_Icc.1 hc).1; omega
          rw [dampedWeight_pow_mul hp hpp a hc0]
          push_cast
          rw [div_pow]
          field_simp
  have hgeom : ∀ p ∈ candidatePrimes x, ∑ a ∈ Icc 1 N, ((j : ℝ)⁻¹ / p) ^ a ≤
      2 * (j : ℝ)⁻¹ / p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
    have hq0 : 0 ≤ (j : ℝ)⁻¹ / p := by positivity
    have hq1 : (j : ℝ)⁻¹ / p ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hIcc : Icc 1 N = Ico 1 (N + 1) := rfl
    rw [hIcc]
    refine (geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    have : (j : ℝ)⁻¹ / p * 2 = 2 * (j : ℝ)⁻¹ / p := by ring
    nlinarith
  have hS0 : 0 ≤ S := sum_nonneg fun m _ =>
    div_nonneg (dampedWeight_nonneg x j m) (Nat.cast_nonneg m)
  clear_value S
  calc ∑ m ∈ Icc 1 N, dampedWeight x j m * (Real.log m - Real.log (candidateStrip x m)) / m
      = ∑ p ∈ candidatePrimes x, ∑ a ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
          dampedWeight x j m * (if p ^ a ∣ m then Real.log p else 0) / m := by
        rw [sum_congr rfl fun m hm => by rw [hexp m hm]]
        simp only [mul_sum, sum_div]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ candidatePrimes x, ∑ a ∈ Icc 1 N, Real.log p * ((j : ℝ)⁻¹ / p) ^ a * S :=
        sum_le_sum fun p hp => sum_le_sum fun a ha => hinner p hp a ha
    _ = ∑ p ∈ candidatePrimes x, Real.log p * (∑ a ∈ Icc 1 N, ((j : ℝ)⁻¹ / p) ^ a) * S := by
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum, sum_mul]
    _ ≤ ∑ p ∈ candidatePrimes x, Real.log p * (2 * (j : ℝ)⁻¹ / p) * S := by
        refine sum_le_sum fun p hp => ?_
        have hlogp : 0 ≤ Real.log p := Real.log_nonneg
          (by exact_mod_cast (mem_candidatePrimes hL hp).1.one_lt.le)
        gcongr
        exact hgeom p hp
    _ = _ := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun p _ => ?_
        ring
theorem prod_primes_ite_le (P: Finset ℕ) (u: ℕ → ℝ) (h0: ∀ p ∈ P, 0 ≤ u p)
    (h1 : ∀ p ∈ P, u p < 1) (N : ℕ) :
    ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - if p ∈ P then u p else 0)⁻¹ ≤
      ∏ p ∈ P, (1 - u p)⁻¹ := by
  have : ∏ p ∈ (range (N + 1)).filter Nat.Prime, (1 - if p ∈ P then u p else 0)⁻¹ =
      ∏ p ∈ ((range (N + 1)).filter Nat.Prime).filter (· ∈ P), (1 - u p)⁻¹ := by
    simp only [apply_ite (fun y : ℝ => (1 - y)⁻¹), sub_zero, inv_one]
    rw [← prod_filter]
  rw [this]
  refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => (mem_filter.1 hp).2)
    (fun p hp => inv_nonneg.2 (by linarith [h1 p (mem_filter.1 hp).2])) fun p hp _ => ?_
  rw [one_le_inv₀ (by linarith [h1 p hp])]
  linarith [h0 p hp]
theorem sum_dampedWeight_le: ∃ A C₁: ℝ, 0 < A ∧ ∀ (x: ℝ) (j W: ℕ) (θ: ℝ),
    1 ≤ Real.log x → 1 ≤ j → 2 ≤ proxyCutoff x → C₁ ≤ Real.log (proxyCutoff x) → 0 < θ →
    ∑ m ∈ Icc 1 W, dampedWeight x j m ≤
      A * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ +
        (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹ := by
  obtain ⟨A, C₁, hA, hrough⟩ := roughCount_le
  refine ⟨A, C₁, hA, fun x j W θ hL hj hY2 hC₁ hθ => ?_⟩
  set Y := proxyCutoff x with hYdef
  set P := candidatePrimes x with hPdef
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
  have ht1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj'
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_candidatePrimes hL hp).1
  set R : ℕ → Prop := fun n => ∀ p : ℕ, p ∈ n.primeFactors → Y < p with hRdef
  have hsplit : ∀ m ∈ Icc 1 W, dampedWeight x j m ≤
      if R (stripPrimes P m) then dampedWeight x j (partPrimes P m) else 0 := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    have hfac : dampedWeight x j m =
        dampedWeight x j (stripPrimes P m) * dampedWeight x j (partPrimes P m) := by
      rw [dampedWeight_eq_cmul x j hm0, dampedWeight_eq_cmul x j (stripPrimes_ne_zero P m),
        dampedWeight_eq_cmul x j (partPrimes_ne_zero P m), ← map_mul,
        stripPrimes_mul_partPrimes P hm0]
    rw [hfac]
    have hpart0 := dampedWeight_nonneg x j (partPrimes P m)
    split_ifs with hR
    · exact mul_le_of_le_one_left hpart0 (dampedWeight_le_one x hj _)
    · simp only [hRdef, not_forall, not_lt] at hR
      obtain ⟨p, hp, hpY⟩ := hR
      rw [primeFactors_stripPrimes, mem_filter] at hp
      rw [dampedWeight_eq_cmul x j (stripPrimes_ne_zero P m),
        cmul_eq_zero (p := p) (by rw [primeFactors_stripPrimes, mem_filter]; exact hp)
          (proxyLoc_of_le hpY hp.2), zero_mul]
  have hmaps : ∀ m ∈ Icc 1 W, partPrimes P m ∈ Icc 1 W := by
    intro m hm
    obtain ⟨h1, hmW⟩ := mem_Icc.1 hm
    have hm0 : m ≠ 0 := by omega
    exact mem_Icc.2 ⟨Nat.pos_of_ne_zero (partPrimes_ne_zero P m),
      (partPrimes_le P hm0).trans hmW⟩
  have hfiber : ∀ a ∈ Icc 1 W, ∑ m ∈ (Icc 1 W).filter (partPrimes P · = a),
      (if R (stripPrimes P m) then dampedWeight x j (partPrimes P m) else 0) ≤
        (if a.primeFactors ⊆ P then dampedWeight x j a else 0) *
          (A * W / (a * Real.log Y) + 1) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hga := dampedWeight_nonneg x j a
    by_cases haP : a.primeFactors ⊆ P
    · simp only [haP, ite_true]
      set F := (Icc 1 W).filter (partPrimes P · = a) with hF
      have hsum : ∑ m ∈ F,
          (if R (stripPrimes P m) then dampedWeight x j (partPrimes P m) else 0) =
          dampedWeight x j a * (F.filter fun m => R (stripPrimes P m)).card := by
        rw [sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2], sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum]
      refine mul_le_mul_of_nonneg_left ?_ hga
      have hcard : (F.filter fun m => R (stripPrimes P m)).card ≤ roughCount Y (W / a) := by
        unfold roughCount
        refine card_le_card_of_injOn (stripPrimes P) (fun m hm => ?_) ?_
        · rw [mem_coe, mem_filter, hF, mem_filter, mem_Icc] at hm
          obtain ⟨⟨⟨h1, hmW⟩, hpa⟩, hR⟩ := hm
          have hm0 : m ≠ 0 := by omega
          have hmul := stripPrimes_mul_partPrimes P hm0
          rw [hpa] at hmul
          rw [mem_coe, mem_filter, mem_Icc]
          refine ⟨⟨Nat.pos_of_ne_zero (stripPrimes_ne_zero P m), ?_⟩, hR⟩
          rw [Nat.le_div_iff_mul_le (by omega), hmul]
          exact hmW
        · intro m hm m' hm' h
          rw [mem_coe, mem_filter, hF, mem_filter, mem_Icc] at hm hm'
          have e1 := stripPrimes_mul_partPrimes P (show m ≠ 0 by omega)
          have e2 := stripPrimes_mul_partPrimes P (show m' ≠ 0 by omega)
          rw [hm.1.2] at e1
          rw [hm'.1.2] at e2
          rw [← e1, ← e2, h]
      have hW : ((W / a : ℕ) : ℝ) ≤ W / a := Nat.cast_div_le
      calc ((F.filter fun m => R (stripPrimes P m)).card : ℝ) ≤ roughCount Y (W / a) := by
            exact_mod_cast hcard
        _ ≤ A * ((W / a : ℕ) : ℝ) / Real.log Y + 1 := hrough Y hY2 hC₁ _
        _ ≤ A * (W / a) / Real.log Y + 1 := by gcongr
        _ = A * W / (a * Real.log Y) + 1 := by field_simp
    · simp only [haP, ite_false, zero_mul]
      refine le_of_eq (sum_eq_zero fun m hm => ?_)
      exfalso
      apply haP
      rw [← (mem_filter.1 hm).2, primeFactors_partPrimes]
      exact fun p hp => (mem_filter.1 hp).2
  set Ploc : ℕ → ℝ := fun p => if p ∈ P then (j : ℝ)⁻¹ / p else 0 with hPloc
  set Qloc : ℕ → ℝ := fun p => if p ∈ P then (p : ℝ) ^ (-θ) else 0 with hQloc
  have hp2 : ∀ p ∈ P, (2 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hPp p hp).two_le
  have hEulerP : ∑ a ∈ Icc 1 W, cmul Ploc a ≤ ∏ p ∈ P, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    refine (sum_cmul_le_prod (fun p _ => ?_) (fun p _ => ?_) W).trans
      (prod_primes_ite_le P _ (fun p hp => by positivity) (fun p hp => ?_) W)
    · simp only [hPloc]; split_ifs <;> positivity
    · simp only [hPloc]; split_ifs with h
      · rw [div_lt_one (by linarith [hp2 p h])]; linarith [hp2 p h]
      · norm_num
    · rw [div_lt_one (by linarith [hp2 p hp])]; linarith [hp2 p hp]
  have hrpow : ∀ p ∈ P, (p : ℝ) ^ (-θ) < 1 := fun p hp =>
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hp2 p hp]) (by linarith)
  have hEulerQ : ∑ a ∈ Icc 1 W, cmul Qloc a ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-θ))⁻¹ := by
    refine (sum_cmul_le_prod (fun p _ => ?_) (fun p _ => ?_) W).trans
      (prod_primes_ite_le P _ (fun p hp => by positivity) hrpow W)
    · simp only [hQloc]; split_ifs <;> positivity
    · simp only [hQloc]; split_ifs with h
      · exact hrpow p h
      · norm_num
  have hfirst : ∀ a ∈ Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) / a ≤
      cmul Ploc a := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (mem_Icc.1 ha).1; omega
    split_ifs with haP
    · rw [dampedWeight_eq_cmul x j ha0, cmul_div ha0]
      refine le_of_eq (cmul_congr fun p hp => ?_)
      simp [hPloc, haP hp, proxyLoc_of_candidate (haP hp)]
    · rw [zero_div]
      exact cmul_nonneg (fun p _ => by simp only [hPloc]; split_ifs <;> positivity) a
  have hsecond : ∀ a ∈ Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) ≤
      (W : ℝ) ^ θ * cmul Qloc a := by
    intro a ha
    obtain ⟨ha1, haW⟩ := mem_Icc.1 ha
    have ha0 : a ≠ 0 := by omega
    have hcQ := cmul_nonneg (loc := Qloc) (fun p _ => by
      simp only [hQloc]; split_ifs <;> positivity) a
    split_ifs with haP
    · have hQ : cmul Qloc a = (a : ℝ) ^ (-θ) := by
        rw [← cmul_rpow (-θ) ha0]
        exact cmul_congr fun p hp => by simp [hQloc, haP hp]
      rw [hQ]
      have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have : (1 : ℝ) ≤ (W : ℝ) ^ θ * (a : ℝ) ^ (-θ) := by
        rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow (by linarith) (by exact_mod_cast haW) hθ.le
      linarith [dampedWeight_le_one x hj a]
    · positivity
  calc ∑ m ∈ Icc 1 W, dampedWeight x j m
      ≤ ∑ m ∈ Icc 1 W, (if R (stripPrimes P m) then dampedWeight x j (partPrimes P m) else 0) :=
        sum_le_sum hsplit
    _ = ∑ a ∈ Icc 1 W, ∑ m ∈ (Icc 1 W).filter (partPrimes P · = a),
          (if R (stripPrimes P m) then dampedWeight x j (partPrimes P m) else 0) :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ a ∈ Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) *
          (A * W / (a * Real.log Y) + 1) := sum_le_sum hfiber
    _ = A * W / Real.log Y *
            ∑ a ∈ Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) / a +
          ∑ a ∈ Icc 1 W, (if a.primeFactors ⊆ P then dampedWeight x j a else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun a ha => ?_
        have : (0 : ℝ) < a := by have := (mem_Icc.1 ha).1; exact_mod_cast this
        field_simp
    _ ≤ A * W / Real.log Y * ∑ a ∈ Icc 1 W, cmul Ploc a +
          ∑ a ∈ Icc 1 W, (W : ℝ) ^ θ * cmul Qloc a := by
        gcongr with a ha a ha
        · exact hfirst a ha
        · exact hsecond a ha
    _ ≤ _ := by
        rw [← mul_sum]
        gcongr
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset
theorem sum_piFinset_succ_eq {M: Type*} [AddCommMonoid M] (S: Finset ℕ) {r: ℕ}
    (i : Fin (r + 1)) (G : (Fin (r + 1) → ℕ) → M) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S), G m =
      ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => S), G (i.insertNth m₀ m') := by
  have h := Finset.filter_piFinset_eq_map_insertNthEquiv (p := i)
    (fun _ : Fin (r + 1) => S) (fun _ => True)
  simp only [filter_true] at h
  rw [h, sum_map, sum_product]
  rfl
theorem prod_insertNth {r: ℕ} (i: Fin (r + 1)) (m₀: ℕ) (m' : Fin r → ℕ) :
    ∏ k, (i.insertNth m₀ m' : Fin (r + 1) → ℕ) k = m₀ * ∏ k, m' k := by
  rw [Fin.prod_univ_succAbove _ i]
  simp
theorem sum_prod_sub_prod_eq (S: Finset ℕ) (Ψ: ℕ → ℝ) (A B: ℕ → ℝ) (r: ℕ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S),
        Ψ (∏ k, m k) * (∏ k, A (m k) - ∏ k, B (m k)) =
      ∑ i : Fin (r + 1), ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => S),
        Ψ (m₀ * ∏ k, m' k) * (A m₀ - B m₀) *
          ∏ k, (if i.succAbove k < i then B else A) (m' k) := by
  set H : ℕ → ℝ := fun i => ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S),
    Ψ (∏ k, m k) * ∏ k : Fin (r + 1), (if (k : ℕ) < i then B else A) (m k) with hH
  have h0 : H 0 = ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S),
      Ψ (∏ k, m k) * ∏ k, A (m k) := by simp [hH]
  have h1 : H (r + 1) = ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S),
      Ψ (∏ k, m k) * ∏ k, B (m k) := by
    simp only [hH]
    refine sum_congr rfl fun m _ => ?_
    congr 1
    exact prod_congr rfl fun k _ => by simp [k.isLt]
  have hstep : ∀ i : Fin (r + 1), H i - H (i + 1) =
      ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => S),
        Ψ (m₀ * ∏ k, m' k) * (A m₀ - B m₀) *
          ∏ k, (if i.succAbove k < i then B else A) (m' k) := by
    intro i
    simp only [hH]
    rw [← sum_sub_distrib, sum_piFinset_succ_eq S i]
    refine sum_congr rfl fun m₀ _ => sum_congr rfl fun m' _ => ?_
    rw [prod_insertNth, Fin.prod_univ_succAbove _ i, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, lt_irrefl,
      ite_false, lt_add_one, ite_true]
    have hsame : ∀ k : Fin r,
        (if ((i.succAbove k : Fin (r + 1)) : ℕ) < (i : ℕ) + 1 then B else A) =
          (if i.succAbove k < i then B else A) := by
      intro k
      have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
      have : ((i.succAbove k : Fin (r + 1)) : ℕ) < (i : ℕ) + 1 ↔ i.succAbove k < i := by
        rw [Fin.lt_def]
        constructor
        · intro h
          have : ((i.succAbove k : Fin (r + 1)) : ℕ) ≠ i := fun h' => hne (Fin.ext h')
          omega
        · intro h; omega
      simp only [this]
    have hsame' : ∀ k : Fin r,
        (if ((i.succAbove k : Fin (r + 1)) : ℕ) < (i : ℕ) then B else A) =
          (if i.succAbove k < i then B else A) := by
      intro k
      simp only [Fin.lt_def]
    simp only [hsame, hsame']
    ring
  have hL : ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S),
      Ψ (∏ k, m k) * (∏ k, A (m k) - ∏ k, B (m k)) = H 0 - H (r + 1) := by
    rw [h0, h1, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => mul_sub _ _ _
  rw [hL, ← Finset.sum_range_sub' H (r + 1), ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [← hstep i]
theorem sum_prod_le_mass_count {S: Finset ℕ} (hS: ∀ a ∈ S, 1 ≤ a) {r: ℕ}
    (v : Fin (r + 1) → ℕ → ℝ) (hv : ∀ k a, 0 ≤ v k a) {c : ℝ}
    (hc : ∀ w : ℝ, 0 ≤ w → ∑ a ∈ S, (if (a : ℝ) ≤ w then v 0 a else 0) ≤ c * w)
    {X : ℝ} (hX : 0 ≤ X) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S),
        (if ((∏ k, m k : ℕ) : ℝ) ≤ X then ∏ k, v k (m k) else 0) ≤
      c * X * ∏ k : Fin r, ∑ a ∈ S, v k.succ a / a := by
  rw [sum_piFinset_succ_eq S 0, sum_comm, prod_univ_sum, mul_sum]
  refine sum_le_sum fun m' hm' => ?_
  have hpos : ∀ k, (1 : ℝ) ≤ m' k := fun k => by
    exact_mod_cast hS _ (Fintype.mem_piFinset.1 hm' k)
  have hprodpos : (0 : ℝ) < ∏ k, (m' k : ℝ) := prod_pos fun k _ => by linarith [hpos k]
  have hV : 0 ≤ ∏ k : Fin r, v k.succ (m' k) := prod_nonneg fun k _ => hv _ _
  have hterm : ∀ m₀ ∈ S,
      (if ((∏ k, (Fin.insertNth (0 : Fin (r + 1)) m₀ m' : Fin (r + 1) → ℕ) k : ℕ) : ℝ) ≤ X
        then ∏ k, v k ((Fin.insertNth (0 : Fin (r + 1)) m₀ m' : Fin (r + 1) → ℕ) k) else 0) =
        (∏ k : Fin r, v k.succ (m' k)) *
          (if (m₀ : ℝ) ≤ X / ∏ k, (m' k : ℝ) then v 0 m₀ else 0) := by
    intro m₀ _
    rw [prod_insertNth, Fin.prod_univ_succ]
    simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    push_cast
    have hiff : (m₀ : ℝ) * ∏ i, (m' i : ℝ) ≤ X ↔ (m₀ : ℝ) ≤ X / ∏ k, (m' k : ℝ) :=
      (le_div_iff₀ hprodpos).symm
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · ring
  rw [sum_congr rfl hterm, ← mul_sum]
  calc (∏ k : Fin r, v k.succ (m' k)) *
        ∑ m₀ ∈ S, (if (m₀ : ℝ) ≤ X / ∏ k, (m' k : ℝ) then v 0 m₀ else 0)
      ≤ (∏ k : Fin r, v k.succ (m' k)) * (c * (X / ∏ k, (m' k : ℝ))) :=
        mul_le_mul_of_nonneg_left (hc _ (div_nonneg hX hprodpos.le)) hV
    _ = c * X * ∏ k, v k.succ (m' k) / m' k := by
        rw [prod_div_distrib]
        field_simp
theorem sum_piFinset_eq_sum_fiber {M: Type*} [AddCommMonoid M] (S: Finset ℕ) {r: ℕ}
    (G : ℕ → (Fin r → ℕ) → M) {T : Finset ℕ}
    (hT : ∀ m ∈ Fintype.piFinset (fun _ : Fin r => S), ∏ k, m k ∈ T) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin r => S), G (∏ k, m k) m =
      ∑ n ∈ T, ∑ m ∈ Fintype.piFinset (fun _ : Fin r => S) with ∏ k, m k = n, G n m := by
  rw [← sum_fiberwise_of_maps_to hT]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
def factorizationTuples (r n: ℕ): Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => n.divisors).filter fun m => ∏ k, m k = n
theorem card_factorizationTuples_le (r: ℕ) {n: ℕ} (hn: n ≠ 0) :
    ((factorizationTuples r n).card : ℝ) ≤ cmul (fun _ => (r : ℝ)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h1 : n = 1
  · subst h1
    rw [map_one]
    have : factorizationTuples r 1 ⊆ {fun _ => 1} := by
      intro m hm
      rw [mem_singleton]
      funext k
      have := Fintype.mem_piFinset.1 (mem_filter.1 hm).1 k
      simpa using this
    exact_mod_cast (card_le_card this).trans (card_singleton _).le
  have hc0 : 0 ≤ cmul (fun _ => (r : ℝ)) n := cmul_nonneg (fun _ _ => Nat.cast_nonneg r) n
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have : factorizationTuples 0 n = ∅ := by
      refine filter_eq_empty_iff.2 fun m _ hm => h1 ?_
      rw [← hm]
      simp
    rw [this, card_empty, Nat.cast_zero]
    exact cmul_nonneg (fun _ _ => le_rfl) n
  have hp := Nat.minFac_prime h1
  set p := n.minFac with hpdef
  have hpn : p ∣ n := Nat.minFac_dvd n
  set n' := n / p with hn'def
  have hnn' : n = p * n' := (Nat.mul_div_cancel' hpn).symm
  have hn'0 : n' ≠ 0 := by
    intro h; rw [h, mul_zero] at hnn'; exact hn hnn'
  have hn'lt : n' < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
  classical
  let idx : (Fin r → ℕ) → Fin r := fun m =>
    if h : (univ.filter fun k => p ∣ m k).Nonempty then
      (univ.filter fun k => p ∣ m k).min' h else ⟨0, hr⟩
  have hidx : ∀ m ∈ factorizationTuples r n, p ∣ m (idx m) := by
    intro m hm
    have hprod := (mem_filter.1 hm).2
    have : p ∣ ∏ k, m k := hprod ▸ hpn
    obtain ⟨k, -, hk⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 this
    have hne : (univ.filter fun k => p ∣ m k).Nonempty := ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩⟩
    simp only [idx, hne, dite_true]
    exact (mem_filter.1 ((univ.filter fun k => p ∣ m k).min'_mem hne)).2
  let φ : (Fin r → ℕ) → Fin r × (Fin r → ℕ) := fun m =>
    (idx m, Function.update m (idx m) (m (idx m) / p))
  have hmaps : ∀ m ∈ factorizationTuples r n,
      φ m ∈ (univ : Finset (Fin r)) ×ˢ factorizationTuples r n' := by
    intro m hm
    have hprod := (mem_filter.1 hm).2
    have hk := hidx m hm
    refine mem_product.2 ⟨mem_univ _, ?_⟩
    have hprod' : ∏ k, Function.update m (idx m) (m (idx m) / p) k = n' := by
      rw [Finset.prod_update_of_mem (mem_univ _), sdiff_singleton_eq_erase]
      have h2 := Finset.mul_prod_erase univ m (mem_univ (idx m))
      rw [hprod] at h2
      obtain ⟨c, hc⟩ := hk
      rw [hc, Nat.mul_div_cancel_left _ hp.pos]
      rw [hc, mul_assoc] at h2
      rw [hn'def, ← h2, Nat.mul_div_cancel_left _ hp.pos]
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => ?_, hprod'⟩
    rw [Nat.mem_divisors]
    exact ⟨hprod' ▸ Finset.dvd_prod_of_mem _ (mem_univ k), hn'0⟩
  have hinj : Set.InjOn φ (factorizationTuples r n) := by
    intro m hm m' hm' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hidx', hupd⟩ := h
    have hk := hidx m hm
    have hk' := hidx m' hm'
    funext k
    by_cases hkk : k = idx m
    · subst hkk
      have := congrFun hupd (idx m)
      rw [Function.update_self, ← hidx', Function.update_self] at this
      have hk'' : p ∣ m' (idx m) := by rw [hidx']; exact hk'
      rw [← Nat.div_mul_cancel hk, ← Nat.div_mul_cancel hk'', this]
    · have := congrFun hupd k
      have hkk' : k ≠ idx m' := hidx' ▸ hkk
      rw [Function.update_of_ne hkk, Function.update_of_ne hkk'] at this
      exact this
  have hcard := card_le_card_of_injOn φ (fun m hm => hmaps m hm) hinj
  rw [card_product, card_univ, Fintype.card_fin] at hcard
  have hih := ih n' hn'lt hn'0
  calc ((factorizationTuples r n).card : ℝ) ≤ r * (factorizationTuples r n').card := by
        exact_mod_cast hcard
    _ ≤ r * cmul (fun _ => (r : ℝ)) n' := by gcongr
    _ = cmul (fun _ => (r : ℝ)) n := by
        rw [hnn', map_mul, cmul_prime _ hp]
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
noncomputable def tupleWeight (S : Finset ℕ) {r : ℕ} (v : Fin r → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Fintype.piFinset (fun _ : Fin r => S) with ∏ k, m k = n, ∏ k, v k (m k)
theorem tupleWeight_nonneg (S: Finset ℕ) {r: ℕ} {v: Fin r → ℕ → ℝ}
    (hv : ∀ k m, 0 ≤ v k m) (n : ℕ) : 0 ≤ tupleWeight S v n :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => hv _ _
theorem sum_tupleWeight_mul_le (S: Finset ℕ) {r: ℕ} {v: Fin r → ℕ → ℝ}
    (hv : ∀ k m, 0 ≤ v k m) {l : ℕ → ℝ} (hl : ∀ p, p.Prime → 0 ≤ l p) (T : Finset ℕ) :
    ∑ n ∈ T, tupleWeight S v n * cmul l n ≤ ∏ k, ∑ m ∈ S, v k m * cmul l m := by
  rw [prod_univ_sum]
  unfold tupleWeight
  simp only [sum_mul]
  have h : ∑ n ∈ T, ∑ m ∈ Fintype.piFinset (fun _ : Fin r => S) with ∏ k, m k = n,
      (∏ k, v k (m k)) * cmul l n =
      ∑ m ∈ (Fintype.piFinset (fun _ : Fin r => S)).filter (fun m => ∏ k, m k ∈ T),
        ∏ k, v k (m k) * cmul l (m k) := by
    rw [← sum_fiberwise_of_maps_to (s := (Fintype.piFinset (fun _ : Fin r => S)).filter
      (fun m => ∏ k, m k ∈ T)) (t := T) (g := fun m => ∏ k, m k)
      (fun m hm => (mem_filter.1 hm).2)]
    refine sum_congr rfl fun n hn => ?_
    rw [filter_filter]
    refine (sum_congr ?_ fun m hm => ?_)
    · ext m; simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hn, h2⟩
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rw [(mem_filter.1 hm).2.2.symm, map_prod, prod_mul_distrib]
  rw [h]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ =>
    prod_nonneg fun k _ => mul_nonneg (hv _ _) (cmul_nonneg hl _)
theorem tupleWeight_le {x: ℝ} {j: ℕ} {S: Finset ℕ} (hS: ∀ m ∈ S, 1 ≤ m) {r: ℕ}
    {v : Fin r → ℕ → ℝ} (hv : ∀ k m, 0 ≤ v k m) (hvg : ∀ k m, 1 ≤ m → v k m ≤ dampedWeight x j m)
    {n : ℕ} (hn : n ≠ 0) :
    tupleWeight S v n ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n := by
  unfold tupleWeight
  have hsub : (Fintype.piFinset (fun _ : Fin r => S)).filter (fun m => ∏ k, m k = n) ⊆
      factorizationTuples r n := by
    intro m hm
    obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun k => Nat.mem_divisors.2
      ⟨hprod ▸ Finset.dvd_prod_of_mem _ (mem_univ k), hn⟩, hprod⟩
  have hterm : ∀ m ∈ (Fintype.piFinset (fun _ : Fin r => S)).filter (fun m => ∏ k, m k = n),
      ∏ k, v k (m k) ≤ dampedWeight x j n := by
    intro m hm
    obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
    have hpos : ∀ k, 1 ≤ m k := fun k => hS _ (Fintype.mem_piFinset.1 hmS k)
    calc ∏ k, v k (m k) ≤ ∏ k, dampedWeight x j (m k) :=
          prod_le_prod₀ (fun k _ => hv _ _) fun k _ => hvg k _ (hpos k)
      _ = dampedWeight x j n := by
          rw [← hprod, dampedWeight_eq_cmul x j (prod_ne_zero_iff.2 fun k _ => by
            have := hpos k; omega), map_prod]
          exact prod_congr rfl fun k _ => dampedWeight_eq_cmul x j (n := m k) (by
            have := hpos k; omega)
  calc ∑ m ∈ (Fintype.piFinset (fun _ : Fin r => S)).filter (fun m => ∏ k, m k = n),
        ∏ k, v k (m k)
      ≤ ∑ _m ∈ (Fintype.piFinset (fun _ : Fin r => S)).filter (fun m => ∏ k, m k = n),
          dampedWeight x j n := sum_le_sum hterm
    _ = dampedWeight x j n *
          ((Fintype.piFinset (fun _ : Fin r => S)).filter (fun m => ∏ k, m k = n)).card := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ dampedWeight x j n * (factorizationTuples r n).card := by
        have := dampedWeight_nonneg x j n
        gcongr
    _ ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n :=
        mul_le_mul_of_nonneg_left (card_factorizationTuples_le r hn)
          (dampedWeight_nonneg x j n)
theorem exists_of_tupleWeight_ne_zero (S: Finset ℕ) {r: ℕ} {v: Fin r → ℕ → ℝ} {n: ℕ}
    (h : tupleWeight S v n ≠ 0) :
    ∃ m : Fin r → ℕ, (∀ k, m k ∈ S) ∧ ∏ k, m k = n ∧ ∀ k, v k (m k) ≠ 0 := by
  unfold tupleWeight at h
  obtain ⟨m, hm, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
  exact ⟨m, Fintype.mem_piFinset.1 hmS, hprod, fun k hk => hne (prod_eq_zero (mem_univ k) hk)⟩
noncomputable def primeWeight (x γ : ℝ) (m : ℕ) : ℝ :=
  if m.Prime ∧ x ^ γ < m then 1 else 0
theorem primeWeight_nonneg (x γ: ℝ) (m: ℕ): 0 ≤ primeWeight x γ m := by
  unfold primeWeight; split_ifs <;> norm_num
theorem primeWeight_le_one (x γ: ℝ) (m: ℕ): primeWeight x γ m ≤ 1 := by
  unfold primeWeight; split_ifs <;> norm_num
section Factor
variable {x γ: ℝ} {j: ℕ}
theorem primeWeight_le_dampedWeight (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ) (m : ℕ) : primeWeight x γ m ≤ dampedWeight x j m := by
  unfold primeWeight
  split_ifs with h
  · rw [dampedWeight_prime hL hYP h.1 (lt_of_le_of_lt hYγ h.2)]
  · exact dampedWeight_nonneg x j m
theorem unstrippedProxy_le_dampedWeight (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ)
    (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (m : ℕ) : unstrippedProxy x γ j m ≤ dampedWeight x j m := by
  obtain ⟨-, h1⟩ := unstrippedProxy_le hx hL hγ hj m
  refine h1.trans ?_
  obtain ⟨-, hPiD⟩ := prod_le_dampedDensity hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  have hg := dampedWeight_nonneg x j m
  have hD1 : 1 ≤ dampedDensity x j * (γ * Real.log x) :=
    hY.trans (mul_le_mul_of_nonneg_right hPiD hγL.le)
  have hite : (if x ^ γ < m then dampedWeight x j m else 0) ≤ dampedWeight x j m := by
    split_ifs <;> linarith
  calc (if x ^ γ < m then dampedWeight x j m else 0) / (dampedDensity x j * (γ * Real.log x))
      ≤ (if x ^ γ < m then dampedWeight x j m else 0) :=
        div_le_self (by split_ifs <;> linarith) hD1
    _ ≤ _ := hite
theorem sum_primeWeight_le (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ) (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => proxyLoc x j p * ρ / p) m ≤
      ρ * ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p := by
  rw [mul_sum]
  have hsub : (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m) ⊆ primesIoc (x ^ γ) N := by
    intro m hm
    obtain ⟨hmI, hp, hlt⟩ := mem_filter.1 hm
    exact mem_primesIoc.2 ⟨hp, hlt, by exact_mod_cast (mem_Icc.1 hmI).2⟩
  calc ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => proxyLoc x j p * ρ / p) m
      = ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m), ρ * ((1 : ℝ) / m) := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        unfold primeWeight
        split_ifs with h
        · rw [one_mul, cmul_prime _ h.1,
            proxyLoc_of_gt hL hYP (lt_of_le_of_lt hYγ h.2)]
          ring
        · rw [zero_mul]
    _ ≤ ∑ p ∈ primesIoc (x ^ γ) N, ρ * ((1 : ℝ) / p) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
theorem sum_primeWeight_div_le (N: ℕ) :
    ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p := by
  have hsub : (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m) ⊆ primesIoc (x ^ γ) N := by
    intro m hm
    obtain ⟨hmI, hp, hlt⟩ := mem_filter.1 hm
    exact mem_primesIoc.2 ⟨hp, hlt, by exact_mod_cast (mem_Icc.1 hmI).2⟩
  calc ∑ m ∈ Icc 1 N, primeWeight x γ m * cmul (fun p => (p : ℝ)⁻¹) m
      = ∑ m ∈ (Icc 1 N).filter (fun m : ℕ => m.Prime ∧ x ^ γ < m), (1 : ℝ) / m := by
        rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        unfold primeWeight
        split_ifs with h
        · rw [one_mul, cmul_prime _ h.1, one_div]
        · rw [zero_mul]
    _ ≤ ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
theorem sum_unstrippedProxy_div_le (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ)
    (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) :
    ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  set ν := (dampedDensity x j * (γ * Real.log x))⁻¹ with hν
  have hterm : ∀ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ν * (dampedWeight x j m / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    rw [cmul_inv hm0]
    obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj m
    have hite : (if x ^ γ < m then dampedWeight x j m else 0) ≤ dampedWeight x j m := by
      have := dampedWeight_nonneg x j m; split_ifs <;> linarith
    calc unstrippedProxy x γ j m * (m : ℝ)⁻¹
        ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) * (m : ℝ)⁻¹ := by
          gcongr
          exact h1.trans (div_le_div_of_nonneg_right hite (by positivity))
      _ = ν * (dampedWeight x j m / m) := by rw [hν]; ring
  have hsum := sum_dampedWeight_div_le hL hYP hYN hj
  have hPP : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIoc.1 hp).1.two_le
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
  calc ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => (p : ℝ)⁻¹) m
      ≤ ∑ m ∈ Icc 1 N, ν * (dampedWeight x j m / m) := sum_le_sum hterm
    _ = ν * ∑ m ∈ Icc 1 N, dampedWeight x j m / m := (mul_sum _ _ _).symm
    _ ≤ ν * ((∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) /
          ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) := by
        have hPc : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
          have := hD; unfold dampedDensity at this
          exact pos_of_mul_pos_right this hPi.le
        have key : ∀ a b c d : ℝ, b ≠ 0 → (a * b * c)⁻¹ * (b * d) = d / (a * c) := by
          intro a b c d hb
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp
        rw [hν, dampedDensity]
        exact key _ _ _ _ hPc.ne'
    _ ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := div_le_self hPP hY
theorem sum_unstrippedProxy_sq_le (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ)
    (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) {r : ℝ} (hr : 0 ≤ r) (hrj : r ≤ j) (hrY : r < proxyCutoff x) :
    ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set ν := (dampedDensity x j * (γ * Real.log x))⁻¹ with hν
  have hterm : ∀ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      ν * (dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    have hc : cmul (fun p => proxyLoc x j p * r / p) m =
        dampedWeight x j m * cmul (fun _ => r) m / m := by
      rw [← cmul_div hm0, cmul_mul_loc, dampedWeight_eq_cmul x j hm0]
    rw [hc]
    obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj m
    have hite : (if x ^ γ < m then dampedWeight x j m else 0) ≤ dampedWeight x j m := by
      have := dampedWeight_nonneg x j m; split_ifs <;> linarith
    have hnn : 0 ≤ dampedWeight x j m * cmul (fun _ => r) m / m :=
      div_nonneg (mul_nonneg (dampedWeight_nonneg x j m) (cmul_nonneg (fun _ _ => hr) m))
        (Nat.cast_nonneg m)
    calc unstrippedProxy x γ j m * (dampedWeight x j m * cmul (fun _ => r) m / m)
        ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) *
            (dampedWeight x j m * cmul (fun _ => r) m / m) := by
          gcongr
          exact h1.trans (div_le_div_of_nonneg_right hite (by positivity))
      _ = ν * (dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m) := by rw [hν]; ring
  have hsum := sum_dampedWeight_sq_div_le hL hYP hYN hj hr hrj hrY
  have hPP : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have := (mem_primesIoc.1 hp).2.1
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
  have hPc : ∏ p ∈ candidatePrimes x, (1 - r * ((j : ℝ)⁻¹) ^ 2 / p)⁻¹ ≤
      ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
      have : r * ((j : ℝ)⁻¹) ^ 2 ≤ 1 := by
        rw [sq, ← mul_assoc]
        have : r * (j : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hrj
        have := inv_le_one_of_one_le₀ hj'
        nlinarith [inv_nonneg.2 (show (0 : ℝ) ≤ j by linarith)]
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
      have ht : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj'
      have ht0 : 0 ≤ (j : ℝ)⁻¹ := by positivity
      have hrt : r * ((j : ℝ)⁻¹) ^ 2 ≤ (j : ℝ)⁻¹ := by
        rw [sq, ← mul_assoc]
        have : r * (j : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hrj
        nlinarith
      have h1 : 0 < 1 - (j : ℝ)⁻¹ / p := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      apply inv_anti₀ h1
      have : r * ((j : ℝ)⁻¹) ^ 2 / p ≤ (j : ℝ)⁻¹ / p :=
        div_le_div_of_nonneg_right hrt (by linarith)
      linarith
  have hPcpos : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    have := hD; unfold dampedDensity at this
    exact pos_of_mul_pos_right this hPi.le
  have hν0 : 0 ≤ ν := by positivity
  calc ∑ m ∈ Icc 1 N, unstrippedProxy x γ j m * cmul (fun p => proxyLoc x j p * r / p) m
      ≤ ∑ m ∈ Icc 1 N, ν * (dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m) :=
        sum_le_sum hterm
    _ = ν * ∑ m ∈ Icc 1 N, dampedWeight x j m ^ 2 * cmul (fun _ => r) m / m :=
        (mul_sum _ _ _).symm
    _ ≤ ν * ((∏ p ∈ candidatePrimes x, (1 - r * ((j : ℝ)⁻¹) ^ 2 / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hν0
    _ ≤ ν * ((∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹) := by gcongr
    _ = (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹) /
          ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) := by
        have key : ∀ a b c d : ℝ, b ≠ 0 → (a * b * c)⁻¹ * (b * d) = d / (a * c) := by
          intro a b c d hb
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp
        rw [hν, dampedDensity]
        exact key _ _ _ _ hPcpos.ne'
    _ ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - r / p)⁻¹ := div_le_self hPP hY
end Factor
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
theorem sum_tuple_eq_sum_fiber {M r: ℕ} (hr: 1 ≤ r) (Ψ: ℕ → ℝ)
    (hΨ : ∀ h, M < h → Ψ h = 0) (α : ℕ → ℝ) (v : Fin r → ℕ → ℝ) :
    ∑ m₀ ∈ Icc 1 M, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 M),
        Ψ (m₀ * ∏ k, m' k) * α m₀ * ∏ k, v k (m' k) =
      ∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, Ψ (m₀ * n) * α m₀ * tupleWeight (Icc 1 M) v n := by
  refine sum_congr rfl fun m₀ hm₀ => ?_
  have hm₀1 : 1 ≤ m₀ := (mem_Icc.1 hm₀).1
  have hT : ∀ m ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 M), ∏ k, m k ∈ Icc 1 (M ^ r) := by
    intro m hm
    have hk : ∀ k, m k ∈ Icc 1 M := Fintype.mem_piFinset.1 hm
    refine mem_Icc.2 ⟨Finset.one_le_prod fun k _ => (mem_Icc.1 (hk k)).1, ?_⟩
    calc ∏ k, m k ≤ ∏ _k : Fin r, M := prod_le_prod fun k _ => (mem_Icc.1 (hk k)).2
      _ = M ^ r := by rw [prod_const, card_univ, Fintype.card_fin]
  rw [sum_piFinset_eq_sum_fiber (Icc 1 M) (fun n m' => Ψ (m₀ * n) * α m₀ * ∏ k, v k (m' k)) hT]
  simp only [← mul_sum]
  unfold tupleWeight
  symm
  refine sum_subset (fun n hn => ?_) fun n hn hnM => ?_
  · obtain ⟨h1, h2⟩ := mem_Icc.1 hn
    refine mem_Icc.2 ⟨h1, h2.trans ?_⟩
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ r := Nat.pow_le_pow_right (by omega) hr
  · have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have : M < n := by
      by_contra h
      exact hnM (mem_Icc.2 ⟨hn1, by omega⟩)
    rw [hΨ _ (lt_of_lt_of_le this (Nat.le_mul_of_pos_left n hm₀1)), zero_mul, zero_mul]
theorem abs_sum_tail_le {M: ℕ} (Ψ α βt β h: ℕ → ℝ) {S B: ℝ} (hB: 0 < B)
    (hΨ0 : ∀ n, M < n → Ψ n = 0) (hΨ : ∀ n, |Ψ n| ≤ S) (hα : ∀ m, |α m| ≤ 1)
    (hβt : ∀ n, 0 ≤ βt n ∧ βt n ≤ β n * h n / B) :
    |∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, Ψ (m₀ * n) * α m₀ * βt n| ≤
      S * (M / B) * ∑ n ∈ Icc 1 M, β n * h n / n := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (hΨ 0)
  have hcount : ∀ n ∈ Icc 1 M, ∑ m₀ ∈ Icc 1 M, |Ψ (m₀ * n)| ≤ S * (M / n) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsub : ∑ m₀ ∈ Icc 1 M, |Ψ (m₀ * n)| = ∑ m₀ ∈ Icc 1 (M / n), |Ψ (m₀ * n)| := by
      symm
      refine sum_subset (fun m hm => ?_) fun m hm hmn => ?_
      · obtain ⟨h1, h2⟩ := mem_Icc.1 hm
        exact mem_Icc.2 ⟨h1, h2.trans (Nat.div_le_self M n)⟩
      · have h1 := (mem_Icc.1 hm).1
        have : M / n < m := by
          by_contra h
          exact hmn (mem_Icc.2 ⟨h1, by omega⟩)
        have : M < m * n := by
          rw [Nat.div_lt_iff_lt_mul (by omega)] at this
          exact this
        rw [hΨ0 _ this, abs_zero]
    rw [hsub]
    calc ∑ m₀ ∈ Icc 1 (M / n), |Ψ (m₀ * n)| ≤ ∑ _m₀ ∈ Icc 1 (M / n), S :=
          sum_le_sum fun _ _ => hΨ _
      _ = S * (M / n : ℕ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_comm]
      _ ≤ S * (M / n) := mul_le_mul_of_nonneg_left Nat.cast_div_le hS
  calc |∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, Ψ (m₀ * n) * α m₀ * βt n|
      ≤ ∑ m₀ ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |Ψ (m₀ * n)| * βt n := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m₀ _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hβt n).1, mul_comm |Ψ _| |α m₀|, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (hβt n).1) (hα m₀)
    _ = ∑ n ∈ Icc 1 M, βt n * ∑ m₀ ∈ Icc 1 M, |Ψ (m₀ * n)| := by
        rw [sum_comm]
        exact sum_congr rfl fun n _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ n ∈ Icc 1 M, β n * h n / B * (S * (M / n)) := by
        refine sum_le_sum fun n hn => ?_
        exact mul_le_mul (hβt n).2 (hcount n hn) (sum_nonneg fun _ _ => abs_nonneg _)
          ((hβt n).1.trans (hβt n).2)
    _ = S * (M / B) * ∑ n ∈ Icc 1 M, β n * h n / n := by
        rw [mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have : (n : ℝ) ≠ 0 := by have := (mem_Icc.1 hn).1; positivity
        field_simp
theorem sum_cells_eq {R: Type*} [AddCommMonoid R] (f: ℕ → R) (lam: ℕ → ℝ)
    (hmono : ∀ a, lam a ≤ lam (a + 1)) (A : ℕ) :
    ∑ a ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, f m =
      ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, f m := by
  induction A with
  | zero => simp [Finset.Ioc_eq_empty_of_le le_rfl]
  | succ A ih =>
    rw [sum_range_succ, ih]
    have h0A : ⌊lam 0⌋₊ ≤ ⌊lam A⌋₊ :=
      Nat.floor_le_floor (monotone_nat_of_le_succ hmono (Nat.zero_le A))
    exact sum_Ioc_consecutive f h0A (Nat.floor_le_floor (hmono A))
theorem sum_Icc_eq_sum_cells {R: Type*} [AddCommMonoid R] (f: ℕ → R) (lam: ℕ → ℝ)
    (hmono : ∀ a, lam a ≤ lam (a + 1)) (h0 : 0 ≤ lam 0) {M A : ℕ} (hA : (M : ℝ) ≤ lam A)
    (hlow : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ lam 0 → f m = 0) (hhigh : ∀ m, M < m → f m = 0) :
    ∑ m ∈ Icc 1 M, f m = ∑ a ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, f m := by
  rw [sum_cells_eq f lam hmono A]
  have hMA : M ≤ ⌊lam A⌋₊ := Nat.le_floor hA
  have h0A : ⌊lam 0⌋₊ ≤ ⌊lam A⌋₊ :=
    Nat.floor_le_floor (monotone_nat_of_le_succ hmono (Nat.zero_le A))
  have e1 : ∑ m ∈ Icc 1 M, f m = ∑ m ∈ Ioc 0 ⌊lam A⌋₊, f m := by
    refine sum_subset (fun m hm => ?_) fun m hm hmM => ?_
    · obtain ⟨h1, h2⟩ := mem_Icc.1 hm
      exact mem_Ioc.2 ⟨by omega, h2.trans hMA⟩
    · obtain ⟨h1, -⟩ := mem_Ioc.1 hm
      exact hhigh m (by
        by_contra h
        exact hmM (mem_Icc.2 ⟨by omega, by omega⟩))
  have e2 : ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, f m = ∑ m ∈ Ioc 0 ⌊lam A⌋₊, f m := by
    refine sum_subset (fun m hm => ?_) fun m hm hm0 => ?_
    · obtain ⟨h1, h2⟩ := mem_Ioc.1 hm
      exact mem_Ioc.2 ⟨by omega, h2⟩
    · obtain ⟨h1, h2⟩ := mem_Ioc.1 hm
      have : m ≤ ⌊lam 0⌋₊ := by
        by_contra h
        exact hm0 (mem_Ioc.2 ⟨by omega, h2⟩)
      exact hlow m h1 ((Nat.le_floor_iff h0).1 this)
  rw [e1, e2]
end Erdos408.TypeII
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace ResiduePath
variable {A: Model F P J m} {n: ℕ} (Q: ResiduePath A n)
def edgeOscillation (theta: ℝ) (i: Fin n): ℂ :=
  let ν := A.pattern (Q.pattern i)
  let D := ν.D (Q.source i) (Q.free i)
  let uBig : P.BigAux J := fun g => Q.free i g.val
  let z := ν.coefficient (P.restrictBig (Q.source i)) (P.restrictBig (Q.target i)) uBig *
    imaginaryPower D A.zeta
  let zr := star (ν.coefficient (P.restrictBig (Q.target i)) (P.restrictBig (Q.source i)) uBig *
    imaginaryPower D A.zeta)
  (if edgeForward i then z else zr) * phase (theta * (Q.step i : ℝ))
theorem edgeCoefficient_split (theta: ℝ) (i: Fin n) :
    Q.edgeCoefficient theta i =
      (edgeSymmetryFactor P (J + F.ell) *
        (A.pattern (Q.pattern i)).auxMass (Q.free i) *
        (A.pattern (Q.pattern i)).physicalTargetMass : ℝ) * Q.edgeOscillation theta i := by
  dsimp only [edgeCoefficient, edgeOscillation]
  rw [mul_assoc]
def reconstructedRawWeight (S: LifespanAssignment P n) (y: P.SmallResidues)
    (rho : ℝ) (i : Fin n) : ℝ :=
  rawEdgeWeight A n rho (A.pattern (Q.pattern i)) (Q.free i)
    (permuteActive (Q.sourcePerm i) (Q.stateAfter S y i.castSucc))
    (permuteActive (Q.targetPerm i) (Q.stateBefore S y i.succ))
    (Q.reconstructedTransferChoice S y i)
theorem reconstructed_edge_coefficient (S: LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) (rho theta : ℝ) (i : Fin n) :
    edgeChoiceCoefficient A n rho theta i
        ((Q.reconstructedHistory S hS y).after i.castSucc)
        ((Q.reconstructedHistory S hS y).before i.succ)
        ((Q.reconstructedHistory S hS y).edge i) =
      (Q.reconstructedRawWeight S y rho i : ℂ) * Q.edgeOscillation theta i := by
  dsimp only [reconstructedHistory, edgeChoiceCoefficient, reconstructedRawWeight,
    edgeOscillation, stateAfter, stateBefore, permuteActive, source, target, step]
  rw [mul_assoc]
def reconstructedScalarWeight (S: LifespanAssignment P n) (hS: Q.lifespanValid S)
    (y : P.SmallResidues) (rho : ℝ) : ℝ :=
  P.memoryMass F J n (Q.stateBefore S y 0) *
    (∏ i : Fin (n + 1), ghostChoiceWeight F n rho i (Q.reconstructedGhostChoice S hS y i)) *
    (∏ i : Fin n, edgeSymmetryFactor P (J + F.ell) * Q.reconstructedRawWeight S y rho i)
theorem reconstructed_weight_split (S: LifespanAssignment P n)
    (hS : Q.lifespanValid S) (y : P.SmallResidues) (rho theta : ℝ) :
    (Q.reconstructedHistory S hS y).Weight rho theta =
      (Q.reconstructedScalarWeight S hS y rho : ℂ) * ∏ i : Fin n, Q.edgeOscillation theta i := by
  unfold MemoryHistory.Weight
  simp_rw [Q.reconstructed_edge_coefficient S hS y rho theta]
  simp only [reconstructedHistory, reconstructedScalarWeight, Complex.ofReal_mul,
    Complex.ofReal_prod, Finset.prod_mul_distrib]
  ac_rfl
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
theorem primeGroups_prod_split {R: Type*} [CommMonoid R] (P: PrimeGroups)
    (f : P.Group → R) :
    (∏ g : P.Group, f g) = (∏ g : P.SmallGroup, f g.val) * ∏ g : P.BigGroup, f g.val := by
  let e : {g : P.Group // ¬ P.big g = false} ≃ P.BigGroup :=
    Equiv.subtypeEquivRight (fun g => by cases P.big g <;> simp)
  have hc : (∏ g : {g : P.Group // ¬ P.big g = false}, f g.val) =
      ∏ g : P.BigGroup, f g.val := Fintype.prod_equiv e _ _ (fun _ => rfl)
  have he := Fintype.prod_subtype_mul_prod_subtype (fun g : P.Group => P.big g = false) f
  rw [hc] at he
  exact he.symm
theorem markMass_split (P: PrimeGroups) (M: ℕ) :
    P.markMass M = (∏ g : P.SmallGroup, (P.V g.val) ^ (-(M : ℤ))) *
      ∏ g : P.BigGroup, (P.V g.val) ^ (-(M : ℤ)) :=
  primeGroups_prod_split P _
theorem physicalTargetMass_split {F: FixedData} {P: PrimeGroups} {J m: ℕ}
    (nu : Pattern P J F.ell m) :
    nu.physicalTargetMass = smallTargetFactor (P := P) F *
      ∏ g : P.BigGroup, (P.V g.val) ^ (-(nu.t g.val : ℤ)) := by
  unfold Pattern.physicalTargetMass smallTargetFactor
  rw [primeGroups_prod_split]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  simp only [Pattern.t, nu.small g.val g.property, Finset.card_empty, Nat.add_zero]
theorem memoryMass_empty {F: FixedData} {P: PrimeGroups} (J n: ℕ)
    (y : P.SmallResidues) (a : P.Labels (J + F.ell)) :
    P.memoryMass F J n (y, a, fun _ => 0) =
      if P.smallPhysical y a then
        (Fintype.card P.SmallResidues : ℝ)⁻¹ *
          (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
          (∏ g : P.BigGroup, ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (a g.val j))
      else 0 := by
  simp [PrimeGroups.memoryMass, PrimeGroups.groupMemoryMass]
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ} {A: Model F P J m}
  (Q : ResiduePath A n)
theorem stateBefore_initial (S: LifespanAssignment P n) (y: P.SmallResidues) :
    Q.stateBefore S y 0 = (y, Q.labels 0, fun _ => 0) := by
  apply Prod.ext
  · change translateSmallResidues (Q.offset 0) y = y
    rw [offset_zero, translateSmallResidues_zero]
  · apply Prod.ext
    · rfl
    · funext g
      exact Q.memoryBefore_zero S g
theorem reconstructed_initial_mass (S: LifespanAssignment P n) (y: P.SmallResidues)
    (hy : Q.SmallCompatible y) :
    P.memoryMass F J n (Q.stateBefore S y 0) =
      (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
        (∏ g : P.BigGroup, ∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) := by
  rw [Q.stateBefore_initial, memoryMass_empty]
  have hp := hy 0
  rw [offset_zero, translateSmallResidues_zero] at hp
  exact ite_eq_left hp
end ResiduePath
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
namespace ResiduePath
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
  {A : Model F P J m} (Q : ResiduePath A n)
def spanGhostFactor (S: LifespanAssignment P n) (i: Fin (n + 1))
    (g : P.BigGroup) (p : P.Prime g.val) : ℝ :=
  (if Q.ghostBirthAt g p (S g p) i then
    -eta F n i * (p.val * baselinePrime F n p.val : ℝ)⁻¹ else 1) *
  (if Q.ghostStopAt g p (S g p) i then -eta F n i else 1) *
  (if Q.pendingBefore g p (S g p) i ∧ Q.pendingAfter g p (S g p) i ∧
      ((Q.offset i - Q.spanAnchor (S g p) : ℤ) : ZMod p.val) = 0 then
    visitQ F.q n i else 1)
end ResiduePath
def SpanGhostWeightTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    (∀ g, P.V g ≠ 0) → ∀ hS : Q.lifespanValid S,
    ∀ (y : P.SmallResidues) (i : Fin (n + 1)),
      ghostChoiceWeight F n 1 i (Q.reconstructedGhostChoice S hS y i) *
          (∏ g : P.BigGroup, ((Q.ghostBirthPrimes S i g).card.factorial : ℝ)) =
        ∏ g : P.BigGroup, ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p
end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def SpanMarkWeightTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    Q.Valid → Q.lifespanValid S →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ g : P.BigGroup, P.V g.val ≠ 0 →
      (∏ j : Fin (J + F.ell), tiltedMu F P n g.val (Q.labels 0 g.val j)) *
        (∏ i : Fin n,
          (∏ j : Fin (J + F.ell),
            if (A.pattern (Q.pattern i)).shared g.val j ∨ j ∈ Q.promotionSlots S i g then 1
            else tiltedMu F P n g.val (Q.target i g.val j)) *
          (P.V g.val) ^ (-((Q.promotionSlots S i g).card : ℤ))) *
        (∏ i : Fin (n + 1), ∏ p : P.Prime g.val, Q.spanGhostFactor S i g p) =
      (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ) *
        (∏ i : Fin n, (P.V g.val) ^ (-((A.pattern (Q.pattern i)).t g.val : ℤ))) *
        (∏ p : P.Prime g.val, Q.spanWeight g p (S g p))
end Erdos821.S2Core
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
