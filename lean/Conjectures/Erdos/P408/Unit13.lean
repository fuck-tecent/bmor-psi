import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit11
import Conjectures.Erdos.P408.Unit12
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

section
namespace Erdos408.TypeII
open Finset Real
theorem bandWeight_eq (q x a: ℝ) (n: ℕ) :
    bandWeight q x a n = q ^ ((primeCount (band x a) n : ℤ) - 1) *
      ((primeCount (band x a) n : ℝ) / harmonicMass (band x a)) := by
  simp [bandWeight, markedWeight]
theorem zpow_mul_le {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (ω: ℕ) :
    q ^ ((ω : ℤ) - 1) * ω ≤ 1 / (1 - q) := by
  rcases Nat.eq_zero_or_pos ω with rfl | hω
  · simp only [Nat.cast_zero, mul_zero]; exact div_nonneg zero_le_one (by linarith)
  obtain ⟨n, rfl⟩ : ∃ n, ω = n + 1 := ⟨ω - 1, by omega⟩
  have hz : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [hz, zpow_natCast]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / q - 1 by
    have : 0 < 1 / q := by positivity
    linarith) n
  rw [add_sub_cancel, one_div_pow] at hb
  have hqn : 0 < q ^ n := by positivity
  have h1 : ((n + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 + n * (1 / q - 1) := by
    have h1q : 1 - q ≤ 1 / q - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hq]
      nlinarith
    push_cast
    nlinarith
  have h2 : ((n + 1 : ℕ) : ℝ) * (1 - q) ≤ 1 / q ^ n := h1.trans hb
  rw [le_div_iff₀ hqn] at h2
  rw [le_div_iff₀ (by linarith)]
  nlinarith
theorem bandWeight_nonneg {q: ℝ} (hq: 0 < q) (x a: ℝ) (n: ℕ): 0 ≤ bandWeight q x a n := by
  rw [bandWeight_eq]
  have : 0 ≤ harmonicMass (band x a) := sum_nonneg fun p _ => by positivity
  positivity
theorem bandWeight_le {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (x a: ℝ) (n: ℕ)
    (hV : 0 < harmonicMass (band x a)) :
    bandWeight q x a n ≤ 1 / ((1 - q) * harmonicMass (band x a)) := by
  rw [bandWeight_eq]
  calc q ^ ((primeCount (band x a) n : ℤ) - 1) *
        ((primeCount (band x a) n : ℝ) / harmonicMass (band x a))
      = q ^ ((primeCount (band x a) n : ℤ) - 1) * (primeCount (band x a) n : ℝ) /
          harmonicMass (band x a) := by ring
    _ ≤ 1 / (1 - q) / harmonicMass (band x a) :=
        div_le_div_of_nonneg_right (zpow_mul_le hq hq₁ _) hV.le
    _ = _ := by rw [div_div]
theorem prod_zpow_eq {ι: Type*} (s: Finset ι) {q: ℝ} (hq: q ≠ 0) (e: ι → ℤ) :
    ∏ i ∈ s, q ^ e i = q ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add₀ hq]
theorem markedWeight_eq_prod {q: ℝ} (hq: q ≠ 0) (x: ℝ) {K: ℕ} (a: Fin K → ℝ) (n: ℕ) :
    markedWeight Finset.univ q (fun c => band x (a c)) n = ∏ c, bandWeight q x (a c) n := by
  simp only [bandWeight_eq, markedWeight, prod_mul_distrib]
  congr 1
  rw [prod_zpow_eq _ hq]
  congr 1
  push_cast
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
  simp
theorem harmonicMass_band_ge: ∃ L₀: ℝ, ∀ x a: ℝ, L₀ ≤ Real.log x → 1 / 10 ≤ a →
    1 / 2 ≤ harmonicMass (band x a) := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  refine ⟨(6 * E + 3) ^ (10 : ℝ), fun x a hL ha => ?_⟩
  have hL1 : 1 ≤ Real.log x := by
    have : (1 : ℝ) ≤ (6 * E + 3) ^ (10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hLa : 6 * E + 3 ≤ Real.log x ^ a := by
    calc 6 * E + 3 = ((6 * E + 3) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ Real.log x ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hL (by norm_num)
      _ ≤ Real.log x ^ a := Real.rpow_le_rpow_of_exponent_le hL1 ha
  set y := Real.exp (Real.log x ^ a) with hy
  have hy2 : 2 ≤ y := by
    have := Real.add_one_le_exp (Real.log x ^ a)
    linarith
  have hyz : y ≤ Real.exp (2 * Real.log x ^ a) := Real.exp_le_exp.2 (by linarith)
  have hsub : primesIoc y (Real.exp (2 * Real.log x ^ a)) ⊆ band x a := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIoc.1 hp
    unfold band
    rw [mem_filter, mem_Icc]
    exact ⟨⟨Nat.ceil_le.2 hlo.le, Nat.le_floor hhi⟩, hpp⟩
  have hmass := hE y (Real.exp (2 * Real.log x ^ a)) hy2 hyz
  rw [hy, Real.log_exp, Real.log_exp, mul_div_assoc, div_self (by linarith), mul_one] at hmass
  have hlog2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hEdiv : E / Real.log x ^ a ≤ 1 / 6 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : Real.log 2 - E / Real.log x ^ a ≤
      ∑ p ∈ primesIoc y (Real.exp (2 * Real.log x ^ a)), (1 : ℝ) / p := by
    rw [abs_le] at hmass; linarith [hmass.1]
  have h2 : ∑ p ∈ primesIoc y (Real.exp (2 * Real.log x ^ a)), (1 : ℝ) / p ≤
      harmonicMass (band x a) :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  linarith
theorem band_disjoint {x a a' : ℝ} (hL: 1 < Real.log x) (h: a + 1 / logLog x ≤ a') :
    Disjoint (band x a) (band x a') := by
  have hL0 : 0 < Real.log x := by linarith
  have hT : 0 < logLog x := Real.log_pos hL
  have hgrow : 2 * Real.log x ^ a < Real.log x ^ a' := by
    have hLT : Real.log x ^ (1 / logLog x) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hL0]
      congr 1
      unfold logLog at hT ⊢
      field_simp
    calc 2 * Real.log x ^ a < Real.exp 1 * Real.log x ^ a := by
          have := Real.exp_one_gt_d9
          have : 0 < Real.log x ^ a := by positivity
          nlinarith
      _ = Real.log x ^ (a + 1 / logLog x) := by
          rw [Real.rpow_add hL0, hLT, mul_comm]
      _ ≤ Real.log x ^ a' := Real.rpow_le_rpow_of_exponent_le hL.le h
  refine disjoint_left.2 fun p hp hp' => ?_
  unfold band at hp hp'
  rw [mem_filter, mem_Icc] at hp hp'
  have h1 : (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) :=
    (Nat.le_floor_iff (by positivity)).1 hp.1.2
  have h2 : Real.exp (Real.log x ^ a') ≤ p := Nat.ceil_le.1 hp'.1.1
  have := Real.exp_lt_exp.2 hgrow
  linarith
theorem primeCount_prime_mul {S: Finset ℕ} (hS: ∀ q ∈ S, q.Prime) {p: ℕ} (hp: p.Prime)
    (hpS : p ∉ S) (h : ℕ) : primeCount S (p * h) = primeCount S h := by
  unfold primeCount
  congr 1
  refine filter_congr fun q hq => ⟨fun hdvd => ?_, fun hdvd => dvd_mul_of_dvd_right hdvd p⟩
  rcases (Nat.Prime.dvd_mul (hS q hq)).1 hdvd with h' | h'
  · exact absurd ((Nat.prime_dvd_prime_iff_eq (hS q hq) hp).1 h' ▸ hq) hpS
  · exact h'
theorem band_prime {x a: ℝ} {p: ℕ} (hp: p ∈ band x a): p.Prime := by
  unfold band at hp
  exact (mem_filter.1 hp).2
theorem bandWeight_prime_mul {q x a a' : ℝ} (hdisj: Disjoint (band x a) (band x a')) {p: ℕ}
    (hp : p ∈ band x a') (h : ℕ) : bandWeight q x a (p * h) = bandWeight q x a h := by
  rw [bandWeight_eq, bandWeight_eq,
    primeCount_prime_mul (fun q hq => band_prime hq) (band_prime hp)
      (disjoint_right.1 hdisj hp)]
theorem slotCount_prime_mul {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) (B: (Fin k → ℕ) → ℝ)
    {p : ℕ} (hp : p.Prime) (hpu : ∀ i, (p : ℝ) ≤ x ^ u i) (h : ℕ) :
    slotCount x u v B (p * h) = slotCount x u v B h := by
  unfold slotCount
  congr 1
  refine filter_congr fun Q hQ => ?_
  have hQ' : ∀ i, (Q i).Prime ∧ x ^ u i < Q i := fun i => by
    have := Fintype.mem_piFinset.1 (mem_filter.1 hQ).1 i
    exact (mem_filter.1 this).2
  have hcop : Nat.Coprime (∏ i, Q i) p := by
    refine Nat.Coprime.symm (Nat.coprime_prod_right_iff.2 fun i _ => ?_)
    refine (Nat.coprime_primes hp (hQ' i).1).2 fun hpq => ?_
    have := (hQ' i).2
    rw [← hpq] at this
    linarith [hpu i]
  exact hcop.dvd_mul_left
theorem slotCount_nonneg {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) {B: (Fin k → ℕ) → ℝ}
    (hB : ∀ Q, 0 ≤ B Q) (h : ℕ) : 0 ≤ slotCount x u v B h :=
  sum_nonneg fun _ _ => hB _
theorem slotMean_nonneg {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ) {B: (Fin k → ℕ) → ℝ}
    (hB : ∀ Q, 0 ≤ B Q) : 0 ≤ slotMean x u v B :=
  sum_nonneg fun _ _ => div_nonneg (hB _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
theorem slotCount_le {c x: ℝ} (hx: 1 < x) (hc: 0 < c) (hT: 0 < logLog x) {k: ℕ}
    (u v : Fin (k + 1) → ℝ) {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1)
    (hu : ∀ i, c / logLog x ^ 20 ≤ u i) {h : ℕ} (h1 : 1 ≤ h) (hh : (h : ℝ) ≤ x ^ 2) :
    slotCount x u v B h ≤ (2 * logLog x ^ 20 / c) ^ (k + 1) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  set e := c / logLog x ^ 20 with he
  have he0 : 0 < e := by positivity
  set D := h.primeFactors.filter fun q : ℕ => x ^ e < q with hD
  have hsub : (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ h) ⊆
      Fintype.piFinset fun _ : Fin (k + 1) => D := by
    intro Q hQ
    obtain ⟨hQs, hdvd⟩ := mem_filter.1 hQ
    refine Fintype.mem_piFinset.2 fun i => ?_
    have hQi := (mem_filter.1 (Fintype.mem_piFinset.1 (mem_filter.1 hQs).1 i)).2
    rw [hD, mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hQi.1, (Finset.dvd_prod_of_mem _ (mem_univ i)).trans hdvd, by omega⟩, ?_⟩
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx.le (hu i)) hQi.2
  have hcount : slotCount x u v B h ≤ ((slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ h)).card := by
    unfold slotCount
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact sum_le_sum fun Q _ => (hB _).2
  have hcard : (D.card : ℝ) ≤ 2 * logLog x ^ 20 / c := by
    have hprod_le : ∏ q ∈ D, (q : ℝ) ≤ h := by
      have hdvd : ∏ q ∈ D, q ∣ h :=
        (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd h)
      have := Nat.le_of_dvd (by omega) hdvd
      rw [← Nat.cast_prod]
      exact_mod_cast this
    have hlow : (x ^ e) ^ D.card ≤ ∏ q ∈ D, (q : ℝ) := by
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q hq =>
        (mem_filter.1 hq).2.le
    have hle : (x ^ e) ^ D.card ≤ x ^ 2 := (hlow.trans hprod_le).trans hh
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast x 2] at hle
    have := (Real.rpow_le_rpow_left_iff hx).1 hle
    rw [he] at this
    rw [le_div_iff₀ hc]
    have hT20 : 0 < logLog x ^ 20 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hT20] at this
    push_cast at this
    linarith
  calc slotCount x u v B h ≤ ((slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ h)).card := hcount
    _ ≤ (Fintype.piFinset fun _ : Fin (k + 1) => D).card := by exact_mod_cast card_le_card hsub
    _ = (D.card : ℝ) ^ (k + 1) := by
        rw [Fintype.card_piFinset_const]; push_cast; rfl
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
theorem sum_inv_primes_le: ∃ E₂: ℝ, 0 ≤ E₂ ∧ ∀ x: ℝ, 2 ≤ x →
    ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p ≤ logLog x + E₂ := by
  obtain ⟨E, hE0, hE⟩ := mertens_second
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / 2 + |Real.log (Real.log 2)| + E / Real.log 2, by positivity, fun x hx => ?_⟩
  rw [← sum_primesIoc_add _ (show (1 : ℝ) ≤ 2 by norm_num) hx]
  have h12 : primesIoc 1 2 = {2} := by
    ext p
    rw [mem_primesIoc, mem_singleton]
    constructor
    · rintro ⟨hp, h1, h2⟩
      have := hp.two_le
      have : p ≤ 2 := by exact_mod_cast h2
      omega
    · rintro rfl; norm_num
  rw [h12, sum_singleton, show ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num]
  have hm := hE 2 x le_rfl hx
  rw [abs_le] at hm
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.log_div hlx.ne' hl2.ne'] at hm
  have := le_abs_self (-Real.log (Real.log 2))
  rw [abs_neg] at this
  unfold logLog
  linarith [hm.2]
theorem slotMean_le {x: ℝ} (hx: 1 < x) {k: ℕ} (u v: Fin (k + 1) → ℝ)
    {B : (Fin k → ℕ) → ℝ} (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) (hu : ∀ i, 0 < u i)
    (hv : ∑ i, v i ≤ 1) :
    slotMean x u v B ≤ (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) := by
  set S : Fin (k + 1) → Finset ℕ := fun i =>
    (Finset.Iic ⌊x ^ v i⌋₊).filter fun q : ℕ => q.Prime ∧ x ^ u i < q with hS
  have h1 : slotMean x u v B ≤ ∏ i, ∑ q ∈ S i, (1 : ℝ) / q := by
    rw [prod_univ_sum]
    unfold slotMean slotTuples
    refine (sum_le_sum fun Q _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun Q _ _ => prod_nonneg fun _ _ => by positivity)
    rw [prod_div_distrib, prod_const_one]
    exact div_le_div_of_nonneg_right (hB _).2 (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  refine h1.trans ?_
  by_cases hne : ∀ i, (S i).Nonempty
  ·
    have hvpos : ∀ i, 0 ≤ v i := by
      intro i
      obtain ⟨q, hq⟩ := hne i
      obtain ⟨hqI, -, hqu⟩ := mem_filter.1 hq
      have hqv : (q : ℝ) ≤ x ^ v i :=
        (Nat.le_floor_iff (by positivity)).1 (mem_Iic.1 hqI)
      have := lt_of_lt_of_le hqu hqv
      have := (Real.rpow_lt_rpow_left_iff hx).1 this
      linarith [hu i]
    have hv1 : ∀ i, v i ≤ 1 := fun i =>
      (single_le_sum (fun j _ => hvpos j) (mem_univ i)).trans hv
    rw [show (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) =
        ∏ _i : Fin (k + 1), ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p by
      rw [prod_const, card_univ, Fintype.card_fin]]
    refine Finset.prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun i _ => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity
    obtain ⟨hqI, hqp, -⟩ := mem_filter.1 hq
    have hqv : (q : ℝ) ≤ x ^ v i := (Nat.le_floor_iff (by positivity)).1 (mem_Iic.1 hqI)
    have hxv : x ^ v i ≤ x := by
      calc x ^ v i ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (hv1 i)
        _ = x := Real.rpow_one x
    exact mem_primesIoc_one.2 ⟨hqp, hqv.trans hxv⟩
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    rw [prod_eq_zero (mem_univ i) (by rw [hi, sum_empty])]
    exact pow_nonneg (sum_nonneg fun _ _ => by positivity) _
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
def clusterSets (K N' : ℕ): Finset (Fin K → Finset ℕ) :=
  Fintype.piFinset fun _ => (range N').powerset.erase ∅
theorem mem_clusterSets {K N' : ℕ} {S: Fin K → Finset ℕ} :
    S ∈ clusterSets K N' ↔ ∀ c, (S c).Nonempty ∧ S c ⊆ range N' := by
  simp only [clusterSets, Fintype.mem_piFinset, mem_erase, mem_powerset,
    Finset.nonempty_iff_ne_empty]
noncomputable def distIndex {K : ℕ} (S : Fin K → Finset ℕ) (c : Fin K) : ℕ :=
  if h : (S c).Nonempty then (S c).min' h else 0
noncomputable def distExponent (K : ℕ) (x : ℝ) (S : Fin K → Finset ℕ) (c : Fin K) : ℝ :=
  inertExponent K x c (distIndex S c)
noncomputable def monoCoeff (cw : ℝ) {K : ℕ} (S : Fin K → Finset ℕ) : ℝ :=
  ∏ c, -(-cw) ^ (S c).card
noncomputable def monoRest (q cw : ℝ) (K : ℕ) (x : ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) (S : Fin K → Finset ℕ) (h : ℕ) : ℝ :=
  monoCoeff cw S *
    (∏ c, ∏ i ∈ (S c).erase (distIndex S c), bandWeight q x (inertExponent K x c i) h) *
      (slotCount x u v B h - slotMean x u v B)
theorem distIndex_mem {K: ℕ} {S: Fin K → Finset ℕ} {c: Fin K} (h: (S c).Nonempty) :
    distIndex S c ∈ S c := by
  simp only [distIndex, h, ↓reduceDIte]
  exact min'_mem _ _
theorem one_sub_prod_one_sub (s: Finset ℕ) (y: ℕ → ℝ) :
    1 - ∏ i ∈ s, (1 - y i) = ∑ t ∈ s.powerset.erase ∅, -∏ i ∈ t, (-y i) := by
  have h := prod_one_add (f := fun i => -y i) s
  simp only [← sub_eq_add_neg] at h
  rw [h, ← add_sum_erase _ _ (empty_mem_powerset s), prod_empty, sum_neg_distrib]
  ring
theorem endpoint_eq_sum (q cw: ℝ) (hq: q ≠ 0) (K: ℕ) (CN x: ℝ) {k: ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) (h : ℕ) :
    endpoint q cw K CN x u v B h =
      ∑ S ∈ clusterSets K (inertPerCluster K CN x),
        markedWeight Finset.univ q (fun c => band x (distExponent K x S c)) h *
          monoRest q cw K x u v B S h := by
  set N' := inertPerCluster K CN x
  set w : ℕ → ℕ → ℝ := fun c i => bandWeight q x (inertExponent K x c i) h with hw
  have hP : inertPoly q cw K CN x h = ∏ c : Fin K, ∑ t ∈ (range N').powerset.erase ∅,
      -(-cw) ^ t.card * ∏ i ∈ t, w c i := by
    unfold inertPoly
    rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun c _ => ?_
    rw [one_sub_prod_one_sub]
    refine sum_congr rfl fun t _ => ?_
    rw [show (fun i => -(cw * bandWeight q x (inertExponent K x c i) h)) =
      fun i => -cw * w c i from funext fun i => by simp [hw]]
    rw [prod_mul_distrib, prod_const]
    ring
  unfold endpoint
  rw [hP, prod_univ_sum, sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hne := fun c => ((mem_clusterSets.1 hS) c).1
  have hsplit : ∀ c, ∏ i ∈ S c, w c i = w c (distIndex S c) *
      ∏ i ∈ (S c).erase (distIndex S c), w c i := fun c =>
    (mul_prod_erase _ _ (distIndex_mem (hne c))).symm
  have hprod : (∏ c : Fin K, -(-cw) ^ (S c).card * ∏ i ∈ S c, w c i) =
      (∏ c, -(-cw) ^ (S c).card) * ((∏ c : Fin K, w c (distIndex S c)) *
        ∏ c : Fin K, ∏ i ∈ (S c).erase (distIndex S c), w c i) := by
    rw [prod_mul_distrib, ← prod_mul_distrib (f := fun c : Fin K => w c (distIndex S c))]
    congr 1
    exact prod_congr rfl fun c _ => hsplit c
  rw [hprod, markedWeight_eq_prod hq]
  unfold monoRest monoCoeff distExponent
  simp only [hw]
  ring
theorem card_clusterSets_le (K N' : ℕ): ((clusterSets K N').card: ℝ) ≤ 2 ^ (K * N') := by
  unfold clusterSets
  rw [Fintype.card_piFinset_const, card_erase_of_mem (empty_mem_powerset _), card_powerset,
    card_range]
  push_cast
  rw [pow_mul']
  gcongr
  exact_mod_cast Nat.sub_le _ _
theorem abs_monoRest_le {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 ≤ cw) (hcw₁: cw ≤ 1)
    {K N' : ℕ} {x : ℝ} {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ)
    {S : Fin K → Finset ℕ} (hS : S ∈ clusterSets K N')
    (hV : ∀ (c : Fin K) i, i < N' → 1 / 2 ≤ harmonicMass (band x (inertExponent K x c i)))
    (h : ℕ) :
    |monoRest q cw K x u v B S h| ≤
      (2 / (1 - q)) ^ (K * N') * |slotCount x u v B h - slotMean x u v B| := by
  have hC1 : (1 : ℝ) ≤ 2 / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hcoeff : |monoCoeff cw S| ≤ 1 := by
    unfold monoCoeff
    rw [abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
    rw [abs_neg, abs_pow, abs_neg, abs_of_nonneg hcw]
    exact pow_le_one₀ hcw hcw₁
  have hw : ∀ (c : Fin K) i, i < N' → 0 ≤ bandWeight q x (inertExponent K x c i) h ∧
      bandWeight q x (inertExponent K x c i) h ≤ 2 / (1 - q) := by
    intro c i hi
    refine ⟨bandWeight_nonneg hq _ _ _,
      (bandWeight_le hq hq₁ _ _ _ (by linarith [hV c i hi])).trans ?_⟩
    rw [div_le_div_iff₀ (by nlinarith [hV c i hi]) (by linarith)]
    nlinarith [hV c i hi]
  have hrest0 : 0 ≤ ∏ c, ∏ i ∈ (S c).erase (distIndex S c),
      bandWeight q x (inertExponent K x c i) h :=
    prod_nonneg fun c _ => prod_nonneg fun i _ => bandWeight_nonneg hq _ _ _
  have hrest : ∏ c, ∏ i ∈ (S c).erase (distIndex S c),
      bandWeight q x (inertExponent K x c i) h ≤ (2 / (1 - q)) ^ (K * N') := by
    rw [show (2 / (1 - q)) ^ (K * N') = ∏ _c : Fin K, (2 / (1 - q)) ^ N' by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
    refine prod_le_prod₀ (fun c _ => prod_nonneg fun i _ => bandWeight_nonneg hq _ _ _)
      fun c _ => ?_
    have hsub := ((mem_clusterSets.1 hS) c).2
    calc ∏ i ∈ (S c).erase (distIndex S c), bandWeight q x (inertExponent K x c i) h
        ≤ ∏ _i ∈ (S c).erase (distIndex S c), 2 / (1 - q) :=
          prod_le_prod₀ (fun i _ => bandWeight_nonneg hq _ _ _) fun i hi =>
            (hw c i (mem_range.1 (hsub (mem_of_mem_erase hi)))).2
      _ = (2 / (1 - q)) ^ ((S c).erase (distIndex S c)).card := prod_const _
      _ ≤ (2 / (1 - q)) ^ N' := by
          refine pow_le_pow_right₀ hC1 ?_
          calc ((S c).erase (distIndex S c)).card ≤ (S c).card := card_erase_le
            _ ≤ (range N').card := card_le_card hsub
            _ = N' := card_range N'
  unfold monoRest
  rw [abs_mul, abs_mul, abs_of_nonneg hrest0]
  have h1 := mul_le_mul hcoeff hrest hrest0 zero_le_one
  rw [one_mul] at h1
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
theorem monoRest_prime_mul {q cw: ℝ} {K N' : ℕ} {x: ℝ} {k: ℕ} (u v: Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) {S : Fin K → Finset ℕ} (hS : S ∈ clusterSets K N')
    (hdisj : ∀ (c c' : Fin K) (i i' : ℕ), i < N' → i' < N' → (c ≠ c' ∨ i ≠ i') →
      Disjoint (band x (inertExponent K x c i)) (band x (inertExponent K x c' i')))
    (c₀ : Fin K) {p : ℕ} (hp : p ∈ band x (distExponent K x S c₀))
    (hpu : ∀ i, (p : ℝ) ≤ x ^ u i) (h : ℕ) :
    monoRest q cw K x u v B S (p * h) = monoRest q cw K x u v B S h := by
  unfold monoRest
  rw [slotCount_prime_mul u v B (band_prime hp) hpu]
  congr 2
  refine prod_congr rfl fun c _ => prod_congr rfl fun i hi => ?_
  have hsub := ((mem_clusterSets.1 hS) c).2
  have hsub₀ := ((mem_clusterSets.1 hS) c₀).2
  have hi' : i < N' := mem_range.1 (hsub (mem_of_mem_erase hi))
  have hd₀ : distIndex S c₀ < N' :=
    mem_range.1 (hsub₀ (distIndex_mem ((mem_clusterSets.1 hS) c₀).1))
  refine bandWeight_prime_mul (hdisj c c₀ i (distIndex S c₀) hi' hd₀ ?_) hp h
  by_cases hc : c = c₀
  · subst hc; exact Or.inr (ne_of_mem_erase hi)
  · exact Or.inl hc
section Layout
variable {K: ℕ} {x: ℝ}
theorem inertExponent_mem (hK: 1 ≤ K) {N' : ℕ} (hT: 0 < logLog x)
    (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x) {c i : ℕ} (hc : c < K)
    (hi : i < N') :
    11 / 100 ≤ inertExponent K x c i ∧ inertExponent K x c i ≤ 19 / 100 := by
  unfold inertExponent
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hc' : (c : ℝ) + 1 ≤ K := by exact_mod_cast hc
  have hi' : (i : ℝ) ≤ N' := by exact_mod_cast hi.le
  have h1 : (i : ℝ) * (2 / logLog x) ≤ 4 / 100 / K := by
    rw [mul_div_assoc', div_le_div_iff₀ hT (by linarith)]
    nlinarith
  have h2 : (c : ℝ) * (8 / 100 / K) ≤ 8 / 100 - 8 / 100 / K := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
    nlinarith
  have h3 : 0 ≤ (c : ℝ) * (8 / 100 / K) := by positivity
  have h4 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
  have h5 : 4 / 100 / (K : ℝ) ≤ 8 / 100 / K :=
    div_le_div_of_nonneg_right (by norm_num) (by linarith)
  have h6 : 0 ≤ 4 / 100 / (K : ℝ) := by positivity
  constructor <;> linarith
theorem inertExponent_sep (hK: 1 ≤ K) {N' : ℕ} (hT: 0 < logLog x)
    (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x) {c c' i i' : ℕ} (hi : i < N')
    (hi' : i' < N') (hne : c ≠ c' ∨ i ≠ i') :
    inertExponent K x c i + 1 / logLog x ≤ inertExponent K x c' i' ∨
      inertExponent K x c' i' + 1 / logLog x ≤ inertExponent K x c i := by
  unfold inertExponent
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hiN : (i : ℝ) ≤ N' := by exact_mod_cast hi.le
  have hiN' : (i' : ℝ) ≤ N' := by exact_mod_cast hi'.le
  have hgap : 2 * (N' : ℝ) / logLog x + 1 / logLog x ≤ 8 / 100 / K := by
    rw [← add_div, div_le_div_iff₀ hT (by linarith)]
    nlinarith
  rcases eq_or_ne c c' with hcc | hcc
  · subst hcc
    have hii : i ≠ i' := hne.resolve_left (fun h => h rfl)
    rcases lt_or_gt_of_ne hii with h | h
    · left
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
      have : (i : ℝ) * (2 / logLog x) + 1 / logLog x ≤ i' * (2 / logLog x) := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hT]
        linarith
      linarith
    · right
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast h
      have : (i' : ℝ) * (2 / logLog x) + 1 / logLog x ≤ i * (2 / logLog x) := by
        rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hT]
        linarith
      linarith
  · have hiT : (i : ℝ) * (2 / logLog x) ≤ 2 * N' / logLog x := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hT.le
    have hiT' : (i' : ℝ) * (2 / logLog x) ≤ 2 * N' / logLog x := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hT.le
    have hi0 : 0 ≤ (i : ℝ) * (2 / logLog x) := by positivity
    have hi0' : 0 ≤ (i' : ℝ) * (2 / logLog x) := by positivity
    rcases lt_or_gt_of_ne hcc with h | h
    · left
      have hcc' : (c : ℝ) + 1 ≤ c' := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right hcc' (show (0 : ℝ) ≤ 8 / 100 / K by positivity)
      linarith
    · right
      have hcc' : (c' : ℝ) + 1 ≤ c := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right hcc' (show (0 : ℝ) ≤ 8 / 100 / K by positivity)
      linarith
theorem distExponent_gap (hK: 1 ≤ K) {N' : ℕ} (hT: 0 < logLog x)
    (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x) {S : Fin K → Finset ℕ}
    (hS : S ∈ clusterSets K N') {c c' : Fin K} (h : c < c') :
    distExponent K x S c + 4 / 100 / K ≤ distExponent K x S c' := by
  unfold distExponent inertExponent
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hd : ∀ c, distIndex S c < N' := fun c =>
    mem_range.1 (((mem_clusterSets.1 hS) c).2 (distIndex_mem ((mem_clusterSets.1 hS) c).1))
  have hiT : (distIndex S c : ℝ) * (2 / logLog x) ≤ 4 / 100 / K := by
    have : (distIndex S c : ℝ) ≤ N' := by exact_mod_cast (hd c).le
    rw [mul_div_assoc', div_le_div_iff₀ hT (by linarith)]
    nlinarith
  have hi0 : 0 ≤ (distIndex S c' : ℝ) * (2 / logLog x) := by positivity
  have hcc : ((c : ℕ) : ℝ) + 1 ≤ ((c' : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
  have := mul_le_mul_of_nonneg_right hcc (show (0 : ℝ) ≤ 8 / 100 / K by positivity)
  rw [add_mul, one_mul] at this
  have h7 : 8 / 100 / (K : ℝ) = 2 * (4 / 100 / K) := by ring
  linarith
end Layout
noncomputable def clampOne (y : ℝ) : ℝ := max (-1) (min 1 y)
theorem abs_clampOne_le (y: ℝ): |clampOne y| ≤ 1 := by
  unfold clampOne
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)
theorem clampOne_of_abs_le {y: ℝ} (h: |y| ≤ 1): clampOne y = y := by
  unfold clampOne
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]
theorem band_le {x a: ℝ} {p: ℕ} (hp: p ∈ band x a) :
    (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) := by
  unfold band at hp
  exact (Nat.le_floor_iff (by positivity)).1 (mem_Icc.1 (mem_filter.1 hp).1).2
theorem layout_disjoint {K: ℕ} (hK: 1 ≤ K) {N' : ℕ} {x: ℝ} (hL: 1 < Real.log x)
    (hT : 0 < logLog x) (hlay : 2 * ((N' : ℝ) + 1) * K ≤ 4 / 100 * logLog x) :
    ∀ (c c' : Fin K) (i i' : ℕ), i < N' → i' < N' → (c ≠ c' ∨ i ≠ i') →
      Disjoint (band x (inertExponent K x c i)) (band x (inertExponent K x c' i')) := by
  intro c c' i i' hi hi' hne
  have hne' : (c : ℕ) ≠ c' ∨ i ≠ i' := by
    rcases hne with h | h
    · exact Or.inl fun h' => h (Fin.ext h')
    · exact Or.inr h
  rcases inertExponent_sep hK hT hlay hi hi' hne' with h | h
  · exact band_disjoint hL h
  · exact (band_disjoint hL h).symm
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
theorem sum_Icc_ite_Ioc_real {mu δ: ℝ} (hmu: 0 ≤ mu) (hδ: δ ≤ 1) (f: ℕ → ℝ) :
    ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊, (if n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ then f n else 0) =
      ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊, f n := by
  have hsub : Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ ⊆ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
    have : mu < n := (Nat.floor_lt hmu).1 h1
    exact mem_Icc.2 ⟨Nat.ceil_le.2 this.le, h2.trans (Nat.floor_le_floor (by nlinarith))⟩
  rw [← sum_subset hsub fun n _ hn => by simp only [hn, ↓reduceIte]]
  exact sum_congr rfl fun n hn => by simp only [hn, ↓reduceIte]
structure EndpointData (q cw : ℝ) (K : ℕ) (CN x : ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (B : (Fin k → ℕ) → ℝ) (𝒩 : ℝ) : Prop where
  one_le_K : 1 ≤ K
  q_pos : 0 < q
  log_gt : 1 < Real.log x
  logLog_pos : 0 < logLog x
  layout : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * logLog x
  small : ∀ a : ℝ, a ≤ 19 / 100 → ∀ p ∈ band x a, ∀ i, (p : ℝ) ≤ x ^ u i
  norm_pos : 0 < 𝒩
  rest_le : ∀ S ∈ clusterSets K (inertPerCluster K CN x), ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 →
    |monoRest q cw K x u v B S h| ≤ 𝒩
theorem abs_box_main_le {q cw: ℝ} {K: ℕ} {CN c Ch Cj κ C₂ x 𝒩: ℝ} {k: ℕ}
    {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    {lam mu δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hlam : x ^ presieveExponent c Ch x ≤ lam) (hmu : x ^ presieveExponent c Ch x ≤ mu)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (h1 : x / κ ≤ lam * mu) (h2 : lam * mu ≤ κ * x)
    (hsq : 4 * (lam * mu) ≤ x ^ 2) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : (j : ℝ) ≤ Cj * logLogLog x + 1) (βc : ℕ → ℝ)
    (hβc : ∀ n, βc n ≠ 0 → (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
      0 ≤ βc n ∧ βc n ≤ Real.log x ^ (3 : ℝ)) :
    |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x (presieveExponent c Ch x) j m *
          βc n| ≤
      (clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
        (C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ)) := by
  set γ := presieveExponent c Ch x
  set N' := inertPerCluster K CN x
  set 𝒮 := clusterSets K N'
  have hlam0 : 1 ≤ lam := hxγ.trans hlam
  have hmu0 : 1 ≤ mu := hxγ.trans hmu
  set βb : ℕ → ℝ := fun n => if n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ then βc n else 0 with hβb
  have hn_range : ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∀ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
      1 ≤ m * n - 1 ∧ ((m * n - 1 : ℕ) : ℝ) ≤ x ^ 2 := by
    intro m hm n hn
    obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
    obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
    have hlm : lam < m := (Nat.floor_lt (by linarith)).1 hm1
    have hm2' : (m : ℝ) ≤ lam * (1 + δ) := (Nat.le_floor_iff' (by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this.ne')).1 hm2
    have hmun : mu ≤ n := Nat.ceil_le.1 hn1
    have hn2' : (n : ℝ) ≤ 2 * mu := (Nat.le_floor_iff (by linarith)).1 hn2
    have hm2 : 2 ≤ m := by
      have : (1 : ℝ) < m := by linarith
      exact_mod_cast this
    have hn1' : 1 ≤ n := by
      have : (1 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hm2n' : 2 ≤ m * n := le_trans hm2 (Nat.le_mul_of_pos_right m hn1')
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hmn : (m : ℝ) * n ≤ lam * (1 + δ) * (2 * mu) :=
      mul_le_mul hm2' hn2' (by linarith) (by nlinarith)
    have h4 : lam * (1 + δ) * (2 * mu) ≤ 4 * (lam * mu) := by
      have : lam * (1 + δ) * (2 * mu) = 2 * (1 + δ) * (lam * mu) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
    linarith
  have hmono : ∀ S ∈ 𝒮, |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
      primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
        markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1)| ≤
      C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ) := by
    intro S hS
    have hd : ∀ c, distIndex S c < N' := fun c =>
      mem_range.1 (((mem_clusterSets.1 hS) c).2 (distIndex_mem ((mem_clusterSets.1 hS) c).1))
    have hwin : ∀ i, 11 / 100 ≤ distExponent K x S i ∧ distExponent K x S i ≤ 19 / 100 :=
      fun i => inertExponent_mem hE.one_le_K hE.logLog_pos hE.layout i.isLt (hd i)
    have hgap : ∀ i i' : Fin K, i < i' →
        distExponent K x S i + 4 / 100 / K ≤ distExponent K x S i' := fun i i' h =>
      distExponent_gap hE.one_le_K hE.logLog_pos hE.layout hS h
    have hdisj := layout_disjoint (N' := N') hE.one_le_K hE.log_gt hE.logLog_pos hE.layout
    have hF : ∀ h, ‖((clampOne (monoRest q cw K x u v B S h / 𝒩) : ℝ) : ℂ)‖ ≤ 1 := fun h => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_clampOne_le _
    have hFinv : ∀ i h, ∀ p ∈ band x (distExponent K x S i),
        ((clampOne (monoRest q cw K x u v B S (p * h) / 𝒩) : ℝ) : ℂ) =
          ((clampOne (monoRest q cw K x u v B S h / 𝒩) : ℝ) : ℂ) := by
      intro i h p hp
      rw [monoRest_prime_mul u v B hS hdisj i hp (hE.small _ (hwin i).2 p hp) h]
    have hβ : ∀ n, (βb n : ℂ) ≠ 0 → mu < n ∧ (n : ℝ) ≤ 2 * mu ∧
        (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
        ‖(βb n : ℂ)‖ ≤ Real.log x ^ (3 : ℝ) := by
      intro n hn
      have hnI : n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊ := by
        by_contra h
        exact hn (by simp only [hβb, h, ↓reduceIte, Complex.ofReal_zero])
      have hβn : βb n = βc n := by simp only [hβb, hnI, ↓reduceIte]
      rw [hβn] at hn ⊢
      have hne : βc n ≠ 0 := fun h => hn (by rw [h, Complex.ofReal_zero])
      obtain ⟨hpf, h0, h3⟩ := hβc n hne
      obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hnI
      have hn2' : (n : ℝ) ≤ mu * (1 + δ) := (Nat.le_floor_iff' (by omega)).1 hn2
      refine ⟨(Nat.floor_lt (by linarith)).1 hn1, by nlinarith, hpf, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h3
    have hb := hbox (distExponent K x S) (fun h => (clampOne (monoRest q cw K x u v B S h / 𝒩) : ℂ))
      lam mu lam (lam * (1 + δ)) j (fun n => (βb n : ℂ)) hwin hgap hF hFinv hlam hmu h1 h2
      le_rfl (by nlinarith) hj1 hj2 hβ
    calc _ = ‖((∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
            primeProxyDiff x γ j m * βb n *
              clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
              markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1) :
                ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by
          push_cast
          exact hb
  have hexp : ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βc n =
      ∑ S ∈ 𝒮, 𝒩 * ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        primeProxyDiff x γ j m * βb n * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
          markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1) := by
    have hrow : ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊,
        ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
          endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βc n =
        ∑ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
          endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βb n := by
      intro m _
      rw [← sum_Icc_ite_Ioc_real (by linarith) hδ1]
      refine sum_congr rfl fun n _ => ?_
      simp only [hβb]
      split_ifs <;> simp
    rw [sum_congr rfl hrow]
    have hpt : ∀ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∀ n ∈ Icc ⌈mu⌉₊ ⌊2 * mu⌋₊,
        endpoint q cw K CN x u v B (m * n - 1) * primeProxyDiff x γ j m * βb n =
          ∑ S ∈ 𝒮, 𝒩 * (primeProxyDiff x γ j m * βb n *
            clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) *
            markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) (m * n - 1)) := by
      intro m hm n hn
      obtain ⟨hh1, hh2⟩ := hn_range m hm n hn
      rw [endpoint_eq_sum q cw hE.q_pos.ne' K CN x u v B, sum_mul, sum_mul]
      refine sum_congr rfl fun S hS => ?_
      have hR := hE.rest_le S hS _ hh1 hh2
      have hcl : 𝒩 * clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) =
          monoRest q cw K x u v B S (m * n - 1) := by
        rw [clampOne_of_abs_le (by rw [abs_div, abs_of_pos hE.norm_pos]; exact
          (div_le_one hE.norm_pos).2 hR)]
        field_simp [hE.norm_pos.ne']
      generalize clampOne (monoRest q cw K x u v B S (m * n - 1) / 𝒩) = C at hcl ⊢
      rw [← hcl]
      unfold distExponent
      ring
    rw [sum_congr rfl fun m hm => sum_congr rfl fun n hn => hpt m hm n hn]
    simp only [mul_sum]
    rw [sum_congr rfl fun m _ => sum_comm, sum_comm]
  rw [hexp]
  calc |∑ S ∈ 𝒮, 𝒩 * _| ≤ ∑ S ∈ 𝒮, |𝒩 * _| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ 𝒮, 𝒩 * (C₂ * (lam * mu) * Real.log x ^ (-12 : ℝ)) := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul, abs_of_pos hE.norm_pos]
        exact mul_le_mul_of_nonneg_left (hmono S hS) hE.norm_pos.le
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
theorem abs_sub_le_of_isCutoff {κ CΦ x: ℝ} {M: ℕ → ℝ} {Φ: ℝ → ℝ}
    (hΦ : IsCutoff κ CΦ M x Φ) (a b : ℝ) :
    |Φ a - Φ b| ≤ M 1 * logLog x ^ (CΦ * 1) * |a - b| := by
  obtain ⟨hsmooth, -, -, hder⟩ := hΦ
  have hdiff : Differentiable ℝ Φ := hsmooth.differentiable (by simp)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := Φ)
    (fun y _ => hdiff y) (fun y _ => by
      have := hder 1 y
      rwa [iteratedDeriv_one, ← Real.norm_eq_abs] at this) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h
theorem cutoff_deriv_bound_nonneg {κ CΦ x: ℝ} {M: ℕ → ℝ} {Φ: ℝ → ℝ}
    (hΦ : IsCutoff κ CΦ M x Φ) (r : ℕ) : 0 ≤ M r * logLog x ^ (CΦ * r) :=
  (abs_nonneg _).trans (hΦ.2.2.2 r 0)
theorem abs_cutoff_freeze_le {κ CΦ x: ℝ} {M: ℕ → ℝ} {Φ: ℝ → ℝ} (hΦ: IsCutoff κ CΦ M x Φ)
    (hx : 0 < x) (hκ : 1 < κ) {lam mu δ : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {m n : ℕ} (hm1 : lam < m) (hm2 : (m : ℝ) ≤ lam * (1 + δ)) (hn1 : mu < n)
    (hn2 : (n : ℝ) ≤ mu * (1 + δ)) :
    |Φ ((((m * n : ℕ) : ℝ) - 1) / x) - Φ (lam * mu / x)| ≤
      (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
        M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) := by
  have hsupp := hΦ.2.2.1
  have hmn1 : lam * mu < (m : ℝ) * n := mul_lt_mul'' hm1 hn1 hlam hmu
  have hmn2 : (m : ℝ) * n ≤ lam * mu * (1 + δ) ^ 2 := by
    calc (m : ℝ) * n ≤ lam * (1 + δ) * (mu * (1 + δ)) :=
          mul_le_mul hm2 hn2 (by positivity) (by positivity)
      _ = lam * mu * (1 + δ) ^ 2 := by ring
  by_cases hz : Φ ((((m * n : ℕ) : ℝ) - 1) / x) = 0 ∧ Φ (lam * mu / x) = 0
  · rw [hz.1, hz.2, sub_zero, abs_zero]
    have h1 := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h1
    split_ifs
    · have : 0 ≤ (3 * δ * (κ * x + 1) + 1) / x := by
        have : 0 ≤ κ * x := by positivity
        positivity
      positivity
    · exact le_rfl
  ·
    have hlm : lam * mu ≤ κ * x + 1 := by
      rcases not_and_or.1 hz with h | h
      · have := (hsupp _ h).2
        rw [div_le_iff₀ hx] at this
        push_cast at this
        linarith
      · have := (hsupp _ h).2
        rw [div_le_iff₀ hx] at this
        linarith
    have hX : (m : ℝ) * n ≤ 4 * (κ * x + 1) := by
      have : (1 + δ) ^ 2 ≤ 4 := by nlinarith
      calc (m : ℝ) * n ≤ lam * mu * (1 + δ) ^ 2 := hmn2
        _ ≤ (κ * x + 1) * 4 := mul_le_mul hlm this (by positivity) (by positivity)
        _ = 4 * (κ * x + 1) := by ring
    simp only [hX, ↓reduceIte]
    refine (abs_sub_le_of_isCutoff hΦ _ _).trans ?_
    have h1 := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at h1
    refine mul_le_mul_of_nonneg_left ?_ h1
    rw [← sub_div, abs_div, abs_of_pos hx]
    refine div_le_div_of_nonneg_right ?_ hx.le
    push_cast
    rw [abs_le]
    have h3 : (m : ℝ) * n - lam * mu ≤ 3 * δ * (lam * mu) := by
      have : lam * mu * (1 + δ) ^ 2 - lam * mu ≤ 3 * δ * (lam * mu) := by
        have : 0 ≤ lam * mu := by positivity
        nlinarith
      linarith
    have h4 : 3 * δ * (lam * mu) ≤ 3 * δ * (κ * x + 1) :=
      mul_le_mul_of_nonneg_left hlm (by positivity)
    constructor <;> linarith
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
section Weights
variable {x γ: ℝ} {j: ℕ}
structure FactorWeight (x γ : ℝ) (j : ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ m, 0 ≤ w m
  le_one : ∀ m, w m ≤ 1
  le_damped : ∀ m, 1 ≤ m → w m ≤ dampedWeight x j m
  support : ∀ m, w m ≠ 0 →
    x ^ γ < m ∧ ∀ p ∈ m.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p
theorem factorWeight_prime (hL: 1 ≤ Real.log x)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
    (hYγ : proxyCutoff x ≤ x ^ γ)
    (hexpγ : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ) :
    FactorWeight x γ j (primeWeight x γ) where
  nonneg := primeWeight_nonneg x γ
  le_one := primeWeight_le_one x γ
  le_damped m _ := primeWeight_le_dampedWeight hL hYP hYγ m
  support m h := by
    unfold primeWeight at h
    split_ifs at h with hm
    · refine ⟨hm.2, fun p hp => ?_⟩
      rw [Nat.Prime.primeFactors hm.1, mem_singleton] at hp
      subst hp
      exact hexpγ.trans hm.2.le
    · exact absurd rfl h
theorem factorWeight_unstripped (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ) (hj: 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hexpY : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x) :
    FactorWeight x γ j (unstrippedProxy x γ j) where
  nonneg m := (unstrippedProxy_le_one hx hL hγ hj hY m).1
  le_one m := (unstrippedProxy_le_one hx hL hγ hj hY m).2
  le_damped m _ := unstrippedProxy_le_dampedWeight hx hL hγ hj hY m
  support m h := by
    unfold unstrippedProxy at h
    split_ifs at h with hxm
    · refine ⟨hxm, fun p hp => ?_⟩
      have hg : dampedWeight x j m ≠ 0 := fun h0 => h (by rw [h0, zero_div])
      by_cases hpP : p ∈ candidatePrimes x
      · exact (mem_candidatePrimes hL hpP).2.1
      · unfold dampedWeight at hg
        split_ifs at hg with hrough
        · have hpm : p ∈ (candidateStrip x m).primeFactors := by
            rw [candidateStrip, primeFactors_stripPrimes, mem_filter]
            exact ⟨hp, hpP⟩
          exact hexpY.trans (hrough p hpm).le
        · exact absurd rfl hg
    · exact absurd rfl h
theorem tupleWeight_support {r: ℕ} (hr: 1 ≤ r) {V: Fin r → ℕ → ℝ}
    (hV : ∀ k, FactorWeight x γ j (V k)) {N n : ℕ}
    (h : tupleWeight (Icc 1 N) V n ≠ 0) :
    x ^ γ < n ∧ ∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p := by
  obtain ⟨m, hmS, hprod, hne⟩ := exists_of_tupleWeight_ne_zero _ h
  have hpos : ∀ k, 1 ≤ m k := fun k => (mem_Icc.1 (hmS k)).1
  have hk := (hV ⟨0, hr⟩).support _ (hne ⟨0, hr⟩)
  refine ⟨?_, fun p hp => ?_⟩
  · rw [← hprod]
    calc x ^ γ < m ⟨0, hr⟩ := hk.1
      _ ≤ ((∏ k, m k : ℕ) : ℝ) := by
          exact_mod_cast Finset.single_le_prod (fun k _ => hpos k) (mem_univ _)
  · rw [← hprod] at hp
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
    obtain ⟨k, -, hpk⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hpd
    have hk0 : m k ≠ 0 := by have := hpos k; omega
    exact ((hV k).support _ (hne k)).2 p (Nat.mem_primeFactors.2 ⟨hpp, hpk, hk0⟩)
end Weights
noncomputable def cutPsi (Φ : ℝ → ℝ) (E : ℕ → ℝ) (x : ℝ) (h : ℕ) : ℝ :=
  Φ (((h : ℝ) - 1) / x) * E (h - 1)
section Psi
variable {κ CΦ x: ℝ} {M: ℕ → ℝ} {Φ: ℝ → ℝ} {E: ℕ → ℝ}
theorem cutPsi_eq_zero (hΦ: IsCutoff κ CΦ M x Φ) (hx: 0 < x) (hκ: 0 < κ) {h: ℕ}
    (hh : ⌊κ * x + 1⌋₊ < h) : cutPsi Φ E x h = 0 := by
  unfold cutPsi
  by_contra hne
  have hΦ0 : Φ (((h : ℝ) - 1) / x) ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have h1 := (hΦ.2.2.1 _ hΦ0).2
  rw [div_le_iff₀ hx] at h1
  have h2 : κ * x + 1 < h := (Nat.floor_lt (by positivity)).1 hh
  linarith
theorem abs_cutPsi_le (hΦ: IsCutoff κ CΦ M x Φ) (hx: 0 < x) (hκ: 0 < κ)
    (hκx : κ * x ≤ x ^ 2) (hxκ : κ ≤ x) {SE : ℝ} (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 → |E h| ≤ SE) (h : ℕ) :
    |cutPsi Φ E x h| ≤ M 0 * SE := by
  unfold cutPsi
  have hM0 : ∀ y, |Φ y| ≤ M 0 := fun y => by
    have := hΦ.2.2.2 0 y
    simpa using this
  have hM00 : 0 ≤ M 0 := (abs_nonneg _).trans (hM0 0)
  by_cases hΦ0 : Φ (((h : ℝ) - 1) / x) = 0
  · rw [hΦ0, zero_mul, abs_zero]
    positivity
  obtain ⟨h1, h2⟩ := hΦ.2.2.1 _ hΦ0
  rw [le_div_iff₀ hx] at h1
  rw [div_le_iff₀ hx] at h2
  have hx1 : 1 ≤ κ⁻¹ * x := by
    rw [← div_eq_inv_mul, le_div_iff₀ hκ]; linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) - 1 := by linarith
  have hh : 2 ≤ h := by
    have : (2 : ℝ) ≤ h := by linarith
    exact_mod_cast this
  have hcast : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [abs_mul]
  refine mul_le_mul (hM0 _) (hSE _ (by omega) ?_) (abs_nonneg _) hM00
  rw [hcast]
  linarith
end Psi
theorem abs_box_term_le {q cw: ℝ} {K: ℕ} {CN c Ch Cj κ CΦ C₂ x 𝒩 SE: ℝ} {M: ℕ → ℝ}
    {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ) (hκ : 1 < κ) (hx : 1 < x)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2)
    (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 → |endpoint q cw K CN x u v B h| ≤ SE)
    {lam mu δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hlam : x ^ presieveExponent c Ch x ≤ lam)
    (hmu : x ^ presieveExponent c Ch x ≤ mu) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : (j : ℝ) ≤ Cj * logLogLog x + 1)
    (hα : ∀ m, |primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1) (β βc : ℕ → ℝ)
    (hβc : ∀ n, βc n ≠ 0 → (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
      0 ≤ βc n ∧ βc n ≤ Real.log x ^ (3 : ℝ))
    (hββ : ∀ n, 0 ≤ βc n ∧ βc n ≤ β n) :
    |∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (m * n) *
          primeProxyDiff x (presieveExponent c Ch x) j m * βc n| ≤
      M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
        (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ))) +
      ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
          M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n := by
  set γ := presieveExponent c Ch x
  set E := endpoint q cw K CN x u v B
  set α := primeProxyDiff x γ j
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hlam1 : 1 ≤ lam := hxγ.trans hlam
  have hmu1 : 1 ≤ mu := hxγ.trans hmu
  have hM0 : ∀ y, |Φ y| ≤ M 0 := fun y => by simpa using hΦ.2.2.2 0 y
  have hM00 : 0 ≤ M 0 := (abs_nonneg _).trans (hM0 0)
  have hLr : 0 ≤ Real.log x ^ (-12 : ℝ) := Real.rpow_nonneg (Real.log_pos hx).le _
  have hsplit : ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
      cutPsi Φ E x (m * n) * α m * βc n =
      Φ (lam * mu / x) * ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        E (m * n - 1) * α m * βc n +
      ∑ m ∈ Ioc ⌊lam⌋₊ ⌊lam * (1 + δ)⌋₊, ∑ n ∈ Ioc ⌊mu⌋₊ ⌊mu * (1 + δ)⌋₊,
        (Φ ((((m * n : ℕ) : ℝ) - 1) / x) - Φ (lam * mu / x)) * E (m * n - 1) * α m * βc n := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold cutPsi
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  ·
    rw [abs_mul]
    by_cases hz : Φ (lam * mu / x) = 0
    · rw [hz, abs_zero, zero_mul]
      have : (0 : ℝ) ≤ (clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
          (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hE.norm_pos.le)
          (mul_nonneg (mul_nonneg hC₂ (by positivity)) hLr)
      exact mul_nonneg hM00 this
    obtain ⟨h1, h2⟩ := hΦ.2.2.1 _ hz
    rw [le_div_iff₀ hx0] at h1
    rw [div_le_iff₀ hx0] at h2
    have h1' : x / κ ≤ lam * mu := by
      have : x / κ = κ⁻¹ * x := by ring
      rw [this]; exact h1
    have hsq' : 4 * (lam * mu) ≤ x ^ 2 := by linarith
    have hmain := abs_box_main_le hE hbox hδ0 hδ1 hlam hmu hxγ h1' h2 hsq' hj1 hj2 βc hβc
    refine mul_le_mul (hM0 _) (hmain.trans ?_) (abs_nonneg _) hM00
    have := hE.norm_pos
    gcongr
  ·
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    obtain ⟨hm1, hm2⟩ := mem_Ioc.1 hm
    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
    have hlm : lam < m := (Nat.floor_lt (by linarith)).1 hm1
    have hmn : mu < n := (Nat.floor_lt (by linarith)).1 hn1
    have hm2' : (m : ℝ) ≤ lam * (1 + δ) := (Nat.le_floor_iff' (by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this.ne')).1 hm2
    have hn2' : (n : ℝ) ≤ mu * (1 + δ) := (Nat.le_floor_iff' (by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this.ne')).1 hn2
    have hfr := abs_cutoff_freeze_le hΦ hx0 hκ (by linarith) (by linarith) hδ0 hδ1 hlm hm2' hmn
      hn2'
    have hβ0 := (hββ n).1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ0]
    split_ifs at hfr ⊢ with hX
    ·
      have hm2 : 2 ≤ m := by
        have : (1 : ℝ) < m := by linarith
        exact_mod_cast this
      have hn2 : 2 ≤ n := by
        have : (1 : ℝ) < n := by linarith
        exact_mod_cast this
      have hmn4 : 4 ≤ m * n := Nat.mul_le_mul hm2 hn2
      have hEb : |E (m * n - 1)| ≤ SE := by
        refine hSE _ (by omega) ?_
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) :=
        (abs_nonneg _).trans hfr
      calc |Φ ((((m * n : ℕ) : ℝ) - 1) / x) - Φ (lam * mu / x)| * |E (m * n - 1)| * |α m| *
            βc n ≤ (M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x)) * SE * 1 *
              β n := by
            gcongr
            · exact hα m
            · exact (hββ n).2
        _ = _ := by ring
    · have : |Φ ((((m * n : ℕ) : ℝ) - 1) / x) - Φ (lam * mu / x)| = 0 :=
        le_antisymm hfr (abs_nonneg _)
      rw [this]
      simp
theorem sum_cells_variation_le (A: ℕ) (lam: ℕ → ℝ) (hmono: ∀ a, lam a ≤ lam (a + 1))
    {τ SE X : ℝ} (hτ : 0 ≤ τ) (hSE : 0 ≤ SE) (hX : 0 ≤ X) (β : ℕ → ℝ)
    (hβ : ∀ n, 0 ≤ β n) :
    ∑ a ∈ range A, ∑ b ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
        ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n ≤
      τ * SE * X * ∑ n ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, β n / n := by
  have hswap : ∑ a ∈ range A, ∑ b ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
        ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n =
      ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, ∑ n ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊,
        (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n := by
    rw [← sum_cells_eq _ lam hmono A]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    exact sum_cells_eq _ lam hmono A
  rw [hswap, sum_comm, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hcount : ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, (if (m * n : ℝ) ≤ X then (1 : ℝ) else 0) ≤ X / n := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    have hsub : (Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊).filter (fun m : ℕ => (m * n : ℝ) ≤ X) ⊆
        Icc 1 ⌊X / n⌋₊ := by
      intro m hm
      obtain ⟨hmI, hmX⟩ := mem_filter.1 hm
      have hm1 : 1 ≤ m := by have := (mem_Ioc.1 hmI).1; omega
      refine mem_Icc.2 ⟨hm1, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hn0]; exact hmX
    calc (((Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊).filter (fun m : ℕ => (m * n : ℝ) ≤ X)).card : ℝ)
        ≤ (Icc 1 ⌊X / n⌋₊).card := by exact_mod_cast card_le_card hsub
      _ = ⌊X / n⌋₊ := by simp
      _ ≤ X / n := Nat.floor_le (by positivity)
  calc ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, (if (m * n : ℝ) ≤ X then τ else 0) * SE * β n
      = τ * SE * β n * ∑ m ∈ Ioc ⌊lam 0⌋₊ ⌊lam A⌋₊, (if (m * n : ℝ) ≤ X then (1 : ℝ) else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by split_ifs <;> ring
    _ ≤ τ * SE * β n * (X / n) := mul_le_mul_of_nonneg_left hcount (by
        have := hβ n; positivity)
    _ = τ * SE * X * (β n / n) := by ring
noncomputable def gridPt (x γ δ : ℝ) (a : ℕ) : ℝ := x ^ γ * (1 + δ) ^ a
theorem gridPt_succ (x γ δ: ℝ) (a: ℕ): gridPt x γ δ (a + 1) = gridPt x γ δ a * (1 + δ) := by
  unfold gridPt; ring
theorem gridPt_mono {x γ δ: ℝ} (hx: 0 ≤ x ^ γ) (hδ: 0 ≤ δ) (a: ℕ) :
    gridPt x γ δ a ≤ gridPt x γ δ (a + 1) := by
  rw [gridPt_succ]
  have : 0 ≤ gridPt x γ δ a := by unfold gridPt; positivity
  nlinarith
theorem abs_clipped_le {q cw: ℝ} {K: ℕ} {CN c Ch Cj κ CΦ C₂ x 𝒩 SE δ: ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ) (hκ : 1 < κ) (hx : 1 < x)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2)
    (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 → |endpoint q cw K CN x u v B h| ≤ SE)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {A : ℕ}
    (hA : (⌊κ * x + 1⌋₊ : ℝ) ≤ gridPt x (presieveExponent c Ch x) δ A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : (j : ℝ) ≤ Cj * logLogLog x + 1)
    (hα : ∀ m, |primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1)
    (hαs : ∀ m : ℕ, (m : ℝ) ≤ x ^ presieveExponent c Ch x →
      primeProxyDiff x (presieveExponent c Ch x) j m = 0)
    (β βc : ℕ → ℝ) (hβ0 : ∀ n, 0 ≤ β n)
    (hβc : ∀ n, βc n ≠ 0 → (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
      0 ≤ βc n ∧ βc n ≤ Real.log x ^ (3 : ℝ))
    (hββ : ∀ n, 0 ≤ βc n ∧ βc n ≤ β n)
    (hβs : ∀ n : ℕ, (n : ℝ) ≤ x ^ presieveExponent c Ch x → βc n = 0) :
    |∑ m₀ ∈ Icc 1 ⌊κ * x + 1⌋₊, ∑ n ∈ Icc 1 ⌊κ * x + 1⌋₊,
        cutPsi Φ (endpoint q cw K CN x u v B) x (m₀ * n) *
          primeProxyDiff x (presieveExponent c Ch x) j m₀ * βc n| ≤
      (A : ℝ) ^ 2 * (M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
          (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) +
        M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * SE *
          (4 * (κ * x + 1)) *
          ∑ n ∈ Ioc ⌊gridPt x (presieveExponent c Ch x) δ 0⌋₊
            ⌊gridPt x (presieveExponent c Ch x) δ A⌋₊, β n / n := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set E := endpoint q cw K CN x u v B
  set α := primeProxyDiff x γ j
  set lam := gridPt x γ δ
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hΨ0 : ∀ h, N < h → cutPsi Φ E x h = 0 := fun h hh => cutPsi_eq_zero hΦ hx0 hκ0 hh
  have hmono : ∀ a, lam a ≤ lam (a + 1) := gridPt_mono (by linarith) hδ0
  have hlam0 : 0 ≤ lam 0 := by simp only [lam, gridPt]; positivity
  have hlam00 : lam 0 = x ^ γ := by simp [lam, gridPt]
  have hlamγ : ∀ a, x ^ γ ≤ lam a := fun a => by
    simp only [lam, gridPt]
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
  have hgrid : ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βc n =
      ∑ a ∈ range A, ∑ b ∈ range A, ∑ m₀ ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
        ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, cutPsi Φ E x (m₀ * n) * α m₀ * βc n := by
    rw [sum_Icc_eq_sum_cells _ lam hmono hlam0 hA (fun m hm1 hm => ?_) (fun m hm => ?_)]
    · refine sum_congr rfl fun a _ => ?_
      have hinner : ∀ m₀ ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
          ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βc n =
          ∑ b ∈ range A, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
            cutPsi Φ E x (m₀ * n) * α m₀ * βc n := by
        intro m₀ hm₀
        have hm₀1 : 1 ≤ m₀ := by have := (mem_Ioc.1 hm₀).1; omega
        exact sum_Icc_eq_sum_cells _ lam hmono hlam0 hA
          (fun n _ hn => by rw [hβs n (hlam00 ▸ hn), mul_zero])
          (fun n hn => by rw [hΨ0 _ (lt_of_lt_of_le hn (Nat.le_mul_of_pos_left n hm₀1)),
            zero_mul, zero_mul])
      rw [sum_congr rfl hinner]
      exact sum_comm
    · rw [hlam00] at hm
      exact sum_eq_zero fun n _ => by rw [hαs m hm, mul_zero, zero_mul]
    · exact sum_eq_zero fun n hn => by
        have := (mem_Icc.1 hn).1
        rw [hΨ0 _ (lt_of_lt_of_le hm (Nat.le_mul_of_pos_right m this)), zero_mul, zero_mul]
  rw [hgrid]
  have hbox_le : ∀ a b, |∑ m₀ ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
      cutPsi Φ E x (m₀ * n) * α m₀ * βc n| ≤
      M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
        (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ))) +
      ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
        (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
          M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n := by
    intro a b
    have h := abs_box_term_le hE hbox hC₂ hΦ hκ hx hxγ hsq hSE0 hSE hδ0 hδ1 (hlamγ a) (hlamγ b)
      hj1 hj2 hα β βc hβc hββ
    simp only [lam, gridPt_succ] at h ⊢
    exact h
  have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) :=
    mul_nonneg (by
      have := cutoff_deriv_bound_nonneg hΦ 1; push_cast at this; exact this) (by positivity)
  have hvar := sum_cells_variation_le (X := 4 * (κ * x + 1)) A lam hmono hτ hSE0
    (by positivity) β hβ0
  calc _ ≤ ∑ a ∈ range A, ∑ b ∈ range A, |∑ m₀ ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
        ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊, cutPsi Φ E x (m₀ * n) * α m₀ * βc n| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a ∈ range A, ∑ b ∈ range A, (M 0 * ((clusterSets K (inertPerCluster K CN x)).card *
          𝒩 * (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ))) +
        ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊, ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
          (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
            M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => hbox_le a b
    _ = (A : ℝ) ^ 2 * (M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
          (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) +
        ∑ a ∈ range A, ∑ b ∈ range A, ∑ m ∈ Ioc ⌊lam a⌋₊ ⌊lam (a + 1)⌋₊,
          ∑ n ∈ Ioc ⌊lam b⌋₊ ⌊lam (b + 1)⌋₊,
          (if (m * n : ℝ) ≤ 4 * (κ * x + 1) then
            M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) else 0) * SE * β n := by
        simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        rw [hlam00] at hvar ⊢
        exact add_le_add le_rfl hvar
theorem abs_single_step_le {q cw: ℝ} {K: ℕ} {CN c Ch Cj κ CΦ C₂ x 𝒩 SE δ: ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B 𝒩) (hbox : BoxBound q K c Ch Cj κ C₂ x)
    (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ) (hκ : 1 < κ) (hx : 1 < x) (hxκ : κ ≤ x)
    (hxγ : 1 ≤ x ^ presieveExponent c Ch x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2)
    (hSE0 : 0 ≤ SE)
    (hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 → |endpoint q cw K CN x u v B h| ≤ SE)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {A : ℕ}
    (hA : (⌊κ * x + 1⌋₊ : ℝ) ≤ gridPt x (presieveExponent c Ch x) δ A) {j : ℕ} (hj1 : 1 ≤ j)
    (hj2 : (j : ℝ) ≤ Cj * logLogLog x + 1)
    (hα : ∀ m, |primeProxyDiff x (presieveExponent c Ch x) j m| ≤ 1)
    (hαs : ∀ m : ℕ, (m : ℝ) ≤ x ^ presieveExponent c Ch x →
      primeProxyDiff x (presieveExponent c Ch x) j m = 0)
    {r : ℕ} (hr : 1 ≤ r) (V : Fin r → ℕ → ℝ)
    (hV : ∀ i, FactorWeight x (presieveExponent c Ch x) j (V i)) :
    |∑ m₀ ∈ Icc 1 ⌊κ * x + 1⌋₊, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (m₀ * ∏ i, m' i) *
          primeProxyDiff x (presieveExponent c Ch x) j m₀ * ∏ i, V i (m' i)| ≤
      M 0 * SE * (⌊κ * x + 1⌋₊ / Real.log x ^ (3 : ℝ)) *
          ∏ i, ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊, V i m * cmul (fun p => proxyLoc x j p * r / p) m +
        (A : ℝ) ^ 2 * (M 0 * ((clusterSets K (inertPerCluster K CN x)).card * 𝒩 *
          (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) +
        M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * SE *
          (4 * (κ * x + 1)) *
          ∏ i, ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊, V i m * cmul (fun p => (p : ℝ)⁻¹) m := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  set E := endpoint q cw K CN x u v B
  set α := primeProxyDiff x γ j
  set L := Real.log x
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hL0 : 0 < L := Real.log_pos hx
  have hL3 : 0 < L ^ (3 : ℝ) := by positivity
  have hκx : κ * x ≤ x ^ 2 := by nlinarith
  have hΨ0 : ∀ h, N < h → cutPsi Φ E x h = 0 := fun h hh => cutPsi_eq_zero hΦ hx0 hκ0 hh
  have hΨ := abs_cutPsi_le (E := E) hΦ hx0 hκ0 hκx hxκ hSE0 hSE
  have hV0 : ∀ i m, 0 ≤ V i m := fun i => (hV i).nonneg
  set β := tupleWeight (Icc 1 N) V with hβdef
  have hβ0 : ∀ n, 0 ≤ β n := tupleWeight_nonneg _ hV0
  set βc : ℕ → ℝ := fun n => if β n ≤ L ^ (3 : ℝ) then β n else 0 with hβcdef
  set βt : ℕ → ℝ := fun n => β n - βc n with hβtdef
  rw [sum_tuple_eq_sum_fiber hr _ hΨ0]
  have hsplit : ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * β n =
      ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βc n +
        ∑ m₀ ∈ Icc 1 N, ∑ n ∈ Icc 1 N, cutPsi Φ E x (m₀ * n) * α m₀ * βt n := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m₀ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [hβtdef]
    ring
  rw [hsplit, add_comm, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  ·
    have hβle : ∀ n, n ≠ 0 → β n ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n :=
      fun n hn => tupleWeight_le (fun m hm => (mem_Icc.1 hm).1) hV0
        (fun i m hm => (hV i).le_damped m hm) hn
    have hβz : β 0 = 0 := by
      simp only [hβdef, tupleWeight]
      refine sum_eq_zero fun m hm => ?_
      exfalso
      obtain ⟨hmS, hprod⟩ := mem_filter.1 hm
      have hne : ∏ i, m i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
        have := (mem_Icc.1 (Fintype.mem_piFinset.1 hmS i)).1; omega
      exact hne hprod
    have hβt : ∀ n, 0 ≤ βt n ∧ βt n ≤ β n * (dampedWeight x j n * cmul (fun _ => (r : ℝ)) n) /
        L ^ (3 : ℝ) := by
      intro n
      have hh0 : 0 ≤ dampedWeight x j n * cmul (fun _ => (r : ℝ)) n :=
        mul_nonneg (dampedWeight_nonneg x j n) (cmul_nonneg (fun _ _ => Nat.cast_nonneg r) n)
      simp only [hβtdef, hβcdef]
      split_ifs with h
      · rw [sub_self]
        exact ⟨le_rfl, div_nonneg (mul_nonneg (hβ0 n) hh0) hL3.le⟩
      · push Not at h
        rw [sub_zero]
        have hn : n ≠ 0 := by
          intro hn; rw [hn, hβz] at h; linarith
        have hle := hβle n hn
        refine ⟨hβ0 n, ?_⟩
        rw [le_div_iff₀ hL3]
        nlinarith [hβ0 n]
    have htail := abs_sum_tail_le (M := N) (cutPsi Φ E x) α βt β
      (fun n => dampedWeight x j n * cmul (fun _ => (r : ℝ)) n) hL3 hΨ0 hΨ hα hβt
    refine htail.trans ?_
    have hconv : ∑ n ∈ Icc 1 N, β n * (dampedWeight x j n * cmul (fun _ => (r : ℝ)) n) / n =
        ∑ n ∈ Icc 1 N, β n * cmul (fun p => proxyLoc x j p * r / p) n := by
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Icc.1 hn).1; omega
      rw [dampedWeight_eq_cmul x j hn0, ← cmul_mul_loc, mul_div_assoc, cmul_div hn0]
    rw [hconv]
    have hprod := sum_tupleWeight_mul_le (Icc 1 N) hV0
      (l := fun p => proxyLoc x j p * r / p) (fun p _ => by
        have := proxyLoc_nonneg x j p; positivity) (Icc 1 N)
    have hS : 0 ≤ M 0 * SE * (N / L ^ (3 : ℝ)) := by
      have := (abs_nonneg _).trans (hΨ 0)
      positivity
    exact mul_le_mul_of_nonneg_left hprod hS
  ·
    have hββ : ∀ n, 0 ≤ βc n ∧ βc n ≤ β n := fun n => by
      simp only [hβcdef]; split_ifs <;> simp [hβ0 n]
    have hβc : ∀ n, βc n ≠ 0 →
        (∀ p ∈ n.primeFactors, Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ p) ∧
        0 ≤ βc n ∧ βc n ≤ Real.log x ^ (3 : ℝ) := by
      intro n hn
      simp only [hβcdef] at hn ⊢
      split_ifs at hn ⊢ with h
      · exact ⟨(tupleWeight_support hr hV hn).2, hβ0 n, h⟩
      · exact absurd rfl hn
    have hβs : ∀ n : ℕ, (n : ℝ) ≤ x ^ γ → βc n = 0 := by
      intro n hn
      have : β n = 0 := by
        by_contra h
        have := (tupleWeight_support hr hV h).1
        linarith
      simp only [hβcdef, this]; split_ifs <;> rfl
    refine (abs_clipped_le hE hbox hC₂ hΦ hκ hx hxγ hsq hSE0 hSE hδ0 hδ1 hA hj1 hj2 hα hαs β βc
      hβ0 hβc hββ hβs).trans (add_le_add le_rfl ?_)
    have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * SE *
        (4 * (κ * x + 1)) := by
      have := cutoff_deriv_bound_nonneg hΦ 1
      push_cast at this
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hτ
    have hconv : ∑ n ∈ Ioc ⌊gridPt x γ δ 0⌋₊ ⌊gridPt x γ δ A⌋₊, β n / n =
        ∑ n ∈ Ioc ⌊gridPt x γ δ 0⌋₊ ⌊gridPt x γ δ A⌋₊, β n * cmul (fun p => (p : ℝ)⁻¹) n := by
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
      rw [cmul_inv hn0, div_eq_mul_inv]
    rw [hconv]
    exact sum_tupleWeight_mul_le (Icc 1 N) hV0 (l := fun p => (p : ℝ)⁻¹)
      (fun p _ => by positivity) _
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
section Pointwise
variable {x γ: ℝ} {j: ℕ}
theorem proxies_eq_zero (hx: 1 < x) (hγ: 0 ≤ γ) {m: ℕ} (hm: (m: ℝ) ≤ x ^ γ) :
    unstrippedProxy x γ j m = 0 ∧ strippedProxy x γ j m = 0 := by
  constructor
  · unfold unstrippedProxy; rw [ite_eq_right (not_lt.2 hm)]
  · unfold strippedProxy
    rw [ite_eq_right]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [candidateStrip, stripPrimes, Nat.primeFactors_zero, filter_empty, prod_empty,
        Nat.cast_one, not_lt]
      exact Real.one_le_rpow hx.le hγ
    · exact not_lt.2 ((show ((candidateStrip x m : ℕ) : ℝ) ≤ m by
        exact_mod_cast stripPrimes_le _ hm0).trans hm)
theorem abs_proxy_sub_le (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ) (hj: 1 ≤ j) (m: ℕ) :
    |unstrippedProxy x γ j m - strippedProxy x γ j m| ≤
      dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) := by
  obtain ⟨h0, h1⟩ := unstrippedProxy_le hx hL hγ hj m
  obtain ⟨h0', h1'⟩ := strippedProxy_le hx hL hγ hj m
  have hD := dampedDensity_pos hL hj
  have hite : (if x ^ γ < m then dampedWeight x j m else 0) ≤ dampedWeight x j m := by
    have := dampedWeight_nonneg x j m; split_ifs <;> linarith
  have hb : (if x ^ γ < m then dampedWeight x j m else 0) /
      (dampedDensity x j * (γ * Real.log x)) ≤
      dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) :=
    div_le_div_of_nonneg_right hite (by positivity)
  rw [abs_le]
  constructor <;> linarith
theorem abs_proxy_sub_le_log (hx: 1 < x) (hL: 1 ≤ Real.log x) (hγ: 0 < γ) (hγ1: γ ≤ 1)
    (hj : 1 ≤ j) {m : ℕ} (hm : γ * Real.log x + Real.log x ^ (9 / 10 : ℝ) < Real.log m) :
    |unstrippedProxy x γ j m - strippedProxy x γ j m| ≤
      dampedWeight x j m / dampedDensity x j *
        (Real.log m - Real.log (candidateStrip x m)) /
          (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)) := by
  have hD := dampedDensity_pos hL hj
  have hg := dampedWeight_nonneg x j m
  have hL0 : 0 < Real.log x := by linarith
  have hγL : 0 < γ * Real.log x := by positivity
  have hL9 : 0 < Real.log x ^ (9 / 10 : ℝ) := by positivity
  have hm0 : m ≠ 0 := by
    intro h; rw [h, Nat.cast_zero, Real.log_zero] at hm; linarith
  have hlogm : γ * Real.log x < Real.log m := by linarith
  have hxm : x ^ γ < m := by
    rw [← Real.exp_log (show (0 : ℝ) < m by positivity), Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_lt_exp.2 (by linarith)
  set mb := candidateStrip x m with hmb
  have hmb1 : (1 : ℝ) ≤ mb := by
    have := stripPrimes_ne_zero (candidatePrimes x) m
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hmbm : (mb : ℝ) ≤ m := by exact_mod_cast stripPrimes_le _ hm0
  have hlogmb : Real.log mb ≤ Real.log m := Real.log_le_log (by linarith) hmbm
  have hlogmb0 : 0 ≤ Real.log mb := Real.log_nonneg hmb1
  have hL19 : Real.log x ^ (19 / 10 : ℝ) ≤ Real.log x ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hden : γ ^ 2 * Real.log x ^ (19 / 10 : ℝ) ≤ (γ * Real.log x) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hL19 (by positivity)
  have hden0 : 0 < γ ^ 2 * Real.log x ^ (19 / 10 : ℝ) := by positivity
  have hu : unstrippedProxy x γ j m = dampedWeight x j m / (dampedDensity x j * Real.log m) := by
    unfold unstrippedProxy; rw [ite_eq_left hxm]
  rw [hu]
  unfold strippedProxy
  rw [← hmb]
  split_ifs with hs
  ·
    have hlogmb' : γ * Real.log x < Real.log mb := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_lt_log (by positivity) hs
    have hpos : 0 < Real.log mb := by linarith
    have heq : dampedWeight x j m / (dampedDensity x j * Real.log m) -
        dampedWeight x j m / (dampedDensity x j * Real.log mb) =
        -(dampedWeight x j m / dampedDensity x j * (Real.log m - Real.log mb) /
          (Real.log m * Real.log mb)) := by
      have hlogm0 : Real.log m ≠ 0 := by linarith
      field_simp
      ring
    rw [heq, abs_neg, abs_of_nonneg (by
      have : 0 ≤ Real.log m - Real.log mb := by linarith
      positivity)]
    apply div_le_div_of_nonneg_left (by
      have : 0 ≤ Real.log m - Real.log mb := by linarith
      positivity) hden0
    calc γ ^ 2 * Real.log x ^ (19 / 10 : ℝ) ≤ (γ * Real.log x) ^ 2 := hden
      _ = γ * Real.log x * (γ * Real.log x) := sq _
      _ ≤ Real.log m * Real.log mb := mul_le_mul hlogm.le hlogmb'.le hγL.le (by linarith)
  ·
    push Not at hs
    have hlogmb' : Real.log mb ≤ γ * Real.log x := by
      rw [← Real.log_rpow (by linarith)]
      exact Real.log_le_log (by linarith) hs
    have hgap : Real.log x ^ (9 / 10 : ℝ) ≤ Real.log m - Real.log mb := by linarith
    rw [sub_zero, abs_of_nonneg (by positivity)]
    have hgD : 0 ≤ dampedWeight x j m / dampedDensity x j := by positivity
    have hlogm0 : 0 < Real.log m := by linarith
    have hL19 : Real.log x ^ (19 / 10 : ℝ) = Real.log x * Real.log x ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
    calc dampedWeight x j m / (dampedDensity x j * Real.log m)
        = dampedWeight x j m / dampedDensity x j / Real.log m := by rw [div_div]
      _ ≤ dampedWeight x j m / dampedDensity x j / (γ * Real.log x) :=
          div_le_div_of_nonneg_left hgD hγL hlogm.le
      _ ≤ dampedWeight x j m / dampedDensity x j * Real.log x ^ (9 / 10 : ℝ) /
            (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)) := by
          rw [hL19, div_le_div_iff₀ hγL (by positivity)]
          have : γ ^ 2 ≤ γ := by nlinarith
          have h1 : dampedWeight x j m / dampedDensity x j * (γ ^ 2 *
              (Real.log x * Real.log x ^ (9 / 10 : ℝ))) ≤
              dampedWeight x j m / dampedDensity x j * (γ *
              (Real.log x * Real.log x ^ (9 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) hgD
          nlinarith
      _ ≤ _ := by gcongr
end Pointwise
section Count
variable {x γ: ℝ} {j: ℕ}
noncomputable def proxyEnv (x γ : ℝ) (j m : ℕ) : ℝ :=
  (if x ^ γ < m then dampedWeight x j m else 0) / (dampedDensity x j * (γ * Real.log x))
theorem proxyEnv_nonneg (hL: 1 ≤ Real.log x) (hγ: 0 < γ) (hj: 1 ≤ j) (m: ℕ) :
    0 ≤ proxyEnv x γ j m := by
  have := dampedDensity_pos hL hj
  have := dampedWeight_nonneg x j m
  unfold proxyEnv
  split_ifs <;> positivity
theorem proxyEnv_le (hL: 1 ≤ Real.log x) (hγ: 0 < γ) (hj: 1 ≤ j) (m: ℕ) :
    proxyEnv x γ j m ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) := by
  have := dampedDensity_pos hL hj
  have := dampedWeight_nonneg x j m
  unfold proxyEnv
  exact div_le_div_of_nonneg_right (by split_ifs <;> linarith) (by positivity)
theorem sum_proxyEnv_div_le (hL: 1 ≤ Real.log x) (hγ: 0 < γ) (hj: 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) {N : ℕ}
    (hYN : proxyCutoff x ≤ N) {w : ℕ → ℝ} (hw : ∀ m, w m ≤ proxyEnv x γ j m) :
    ∑ m ∈ Icc 1 N, w m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  set ν := (dampedDensity x j * (γ * Real.log x))⁻¹ with hν
  have hterm : ∀ m ∈ Icc 1 N, w m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      ν * (dampedWeight x j m / m) := by
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Icc.1 hm).1; omega
    rw [cmul_inv hm0]
    calc w m * (m : ℝ)⁻¹ ≤ dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) *
          (m : ℝ)⁻¹ := by
          gcongr
          exact (hw m).trans (proxyEnv_le hL hγ hj m)
      _ = ν * (dampedWeight x j m / m) := by rw [hν]; ring
  have hsum := sum_dampedWeight_div_le hL hYP hYN hj
  have hPP : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIoc.1 hp).1.two_le
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
  have hPc : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    have := hD; unfold dampedDensity at this
    exact pos_of_mul_pos_right this hPi.le
  calc ∑ m ∈ Icc 1 N, w m * cmul (fun p => (p : ℝ)⁻¹) m
      ≤ ∑ m ∈ Icc 1 N, ν * (dampedWeight x j m / m) := sum_le_sum hterm
    _ = ν * ∑ m ∈ Icc 1 N, dampedWeight x j m / m := (mul_sum _ _ _).symm
    _ ≤ ν * ((∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) /
          ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)) := by
        have key : ∀ a b c d : ℝ, b ≠ 0 → (a * b * c)⁻¹ * (b * d) = d / (a * c) := by
          intro a b c d hb
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp
        rw [hν, dampedDensity]
        exact key _ _ _ _ hPc.ne'
    _ ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ := div_le_self hPP hY
theorem sum_proxyEnv_count_le {A₁ c₃ θ: ℝ} (hL: 1 ≤ Real.log x) (hγ: 0 < γ)
    (hj : 1 ≤ j) (hA₁ : 0 < A₁) (hc₃ : 0 < c₃) (hθ : 0 < θ)
    (hlogY : 0 < Real.log (proxyCutoff x))
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p))
    (hG : ∀ W : ℕ, ∑ m ∈ Icc 1 W, dampedWeight x j m ≤
      A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ +
        (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹)
    (hsmall : ∀ w : ℝ, x ^ γ ≤ w → w ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹ ≤
      c₃ / Real.log (proxyCutoff x) * w)
    (N : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then proxyEnv x γ j m else 0) ≤
      (A₁ / c₃ + 1) / (γ * Real.log x) * w := by
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hD := dampedDensity_pos hL hj
  have hγL : 0 < γ * Real.log x := by positivity
  have hEnv0 := proxyEnv_nonneg hL hγ hj
  by_cases hwγ : w < x ^ γ
  ·
    refine le_trans (le_of_eq (sum_eq_zero fun m _ => ?_)) (by positivity)
    split_ifs with h
    · unfold proxyEnv; rw [ite_eq_right (by linarith), zero_div]
    · rfl
  push Not at hwγ
  set W := ⌊w⌋₊
  have hWw : (W : ℝ) ≤ w := Nat.floor_le hw
  have hsub : ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then proxyEnv x γ j m else 0) ≤
      ∑ m ∈ Icc 1 W, dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) := by
    rw [← sum_filter]
    refine (sum_le_sum fun m _ => proxyEnv_le hL hγ hj m).trans
      (sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun m _ _ => by
        have := dampedWeight_nonneg x j m; positivity)
    obtain ⟨hmI, hmw⟩ := mem_filter.1 hm
    exact mem_Icc.2 ⟨(mem_Icc.1 hmI).1, Nat.le_floor hmw⟩
  refine hsub.trans ?_
  rw [← sum_div, div_le_iff₀ (by positivity)]
  refine (hG W).trans ?_
  have hPc : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    have := hD; unfold dampedDensity at this
    exact pos_of_mul_pos_right this hPi.le
  have hDeq : dampedDensity x j = (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
      ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := rfl
  have h1 : A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ ≤
      A₁ / c₃ * w * dampedDensity x j := by
    rw [hDeq]
    have : A₁ * W / Real.log (proxyCutoff x) ≤ A₁ / c₃ * w *
        (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) := by
      calc A₁ * W / Real.log (proxyCutoff x) = A₁ / c₃ * W * (c₃ / Real.log (proxyCutoff x)) := by
            field_simp
        _ ≤ A₁ / c₃ * w * (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) := by
            gcongr
    calc A₁ * W / Real.log (proxyCutoff x) * ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹
        ≤ A₁ / c₃ * w * (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
            ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ :=
          mul_le_mul_of_nonneg_right this hPc.le
      _ = _ := by ring
  have h2 : (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹ ≤
      w * dampedDensity x j := by
    have hWθ : (W : ℝ) ^ θ ≤ w ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hWw hθ.le
    have hPiθ : 0 ≤ ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹ :=
      prod_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_candidatePrimes hL hp).1.two_le
        have : (p : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        rw [inv_nonneg]; linarith
    calc (W : ℝ) ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹
        ≤ w ^ θ * ∏ p ∈ candidatePrimes x, (1 - (p : ℝ) ^ (-θ))⁻¹ :=
          mul_le_mul_of_nonneg_right hWθ hPiθ
      _ ≤ c₃ / Real.log (proxyCutoff x) * w := hsmall w hwγ
      _ ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * w :=
          mul_le_mul_of_nonneg_right hPiY hw
      _ ≤ dampedDensity x j * w := mul_le_mul_of_nonneg_right hPiD hw
      _ = w * dampedDensity x j := mul_comm _ _
  calc _ ≤ A₁ / c₃ * w * dampedDensity x j + w * dampedDensity x j := add_le_add h1 h2
    _ = (A₁ / c₃ + 1) / (γ * Real.log x) * w * (dampedDensity x j * (γ * Real.log x)) := by
        field_simp
end Count
theorem sum_dyadic_le {N K' : ℕ} {y cW: ℝ} (hy: 0 < y) {W: ℕ → ℝ}
    (hW0 : ∀ m, 0 ≤ W m)
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then W m else 0) ≤ cW * w) :
    ∑ m ∈ Icc 1 N, (if y < m ∧ (m : ℝ) ≤ 2 ^ K' * y then W m / m else 0) ≤ 2 * cW * K' := by
  have hpt : ∀ m ∈ Icc 1 N, (if y < m ∧ (m : ℝ) ≤ 2 ^ K' * y then W m / m else 0) ≤
      ∑ k ∈ range K', (if (m : ℝ) ≤ 2 ^ (k + 1) * y then W m else 0) / (2 ^ k * y) := by
    intro m _
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have hex : ∃ k, (m : ℝ) ≤ 2 ^ (k + 1) * y := ⟨K', by
        calc (m : ℝ) ≤ 2 ^ K' * y := h2
          _ ≤ 2 ^ (K' + 1) * y := by gcongr <;> norm_num⟩
      classical
      set k := Nat.find hex with hk
      have hk1 : (m : ℝ) ≤ 2 ^ (k + 1) * y := Nat.find_spec hex
      have hk2 : 2 ^ k * y < m := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0, pow_zero, one_mul]; exact h1
        · have := Nat.find_min hex (show k - 1 < k by omega)
          push Not at this
          rwa [show k - 1 + 1 = k by omega] at this
      have hkK : k < K' := by
        by_contra hK
        push Not at hK
        have : (2 : ℝ) ^ K' * y ≤ 2 ^ k * y := by gcongr; norm_num
        linarith
      have hm0 : (0 : ℝ) < m := by linarith
      calc W m / m ≤ W m / (2 ^ k * y) :=
            div_le_div_of_nonneg_left (hW0 m) (by positivity) hk2.le
        _ = (if (m : ℝ) ≤ 2 ^ (k + 1) * y then W m else 0) / (2 ^ k * y) := by
            rw [ite_eq_left hk1]
        _ ≤ _ := single_le_sum (f := fun k => (if (m : ℝ) ≤ 2 ^ (k + 1) * y then W m else 0) /
              (2 ^ k * y)) (fun k _ => by split_ifs <;> positivity [hW0 m]) (mem_range.2 hkK)
    · exact sum_nonneg fun k _ => by split_ifs <;> positivity [hW0 m]
  refine (sum_le_sum hpt).trans ?_
  rw [sum_comm]
  calc ∑ k ∈ range K', ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ 2 ^ (k + 1) * y then W m else 0) /
        (2 ^ k * y)
      ≤ ∑ _k ∈ range K', 2 * cW := by
        refine sum_le_sum fun k _ => ?_
        rw [← sum_div, div_le_iff₀ (by positivity)]
        calc ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ 2 ^ (k + 1) * y then W m else 0)
            ≤ cW * (2 ^ (k + 1) * y) := hcount _ (by positivity)
          _ = 2 * cW * (2 ^ k * y) := by ring
    _ = 2 * cW * K' := by rw [sum_const, card_range, nsmul_eq_mul]; ring
theorem sum_abs_delta_le {x γ: ℝ} {j N K' : ℕ} {c₃ cW SP: ℝ} (hx: 1 < x)
    (hL : 1 ≤ Real.log x) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hj : 1 ≤ j)
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x)
    (hYN : proxyCutoff x ≤ N) (hc₃ : 0 < c₃) (hlogY : 0 < Real.log (proxyCutoff x))
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p))
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then proxyEnv x γ j m else 0) ≤
      cW * w)
    (hSP : ∑ p ∈ candidatePrimes x, Real.log p / p ≤ SP)
    (hK' : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ 2 ^ K') :
    ∑ m ∈ Icc 1 N, |unstrippedProxy x γ j m - strippedProxy x γ j m| / m ≤
      2 * cW * K' + 2 * SP * (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) *
        (Real.log (proxyCutoff x) / c₃) / (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)) := by
  have hD := dampedDensity_pos hL hj
  obtain ⟨hPi, hPiD⟩ := prod_le_dampedDensity hL hj
  have hL0 : 0 < Real.log x := by linarith
  have hden : 0 < γ ^ 2 * Real.log x ^ (19 / 10 : ℝ) := by positivity
  have hxγ0 : 0 < x ^ γ := by positivity
  set Q := (dampedDensity x j * (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)))⁻¹ with hQ
  have hlogdiff : ∀ m : ℕ, 1 ≤ m → 0 ≤ Real.log m - Real.log (candidateStrip x m) := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ candidateStrip x m := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (stripPrimes_ne_zero _ m)
    have h2 : ((candidateStrip x m : ℕ) : ℝ) ≤ m := by exact_mod_cast stripPrimes_le _ hm0
    linarith [Real.log_le_log (by linarith) h2]
  have hpt : ∀ m ∈ Icc 1 N, |unstrippedProxy x γ j m - strippedProxy x γ j m| / m ≤
      (if x ^ γ < m ∧ (m : ℝ) ≤ 2 ^ K' * x ^ γ then proxyEnv x γ j m / m else 0) +
        Q * (dampedWeight x j m * (Real.log m - Real.log (candidateStrip x m)) / m) := by
    intro m hm
    have hm1 := (mem_Icc.1 hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hsecond : 0 ≤ Q * (dampedWeight x j m * (Real.log m - Real.log (candidateStrip x m)) /
        m) := by
      have := hlogdiff m hm1
      have := dampedWeight_nonneg x j m
      positivity
    by_cases hmγ : (m : ℝ) ≤ x ^ γ
    · obtain ⟨h1, h2⟩ := proxies_eq_zero (j := j) hx hγ.le hmγ
      rw [h1, h2, sub_zero, abs_zero, zero_div]
      have : 0 ≤ (if x ^ γ < m ∧ (m : ℝ) ≤ 2 ^ K' * x ^ γ then proxyEnv x γ j m / m else 0) := by
        split_ifs <;> [exact div_nonneg (proxyEnv_nonneg hL hγ hj m) hm0.le; exact le_rfl]
      linarith
    push Not at hmγ
    by_cases hmZ : Real.log m ≤ γ * Real.log x + Real.log x ^ (9 / 10 : ℝ)
    ·
      have hmK : (m : ℝ) ≤ 2 ^ K' * x ^ γ := by
        rw [← Real.exp_log hm0, Real.rpow_def_of_pos (by linarith), mul_comm]
        calc Real.exp (Real.log m) ≤ Real.exp (Real.log x * γ + Real.log x ^ (9 / 10 : ℝ)) :=
              Real.exp_le_exp.2 (by linarith)
          _ = Real.exp (Real.log x * γ) * Real.exp (Real.log x ^ (9 / 10 : ℝ)) := Real.exp_add _ _
          _ ≤ Real.exp (Real.log x * γ) * 2 ^ K' := by gcongr
      rw [ite_eq_left ⟨hmγ, hmK⟩]
      have h := abs_proxy_sub_le hx hL hγ hj m
      have henv : proxyEnv x γ j m =
          dampedWeight x j m / (dampedDensity x j * (γ * Real.log x)) := by
        unfold proxyEnv; rw [ite_eq_left hmγ]
      have : |unstrippedProxy x γ j m - strippedProxy x γ j m| / m ≤ proxyEnv x γ j m / m := by
        rw [henv]; exact div_le_div_of_nonneg_right h hm0.le
      linarith
    ·
      push Not at hmZ
      have h := abs_proxy_sub_le_log hx hL hγ hγ1 hj hmZ
      have : 0 ≤ (if x ^ γ < m ∧ (m : ℝ) ≤ 2 ^ K' * x ^ γ then proxyEnv x γ j m / m else 0) := by
        split_ifs <;> [exact div_nonneg (proxyEnv_nonneg hL hγ hj m) hm0.le; exact le_rfl]
      have h2 : |unstrippedProxy x γ j m - strippedProxy x γ j m| / m ≤
          Q * (dampedWeight x j m * (Real.log m - Real.log (candidateStrip x m)) / m) := by
        rw [hQ]
        calc |unstrippedProxy x γ j m - strippedProxy x γ j m| / m
            ≤ dampedWeight x j m / dampedDensity x j *
                (Real.log m - Real.log (candidateStrip x m)) /
                  (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)) / m :=
              div_le_div_of_nonneg_right h hm0.le
          _ = _ := by field_simp
      linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  refine add_le_add (sum_dyadic_le hxγ0 (proxyEnv_nonneg hL hγ hj) hcount) ?_
  rw [← mul_sum]
  have hlog := sum_dampedWeight_log_div_le hL hj N
  have hdens := sum_dampedWeight_div_le hL hYP hYN hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht1 : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hj'
  have hSP0 : 0 ≤ SP := le_trans (sum_nonneg fun p hp => by
    have := (mem_candidatePrimes hL hp).1.one_lt.le
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast this)
    positivity) hSP
  have hPi1 : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
    prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesIoc.1 hp).1.two_le
      rw [inv_nonneg, sub_nonneg, div_le_one (by linarith)]; linarith
  have hPc : 0 < ∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹ := by
    have := hD; unfold dampedDensity at this
    exact pos_of_mul_pos_right this hPi.le
  have hgsum0 : 0 ≤ ∑ m ∈ Icc 1 N, dampedWeight x j m / m :=
    sum_nonneg fun m _ => div_nonneg (dampedWeight_nonneg x j m) (Nat.cast_nonneg m)
  calc Q * ∑ m ∈ Icc 1 N, dampedWeight x j m * (Real.log m - Real.log (candidateStrip x m)) / m
      ≤ Q * (2 * (j : ℝ)⁻¹ * (∑ p ∈ candidatePrimes x, Real.log p / p) *
          ∑ m ∈ Icc 1 N, dampedWeight x j m / m) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ Q * (2 * 1 * SP * ((∏ p ∈ candidatePrimes x, (1 - (j : ℝ)⁻¹ / p)⁻¹) *
          ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹)) := by
        gcongr
    _ = 2 * SP * (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) /
          ((∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
            (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ))) := by
        have key : ∀ a b c d e : ℝ, b ≠ 0 →
            (a * b * c)⁻¹ * (2 * 1 * e * (b * d)) = 2 * e * d / (a * c) := by
          intro a b c d e hb
          rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
          field_simp
        rw [hQ, dampedDensity]
        exact key _ _ _ _ _ hPc.ne'
    _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) hden, mul_assoc (2 * SP * _)]
        have hinv : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) *
            (Real.log (proxyCutoff x) / c₃) := by
          have := mul_le_mul_of_nonneg_right hPiY (show 0 ≤ Real.log (proxyCutoff x) / c₃ by
            positivity)
          rwa [div_mul_div_comm, mul_comm c₃, div_self (by positivity)] at this
        have := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * SP *
          (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) *
            (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)) by positivity)
        nlinarith
theorem abs_strip_step_le {x γ: ℝ} {j N r: ℕ} {SΨ cW: ℝ} (hL: 1 ≤ Real.log x)
    (hγ : 0 < γ) (hj : 1 ≤ j)
    (hY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x))
    (hYP : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x) (hYN : proxyCutoff x ≤ N)
    (Ψ : ℕ → ℝ) (hΨ0 : ∀ h, N < h → Ψ h = 0) (hΨ : ∀ h, |Ψ h| ≤ SΨ) (hcW : 0 ≤ cW)
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 N, (if (m : ℝ) ≤ w then proxyEnv x γ j m else 0) ≤
      cW * w)
    (U : Fin (r + 1) → ℕ → ℝ) (hU0 : ∀ k m, 0 ≤ U k m) (hU : ∀ k m, U k m ≤ proxyEnv x γ j m) :
    |∑ m₀ ∈ Icc 1 N, ∑ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
        Ψ (m₀ * ∏ k, m' k) * (unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀) *
          ∏ k, U k (m' k)| ≤
      SΨ * cW * N * (∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹) ^ r *
        ∑ m ∈ Icc 1 N, |unstrippedProxy x γ j m - strippedProxy x γ j m| / m := by
  have hS : 0 ≤ SΨ := (abs_nonneg _).trans (hΨ 0)
  set P₁ := ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ with hP1
  have hcount' : ∀ w : ℝ, 0 ≤ w → ∑ a ∈ Icc 1 N, (if (a : ℝ) ≤ w then U 0 a else 0) ≤ cW * w :=
    fun w hw => (sum_le_sum fun a _ => by split_ifs <;> [exact hU 0 a; exact le_rfl]).trans
      (hcount w hw)
  have hfactor : ∏ k : Fin r, ∑ a ∈ Icc 1 N, U k.succ a / a ≤ P₁ ^ r := by
    rw [show P₁ ^ r = ∏ _k : Fin r, P₁ by rw [prod_const, card_univ, Fintype.card_fin]]
    refine prod_le_prod₀ (fun k _ => sum_nonneg fun a _ => div_nonneg (hU0 _ _)
      (Nat.cast_nonneg a)) fun k _ => ?_
    have h := sum_proxyEnv_div_le hL hγ hj hY hYP hYN (hU k.succ)
    refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_)) h
    have ha0 : a ≠ 0 := by have := (mem_Icc.1 ha).1; omega
    rw [cmul_inv ha0, div_eq_mul_inv]
  have hinner : ∀ m₀ ∈ Icc 1 N, |∑ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
      Ψ (m₀ * ∏ k, m' k) * (unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀) *
        ∏ k, U k (m' k)| ≤
      SΨ * cW * N * P₁ ^ r * (|unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀| / m₀) := by
    intro m₀ hm₀
    have hm₀1 : 1 ≤ m₀ := (mem_Icc.1 hm₀).1
    have hm₀0 : (0 : ℝ) < m₀ := by exact_mod_cast hm₀1
    set d := |unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀|
    have hpt : ∀ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
        |Ψ (m₀ * ∏ k, m' k) * (unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀) *
          ∏ k, U k (m' k)| ≤
        SΨ * d * (if ((∏ k, m' k : ℕ) : ℝ) ≤ N / m₀ then ∏ k, U k (m' k) else 0) := by
      intro m' _
      have hU' : 0 ≤ ∏ k, U k (m' k) := prod_nonneg fun k _ => hU0 _ _
      rw [abs_mul, abs_mul, abs_of_nonneg hU']
      split_ifs with h
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΨ _) (abs_nonneg _)) hU'
      · push Not at h
        have : N < m₀ * ∏ k, m' k := by
          rw [div_lt_iff₀ hm₀0] at h
          push_cast at h
          exact_mod_cast (show (N : ℝ) < m₀ * ∏ k, m' k by push_cast; linarith)
        rw [hΨ0 _ this, abs_zero, zero_mul, zero_mul, mul_zero]
    calc _ ≤ ∑ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
          |Ψ (m₀ * ∏ k, m' k) * (unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀) *
            ∏ k, U k (m' k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
          SΨ * d * (if ((∏ k, m' k : ℕ) : ℝ) ≤ N / m₀ then ∏ k, U k (m' k) else 0) :=
          sum_le_sum hpt
      _ = SΨ * d * ∑ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
          (if ((∏ k, m' k : ℕ) : ℝ) ≤ N / m₀ then ∏ k, U k (m' k) else 0) := by rw [mul_sum]
      _ ≤ SΨ * d * (cW * (N / m₀) * ∏ k : Fin r, ∑ a ∈ Icc 1 N, U k.succ a / a) :=
          mul_le_mul_of_nonneg_left (sum_prod_le_mass_count (fun a ha => (mem_Icc.1 ha).1) U hU0
            hcount' (by positivity)) (by positivity)
      _ ≤ SΨ * d * (cW * (N / m₀) * P₁ ^ r) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ m₀ ∈ Icc 1 N, |∑ m' ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Icc 1 N),
        Ψ (m₀ * ∏ k, m' k) * (unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀) *
          ∏ k, U k (m' k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m₀ ∈ Icc 1 N, SΨ * cW * N * P₁ ^ r *
          (|unstrippedProxy x γ j m₀ - strippedProxy x γ j m₀| / m₀) := sum_le_sum hinner
    _ = _ := by rw [mul_sum]
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
theorem compositeSum_eq (q cw: ℝ) (K: ℕ) (CN x γ κ: ℝ) (j: ℕ)
    (Φ : ℝ → ℝ) {k : ℕ} (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) :
    compositeSum q cw K CN x γ κ j Φ u v B =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) * ∏ i, primeWeight x γ (m i) := by
  unfold compositeSum
  have hsub : Fintype.piFinset (fun _ : Fin j => primesIcc (x ^ γ) (κ * x + 1)) ⊆
      Fintype.piFinset (fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊) := by
    refine Fintype.piFinset_subset _ _ fun i p hp => ?_
    obtain ⟨hpp, hlo, hhi⟩ := mem_primesIcc.1 hp
    exact mem_Icc.2 ⟨hpp.one_lt.le, hhi⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun p hp => ?_
    have hpr : ∀ i, (p i).Prime := fun i =>
      (mem_primesIcc.1 (Fintype.mem_piFinset.1 hp i)).1
    unfold cutPsi primeWeight
    split_ifs with h
    · have h1 : ∏ i, (if (p i).Prime ∧ x ^ γ < p i then (1 : ℝ) else 0) = 1 :=
        prod_eq_one fun i _ => by simp only [hpr i, h i, and_self, ↓reduceIte]
      rw [h1, mul_one]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have h0 : ∏ i, (if (p i).Prime ∧ x ^ γ < p i then (1 : ℝ) else 0) = 0 :=
        prod_eq_zero (mem_univ i) (by
          simp only [not_lt.2 hi, and_false, ↓reduceIte])
      rw [h0, mul_zero]
  · intro m hm hmp
    rw [mul_eq_zero]
    right
    rw [Fintype.mem_piFinset] at hmp
    push Not at hmp
    obtain ⟨i, hi⟩ := hmp
    refine prod_eq_zero (mem_univ i) ?_
    unfold primeWeight
    refine ite_eq_right_iff.2 fun h => ?_
    obtain ⟨hp, hlt⟩ := h
    exfalso
    apply hi
    have hmi := (mem_Icc.1 (Fintype.mem_piFinset.1 hm i)).2
    exact mem_primesIcc.2 ⟨hp, Nat.ceil_le.2 hlt.le, hmi⟩
theorem proxySum_eq (q cw: ℝ) (K: ℕ) (CN x γ κ: ℝ) (j: ℕ) (Φ: ℝ → ℝ) {k: ℕ}
    (u v : Fin (k + 1) → ℝ) (B : (Fin k → ℕ) → ℝ) :
    proxySum q cw K CN x γ κ j Φ u v B =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin j => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) * ∏ i, strippedProxy x γ j (m i) := by
  unfold proxySum cutPsi
  push_cast
  rfl
theorem sum_sub_sum_eq_steps (S: Finset ℕ) (Ψ: ℕ → ℝ) (A B: ℕ → ℝ) (r: ℕ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S), Ψ (∏ i, m i) * ∏ i, A (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 1) => S), Ψ (∏ i, m i) * ∏ i, B (m i) =
      ∑ i : Fin (r + 1), ∑ m₀ ∈ S, ∑ m' ∈ Fintype.piFinset (fun _ : Fin r => S),
        Ψ (m₀ * ∏ k, m' k) * (A m₀ - B m₀) *
          ∏ k, (if i.succAbove k < i then B else A) (m' k) := by
  rw [← sum_prod_sub_prod_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => (mul_sub _ _ _).symm
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
noncomputable def slotBound (c E₂ x : ℝ) : ℝ :=
  (2 * logLog x ^ 20 / c + 1) ^ 3 + (logLog x + E₂ + 1) ^ 3
noncomputable def normBound (q : ℝ) (K : ℕ) (CN c E₂ x : ℝ) : ℝ :=
  (2 / (1 - q)) ^ (K * inertPerCluster K CN x) * slotBound c E₂ x
noncomputable def endBound (q : ℝ) (K : ℕ) (CN c E₂ x : ℝ) : ℝ :=
  2 ^ (K * inertPerCluster K CN x) * (2 / (1 - q)) ^ K * normBound q K CN c E₂ x
theorem slotBound_pos {c E₂ x: ℝ} (hc: 0 < c) (hE₂: 0 ≤ E₂) (hT: 0 ≤ logLog x) :
    1 ≤ slotBound c E₂ x := by
  unfold slotBound
  have h1 : 1 ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := one_le_pow₀ (by
    have : 0 ≤ 2 * logLog x ^ 20 / c := by positivity
    linarith)
  have h2 : 0 ≤ (logLog x + E₂ + 1) ^ 3 := by positivity
  linarith
theorem abs_slot_sub_le {c E₂ x: ℝ} (hx: 2 ≤ x) (hc: 0 < c) (hT: 0 < logLog x)
    (hE₂ : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂) (hE₂0 : 0 ≤ E₂)
    {k : ℕ} (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) {h : ℕ} (h1 : 1 ≤ h)
    (hh : (h : ℝ) ≤ x ^ 2) : |slotCount x u v B h - slotMean x u v B| ≤ slotBound c E₂ x := by
  have hf0 := slotCount_nonneg (x := x) u v (fun Q => (hB Q).1) h
  have hC0 := slotMean_nonneg (x := x) u v (fun Q => (hB Q).1)
  have hx1 : (1 : ℝ) < x := by linarith
  have hf := slotCount_le hx1 hc hT u v hB hadm.1 h1 hh
  have hu : ∀ i, 0 < u i := fun i => lt_of_lt_of_le (by positivity) (hadm.1 i)
  have hv : ∑ i, v i ≤ 1 := by
    have := hadm.2
    have : 0 ≤ c / logLog x ^ 20 := by positivity
    linarith
  have hC := slotMean_le hx1 u v hB hu hv
  have hsum := hE₂ x hx
  have hk3 : k + 1 ≤ 3 := by omega
  have hb1 : (2 * logLog x ^ 20 / c) ^ (k + 1) ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := by
    have h0 : 0 ≤ 2 * logLog x ^ 20 / c := by positivity
    calc (2 * logLog x ^ 20 / c) ^ (k + 1) ≤ (2 * logLog x ^ 20 / c + 1) ^ (k + 1) :=
          pow_le_pow_left₀ h0 (by linarith) _
      _ ≤ (2 * logLog x ^ 20 / c + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hk3
  have hs0 : 0 ≤ ∑ p ∈ primesIoc 1 x, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
  have hb2 : (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (logLog x + E₂ + 1) ^ 3 := by
    calc (∑ p ∈ primesIoc 1 x, (1 : ℝ) / p) ^ (k + 1) ≤ (logLog x + E₂ + 1) ^ (k + 1) :=
          pow_le_pow_left₀ hs0 (by linarith) _
      _ ≤ (logLog x + E₂ + 1) ^ 3 := pow_le_pow_right₀ (by linarith) hk3
  unfold slotBound
  rw [abs_le]
  constructor <;> linarith
theorem endpointData_of {q cw: ℝ} (hq: 0 < q) (hq₁: q < 1) (hcw: 0 ≤ cw) (hcw₁: cw ≤ 1)
    {K : ℕ} (hK : 1 ≤ K) {CN c E₂ x : ℝ} (hc : 0 < c) (hx : 2 ≤ x) (hL : 1 < Real.log x)
    (hT : 0 < logLog x)
    (hlay : 2 * ((inertPerCluster K CN x : ℝ) + 1) * K ≤ 4 / 100 * logLog x)
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hsmall : Real.exp (2 * Real.log x ^ (19 / 100 : ℝ)) ≤ x ^ (c / logLog x ^ 20))
    (hE₂ : ∀ y : ℝ, 2 ≤ y → ∑ p ∈ primesIoc 1 y, (1 : ℝ) / p ≤ logLog y + E₂) (hE₂0 : 0 ≤ E₂)
    {k : ℕ} (hk : k ≤ 2) {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hadm : AdmissibleSlots c x u v) (hB : ∀ Q, 0 ≤ B Q ∧ B Q ≤ 1) :
    EndpointData q cw K CN x u v B (normBound q K CN c E₂ x) where
  one_le_K := hK
  q_pos := hq
  log_gt := hL
  logLog_pos := hT
  layout := hlay
  small a ha p hp i := by
    have hL0 : 0 < Real.log x := by linarith
    have h1 : Real.log x ^ a ≤ Real.log x ^ (19 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL.le ha
    refine (band_le hp).trans ?_
    calc Real.exp (2 * Real.log x ^ a) ≤ Real.exp (2 * Real.log x ^ (19 / 100 : ℝ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ x ^ (c / logLog x ^ 20) := hsmall
      _ ≤ x ^ u i := Real.rpow_le_rpow_of_exponent_le (by linarith) (hadm.1 i)
  norm_pos := by
    unfold normBound
    have h1 := slotBound_pos (E₂ := E₂) (x := x) hc hE₂0 hT.le
    have h2 : 0 < 1 - q := by linarith
    have h3 : 0 < 2 / (1 - q) := by positivity
    positivity
  rest_le S hS h h1 hh := by
    have hV' : ∀ (c : Fin K) i, i < inertPerCluster K CN x →
        1 / 2 ≤ harmonicMass (band x (inertExponent K x c i)) := fun c' i hi =>
      hV _ (by linarith [(inertExponent_mem hK hT hlay c'.isLt hi).1])
    refine (abs_monoRest_le hq hq₁ hcw hcw₁ u v B hS hV' h).trans ?_
    unfold normBound
    have h2 : 0 < 1 - q := by linarith
    have h3 : 0 ≤ (2 / (1 - q)) ^ (K * inertPerCluster K CN x) := by positivity
    exact mul_le_mul_of_nonneg_left (abs_slot_sub_le hx hc hT hE₂ hE₂0 hk hadm hB h1 hh) h3
theorem abs_endpoint_le {q cw: ℝ} (hq₁: q < 1) {K: ℕ} {CN c E₂ x: ℝ} {k: ℕ}
    {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) {h : ℕ} (h1 : 1 ≤ h)
    (hh : (h : ℝ) ≤ x ^ 2) :
    |endpoint q cw K CN x u v B h| ≤ endBound q K CN c E₂ x := by
  have hq := hE.q_pos
  rw [endpoint_eq_sum q cw hq.ne' K CN x u v B]
  have hW : ∀ S ∈ clusterSets K (inertPerCluster K CN x),
      |markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) h| ≤
        (2 / (1 - q)) ^ K := by
    intro S hS
    rw [markedWeight_eq_prod hq.ne', abs_prod]
    rw [show (2 / (1 - q)) ^ K = ∏ _i : Fin K, 2 / (1 - q) by
      rw [prod_const, card_univ, Fintype.card_fin]]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have hd : distIndex S i < inertPerCluster K CN x :=
      mem_range.1 (((mem_clusterSets.1 hS) i).2 (distIndex_mem ((mem_clusterSets.1 hS) i).1))
    have hwin := inertExponent_mem hE.one_le_K hE.logLog_pos hE.layout i.isLt hd
    have hVi := hV (distExponent K x S i) (by unfold distExponent; linarith [hwin.1])
    rw [abs_of_nonneg (bandWeight_nonneg hq _ _ _)]
    refine (bandWeight_le hq hq₁ _ _ _ (by linarith)).trans ?_
    rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  calc _ ≤ ∑ S ∈ clusterSets K (inertPerCluster K CN x),
        |markedWeight Finset.univ q (fun i => band x (distExponent K x S i)) h *
          monoRest q cw K x u v B S h| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ clusterSets K (inertPerCluster K CN x),
          (2 / (1 - q)) ^ K * normBound q K CN c E₂ x := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul]
        exact mul_le_mul (hW S hS) (hE.rest_le S hS h h1 hh) (abs_nonneg _) (by
          have : 0 < 1 - q := by linarith
          positivity)
    _ ≤ 2 ^ (K * inertPerCluster K CN x) * ((2 / (1 - q)) ^ K * normBound q K CN c E₂ x) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_clusterSets_le _ _) (by
          have := hE.norm_pos
          have : 0 < 1 - q := by linarith
          positivity)
    _ = endBound q K CN c E₂ x := by unfold endBound; ring
end Erdos408.TypeII
end

section
namespace Erdos408.TypeII
open Finset Real
noncomputable def recipSum (x γ : ℝ) (N : ℕ) : ℝ := ∑ p ∈ primesIoc (x ^ γ) N, (1 : ℝ) / p
noncomputable def highProd (x : ℝ) (N : ℕ) (ρ : ℝ) : ℝ :=
  ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - ρ / p)⁻¹
theorem recipSum_nonneg (x γ: ℝ) (N: ℕ): 0 ≤ recipSum x γ N :=
  sum_nonneg fun _ _ => by positivity
theorem highProd_nonneg {x: ℝ} {N: ℕ} {ρ: ℝ} (hρ: ρ < proxyCutoff x) :
    0 ≤ highProd x N ρ :=
  prod_nonneg fun p hp => by
    have := (mem_primesIoc.1 hp).2.1
    have hY : 0 < proxyCutoff x := Real.exp_pos _
    have hp0 : 0 < (p : ℝ) := by linarith
    rw [inv_nonneg, sub_nonneg, div_le_one hp0]; linarith
section Factor
variable {x γ: ℝ} {j N: ℕ}
structure ScaleFacts (x γ : ℝ) (j N : ℕ) : Prop where
  one_lt : 1 < x
  log_ge : 1 ≤ Real.log x
  gamma_pos : 0 < γ
  one_le_j : 1 ≤ j
  prodY : 1 ≤ (∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p)) * (γ * Real.log x)
  cutoff_gt : Real.exp (Real.log x ^ (45 / 100 : ℝ)) < proxyCutoff x
  cutoff_le_rpow : proxyCutoff x ≤ x ^ γ
  cutoff_le_N : proxyCutoff x ≤ N
  exp_le_rpow : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ x ^ γ
  exp_le_cutoff : Real.exp (Real.log x ^ (28 / 100 : ℝ)) ≤ proxyCutoff x
  j_lt_cutoff : (j : ℝ) < proxyCutoff x
noncomputable def stepWeight4 (x γ : ℝ) (j : ℕ) {r : ℕ} (i : Fin (r + 1)) (k : Fin r) : ℕ → ℝ :=
  if i.succAbove k < i then unstrippedProxy x γ j else primeWeight x γ
noncomputable def stepWeight5 (x γ : ℝ) (j : ℕ) {r : ℕ} (i : Fin (r + 1)) (k : Fin r) : ℕ → ℝ :=
  if i.succAbove k < i then strippedProxy x γ j else unstrippedProxy x γ j
theorem factorWeight_step4 (h: ScaleFacts x γ j N) {r: ℕ} (i: Fin (r + 1)) (k: Fin r) :
    FactorWeight x γ j (stepWeight4 x γ j i k) := by
  unfold stepWeight4
  split_ifs
  · exact factorWeight_unstripped h.one_lt h.log_ge h.gamma_pos h.one_le_j h.prodY
      h.exp_le_cutoff
  · exact factorWeight_prime h.log_ge h.cutoff_gt h.cutoff_le_rpow h.exp_le_rpow
theorem sum_step4_sq_le (h: ScaleFacts x γ j N) {r: ℕ} (hrj: r + 1 = j) (i: Fin (r + 1))
    (k : Fin r) :
    ∑ m ∈ Icc 1 N, stepWeight4 x γ j i k m * cmul (fun p => proxyLoc x j p * r / p) m ≤
      r * recipSum x γ N + highProd x N r := by
  have hrY : (r : ℝ) < proxyCutoff x := by
    have : (r : ℝ) ≤ j := by exact_mod_cast (show r ≤ j by omega)
    linarith [h.j_lt_cutoff]
  have hrj' : (r : ℝ) ≤ j := by exact_mod_cast (show r ≤ j by omega)
  unfold stepWeight4
  split_ifs
  · exact (sum_unstrippedProxy_sq_le h.one_lt h.log_ge h.gamma_pos h.one_le_j h.prodY
      h.cutoff_gt h.cutoff_le_N (Nat.cast_nonneg r) hrj' hrY).trans
      (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg r) (recipSum_nonneg x γ N)))
  · exact (sum_primeWeight_le h.log_ge h.cutoff_gt h.cutoff_le_rpow N (Nat.cast_nonneg r)).trans
      (le_add_of_nonneg_right (highProd_nonneg hrY))
theorem sum_step4_div_le (h: ScaleFacts x γ j N) {r: ℕ} (i: Fin (r + 1)) (k: Fin r) :
    ∑ m ∈ Icc 1 N, stepWeight4 x γ j i k m * cmul (fun p => (p : ℝ)⁻¹) m ≤
      recipSum x γ N + highProd x N 1 := by
  have h1Y : (1 : ℝ) < proxyCutoff x := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast h.one_le_j
    linarith [h.j_lt_cutoff]
  unfold stepWeight4
  split_ifs
  · exact (sum_unstrippedProxy_div_le h.one_lt h.log_ge h.gamma_pos h.one_le_j h.prodY
      h.cutoff_gt h.cutoff_le_N).trans (le_add_of_nonneg_left (recipSum_nonneg x γ N))
  · exact (sum_primeWeight_div_le N).trans (le_add_of_nonneg_right (highProd_nonneg h1Y))
theorem prod_le_pow {r: ℕ} (f: Fin r → ℝ) (hf0: ∀ k, 0 ≤ f k) {Q: ℝ} (hf: ∀ k, f k ≤ Q) :
    ∏ k, f k ≤ Q ^ r := by
  rw [show Q ^ r = ∏ _k : Fin r, Q by rw [prod_const, card_univ, Fintype.card_fin]]
  exact prod_le_prod₀ (fun k _ => hf0 k) fun k _ => hf k
end Factor
noncomputable def bound4 (q : ℝ) (K : ℕ) (CN c E₂ κ CΦ C₂ : ℝ) (M : ℕ → ℝ) (x γ δ : ℝ)
    (A R : ℕ) : ℝ :=
  M 0 * endBound q K CN c E₂ x * (⌊κ * x + 1⌋₊ / Real.log x ^ (3 : ℝ)) *
      (R * recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ R) ^ R +
    (A : ℝ) ^ 2 * (M 0 * (2 ^ (K * inertPerCluster K CN x) * normBound q K CN c E₂ x *
      (C₂ * (κ * x) * Real.log x ^ (-12 : ℝ)))) +
    M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) * endBound q K CN c E₂ x *
      (4 * (κ * x + 1)) * (recipSum x γ ⌊κ * x + 1⌋₊ + highProd x ⌊κ * x + 1⌋₊ 1) ^ R
noncomputable def bound5 (q : ℝ) (K : ℕ) (CN c E₂ κ : ℝ) (M : ℕ → ℝ) (x γ cW SP c₃ : ℝ)
    (K' r : ℕ) : ℝ :=
  M 0 * endBound q K CN c E₂ x * cW * ⌊κ * x + 1⌋₊ * highProd x ⌊κ * x + 1⌋₊ 1 ^ r *
    (2 * cW * K' + 2 * SP * highProd x ⌊κ * x + 1⌋₊ 1 * (Real.log (proxyCutoff x) / c₃) /
      (γ ^ 2 * Real.log x ^ (19 / 10 : ℝ)))
theorem abs_comp_sub_prox0_le {q cw: ℝ} (hq₁: q < 1) {K: ℕ} {CN c Ch Cj κ CΦ C₂ x E₂ δ: ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a))
    (hbox : BoxBound q K c Ch Cj κ C₂ x) (hC₂ : 0 ≤ C₂) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hxκ : κ ≤ x) (hsq : 4 * (κ * x + 1) ≤ x ^ 2) {R : ℕ} (hR : 1 ≤ R)
    (hsf : ScaleFacts x (presieveExponent c Ch x) (R + 1) ⌊κ * x + 1⌋₊)
    (hj2 : ((R + 1 : ℕ) : ℝ) ≤ Cj * logLogLog x + 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {A : ℕ}
    (hA : (⌊κ * x + 1⌋₊ : ℝ) ≤ gridPt x (presieveExponent c Ch x) δ A) :
    |∑ m ∈ Fintype.piFinset (fun _ : Fin (R + 1) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, primeWeight x (presieveExponent c Ch x) (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (R + 1) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (R + 1) (m i)| ≤
      (R + 1) * bound4 q K CN c E₂ κ CΦ C₂ M x (presieveExponent c Ch x) δ A R := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  have hx := hsf.one_lt
  have hxγ : 1 ≤ x ^ γ := Real.one_le_rpow hx.le hsf.gamma_pos.le
  have hSE0 : 0 ≤ endBound q K CN c E₂ x := by
    have := hE.norm_pos
    unfold endBound
    have : 0 < 1 - q := by linarith
    positivity
  have hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 →
      |endpoint q cw K CN x u v B h| ≤ endBound q K CN c E₂ x :=
    fun h h1 hh => abs_endpoint_le hq₁ hE hV h1 hh
  have ha01 := fun m => unstrippedProxy_le_one hx hsf.log_ge hsf.gamma_pos hsf.one_le_j
    hsf.prodY (j := R + 1) m
  have hα : ∀ m, |primeProxyDiff x γ (R + 1) m| ≤ 1 := by
    intro m
    obtain ⟨h0, h1⟩ := ha01 m
    unfold primeProxyDiff
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hαs : ∀ m : ℕ, (m : ℝ) ≤ x ^ γ → primeProxyDiff x γ (R + 1) m = 0 := by
    intro m hm
    unfold primeProxyDiff
    rw [(proxies_eq_zero (j := R + 1) hx hsf.gamma_pos.le hm).1, sub_zero]
    exact ite_eq_right fun h => absurd h.2 (not_lt.2 hm)
  rw [sum_sub_sum_eq_steps]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show ((R : ℝ) + 1) * bound4 q K CN c E₂ κ CΦ C₂ M x γ δ A R =
    ∑ _i : Fin (R + 1), bound4 q K CN c E₂ κ CΦ C₂ M x γ δ A R by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring]
  refine sum_le_sum fun i _ => ?_
  have hstep := abs_single_step_le hE hbox hC₂ hΦ hκ hx hxκ hxγ hsq hSE0 hSE hδ0 hδ1 hA
    hsf.one_le_j hj2 hα hαs hR (stepWeight4 x γ (R + 1) i) (factorWeight_step4 hsf i)
  have hprod2 := prod_le_pow _ (fun k => sum_nonneg fun m _ => mul_nonneg
      ((factorWeight_step4 hsf i k).nonneg m) (cmul_nonneg (fun p _ => by
        have := proxyLoc_nonneg x (R + 1) p; positivity) m))
    (fun k => sum_step4_sq_le hsf rfl i k)
  have hprod1 := prod_le_pow _ (fun k => sum_nonneg fun m _ => mul_nonneg
      ((factorWeight_step4 hsf i k).nonneg m) (cmul_nonneg (fun p _ => by positivity) m))
    (fun k => sum_step4_div_le hsf i k)
  refine le_trans (le_of_eq ?_) (hstep.trans ?_)
  · rfl
  unfold bound4
  have hM0 : 0 ≤ M 0 := (abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)
  have hτ : 0 ≤ M 1 * logLog x ^ (CΦ * 1) * ((3 * δ * (κ * x + 1) + 1) / x) := by
    have := cutoff_deriv_bound_nonneg hΦ 1
    push_cast at this
    have : 0 ≤ κ * x := by positivity
    positivity
  have hL0 : 0 ≤ Real.log x := by linarith [hsf.log_ge]
  have hL3 : 0 ≤ (N : ℝ) / Real.log x ^ (3 : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL0 _)
  have hcard := card_clusterSets_le K (inertPerCluster K CN x)
  have hNb := hE.norm_pos
  have hLr : 0 ≤ Real.log x ^ (-12 : ℝ) := Real.rpow_nonneg hL0 _
  have hC : 0 ≤ C₂ * (κ * x) * Real.log x ^ (-12 : ℝ) :=
    mul_nonneg (mul_nonneg hC₂ (by positivity)) hLr
  gcongr
theorem abs_prox0_sub_prox_le {q cw: ℝ} (hq₁: q < 1) {K: ℕ} {CN c Ch κ CΦ x E₂: ℝ}
    {M : ℕ → ℝ} {Φ : ℝ → ℝ} {k : ℕ} {u v : Fin (k + 1) → ℝ} {B : (Fin k → ℕ) → ℝ}
    (hE : EndpointData q cw K CN x u v B (normBound q K CN c E₂ x))
    (hV : ∀ a : ℝ, 1 / 10 ≤ a → 1 / 2 ≤ harmonicMass (band x a)) (hΦ : IsCutoff κ CΦ M x Φ)
    (hκ : 1 < κ) (hxκ : κ ≤ x) (hκx : κ * x ≤ x ^ 2) {r : ℕ}
    (hsf : ScaleFacts x (presieveExponent c Ch x) (r + 2) ⌊κ * x + 1⌋₊)
    (hγ1 : presieveExponent c Ch x ≤ 1) {c₃ cW SP : ℝ} {K' : ℕ} (hc₃ : 0 < c₃)
    (hlogY : 0 < Real.log (proxyCutoff x))
    (hPiY : c₃ / Real.log (proxyCutoff x) ≤ ∏ p ∈ primesIcc 2 (proxyCutoff x), (1 - (1 : ℝ) / p))
    (hcW : 0 ≤ cW)
    (hcount : ∀ w : ℝ, 0 ≤ w → ∑ m ∈ Icc 1 ⌊κ * x + 1⌋₊,
      (if (m : ℝ) ≤ w then proxyEnv x (presieveExponent c Ch x) (r + 2) m else 0) ≤ cW * w)
    (hSP : ∑ p ∈ candidatePrimes x, Real.log p / p ≤ SP)
    (hK' : Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ 2 ^ K') :
    |∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, unstrippedProxy x (presieveExponent c Ch x) (r + 2) (m i) -
      ∑ m ∈ Fintype.piFinset (fun _ : Fin (r + 2) => Icc 1 ⌊κ * x + 1⌋₊),
        cutPsi Φ (endpoint q cw K CN x u v B) x (∏ i, m i) *
          ∏ i, strippedProxy x (presieveExponent c Ch x) (r + 2) (m i)| ≤
      (r + 2) * bound5 q K CN c E₂ κ M x (presieveExponent c Ch x) cW SP c₃ K' r := by
  set γ := presieveExponent c Ch x
  set N := ⌊κ * x + 1⌋₊
  have hx := hsf.one_lt
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 < κ := by linarith
  have hSE0 : 0 ≤ endBound q K CN c E₂ x := by
    have := hE.norm_pos
    unfold endBound
    have : 0 < 1 - q := by linarith
    positivity
  have hSE : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ x ^ 2 →
      |endpoint q cw K CN x u v B h| ≤ endBound q K CN c E₂ x :=
    fun h h1 hh => abs_endpoint_le hq₁ hE hV h1 hh
  have hΨ0 : ∀ h, N < h → cutPsi Φ (endpoint q cw K CN x u v B) x h = 0 :=
    fun h hh => cutPsi_eq_zero hΦ hx0 hκ0 hh
  have hΨ := abs_cutPsi_le (E := endpoint q cw K CN x u v B) hΦ hx0 hκ0 hκx hxκ hSE0 hSE
  have hδ := sum_abs_delta_le (N := N) (j := r + 2) hx hsf.log_ge hsf.gamma_pos hγ1
    hsf.one_le_j hsf.cutoff_gt hsf.cutoff_le_N hc₃ hlogY hPiY hcount hSP hK'
  rw [sum_sub_sum_eq_steps]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show ((r : ℝ) + 2) * bound5 q K CN c E₂ κ M x γ cW SP c₃ K' r =
    ∑ _i : Fin (r + 1 + 1), bound5 q K CN c E₂ κ M x γ cW SP c₃ K' r by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring]
  refine sum_le_sum fun i _ => ?_
  have hU0 : ∀ k m, 0 ≤ stepWeight5 x γ (r + 2) i k m := by
    intro k m
    unfold stepWeight5
    split_ifs
    · exact (strippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m).1
    · exact (unstrippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m).1
  have hU : ∀ k m, stepWeight5 x γ (r + 2) i k m ≤ proxyEnv x γ (r + 2) m := by
    intro k m
    by_cases h : i.succAbove k < i
    · simp only [stepWeight5, h, ↓reduceIte]
      exact (strippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m).2
    · simp only [stepWeight5, h, ↓reduceIte]
      exact (unstrippedProxy_le hx hsf.log_ge hsf.gamma_pos hsf.one_le_j m).2
  have hstep := abs_strip_step_le hsf.log_ge hsf.gamma_pos hsf.one_le_j hsf.prodY
    hsf.cutoff_gt hsf.cutoff_le_N _ hΨ0 hΨ hcW hcount (stepWeight5 x γ (r + 2) i) hU0 hU
  refine le_trans (le_of_eq ?_) (hstep.trans ?_)
  · rfl
  unfold bound5 highProd
  have hM0 : 0 ≤ M 0 := (abs_nonneg _).trans (by simpa using hΦ.2.2.2 0 0)
  have hP1 : 0 ≤ ∏ p ∈ primesIoc (proxyCutoff x) N, (1 - (1 : ℝ) / p)⁻¹ :=
    highProd_nonneg (by
      have : (1 : ℝ) < proxyCutoff x := by
        have := hsf.j_lt_cutoff
        have : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
        linarith
      exact this)
  exact mul_le_mul_of_nonneg_left hδ (by positivity)
end Erdos408.TypeII
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups}
theorem zeroBirthBatch_perm {g: P.Group} {b: ℕ} (p: Fin b → P.Prime g)
    (sigma : Equiv.Perm (Fin b)) :
    zeroBirthBatch (fun i => p (sigma i)) = zeroBirthBatch p := by
  unfold zeroBirthBatch
  exact Multiset.coe_eq_coe.mpr (sigma.ofFn_comp_perm (fun i => (⟨p i, 0⟩ : P.Particle g)))
def reorderGhostChoice {M: ℕ} {s t: P.MemoryState M} (c: GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) : GhostChoice s t :=
  ⟨c.1, c.2.1, fun g i => c.2.2 g (sigma g i)⟩
theorem reorderGhostChoice_valid {M: ℕ} {s t: P.MemoryState M} (c: GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) :
    ghostChoiceValid (reorderGhostChoice c sigma) ↔ ghostChoiceValid c := by
  unfold ghostChoiceValid reorderGhostChoice
  simp only [zeroBirthBatch_perm]
theorem reorderGhostChoice_weight (F: FixedData) (n: ℕ) (rho: ℝ)
    (i : Fin (n + 1)) {M : ℕ} {s t : P.MemoryState M} (c : GhostChoice s t)
    (sigma : (g : P.BigGroup) → Equiv.Perm (Fin (c.2.1 g).val)) :
    ghostChoiceWeight F n rho i (reorderGhostChoice c sigma) =
      ghostChoiceWeight F n rho i c := by
  unfold ghostChoiceWeight reorderGhostChoice
  apply Finset.prod_congr rfl
  intro g _
  congr 1
  exact Equiv.prod_comp (sigma g) (fun h => tiltedMu F P n g.val (c.2.2 g h))
theorem reorderGhostChoice_injective {M: ℕ} {s t: P.MemoryState M}
    (c : GhostChoice s t) (hp : ∀ g, Function.Injective (c.2.2 g)) :
    Function.Injective (reorderGhostChoice c) := by
  intro sigma tau he
  have hbatch : (fun g i => c.2.2 g (sigma g i)) =
      (fun g i => c.2.2 g (tau g i)) := by
    have hs := (Prod.mk.inj he).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  funext g
  apply Equiv.ext
  intro i
  exact hp g (congrFun (congrFun hbatch g) i)

end Erdos821.S2Core
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
namespace MemoryHistory
variable {A: Model F P J m} {n: ℕ} (H: MemoryHistory A n)
abbrev BatchOrders := (i: Fin (n + 1)) →
  (g : P.BigGroup) → Equiv.Perm (Fin ((H.ghost i).2.1 g).val)
def reorderBatches (sigma: H.BatchOrders): MemoryHistory A n where
  before := H.before
  after := H.after
  ghost := fun i => reorderGhostChoice (H.ghost i) (sigma i)
  edge := H.edge
theorem reorderBatches_valid (sigma: H.BatchOrders) :
    (H.reorderBatches sigma).Valid ↔ H.Valid := by
  simp only [Valid, reorderBatches, reorderGhostChoice_valid]
theorem reorderBatches_weight (rho theta: ℝ) (sigma: H.BatchOrders) :
    (H.reorderBatches sigma).Weight rho theta = H.Weight rho theta := by
  simp only [Weight, reorderBatches, reorderGhostChoice_weight]
theorem reorderBatches_birthValues (sigma: H.BatchOrders) :
    (H.reorderBatches sigma).birthValues = H.birthValues := by
  have hg (i : Fin (n + 1)) :
      (H.reorderBatches sigma).ghostBirthValues i = H.ghostBirthValues i := by
    dsimp only [ghostBirthValues, reorderBatches, reorderGhostChoice]
    apply Finset.sum_congr rfl
    intro g _
    exact Equiv.sum_comp (sigma i g) (fun h => ({((H.ghost i).2.2 g h).val} : Multiset ℕ))
  unfold birthValues
  rw [Finset.sum_congr rfl (fun i _ => hg i)]
  rfl
theorem reorderBatches_distinct (sigma: H.BatchOrders) :
    (H.reorderBatches sigma).DistinctBirths ↔ H.DistinctBirths := by
  unfold DistinctBirths
  rw [H.reorderBatches_birthValues]
theorem reorderBatches_projection (sigma: H.BatchOrders) :
    (H.reorderBatches sigma).toResiduePath = H.toResiduePath := rfl
theorem reorderBatches_injective
    (hp : ∀ i g, Function.Injective ((H.ghost i).2.2 g)) :
    Function.Injective H.reorderBatches := by
  intro sigma tau he
  let pack (K : MemoryHistory A n) :
      Σ b : Fin (n + 1) → P.MemoryState (J + F.ell),
        Σ a : Fin (n + 1) → P.MemoryState (J + F.ell),
          (i : Fin (n + 1)) → GhostChoice (b i) (a i) :=
    ⟨K.before, K.after, K.ghost⟩
  have hpack := congrArg pack he
  have ha := eq_of_heq (Sigma.mk.inj_iff.mp hpack).2
  have hg := eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  funext i
  apply reorderGhostChoice_injective (H.ghost i) (hp i)
  exact congrFun hg i
theorem batchOrders_card :
    Fintype.card H.BatchOrders =
      ∏ i : Fin (n + 1), ∏ g : P.BigGroup, ((H.ghost i).2.1 g).val.factorial := by
  simp [BatchOrders, Fintype.card_pi, Fintype.card_perm]
theorem reorderBatches_weight_sum (rho theta: ℝ) :
    (∑ sigma : H.BatchOrders, (H.reorderBatches sigma).Weight rho theta) =
      ((∏ i : Fin (n + 1), ∏ g : P.BigGroup,
        ((H.ghost i).2.1 g).val.factorial : ℕ) : ℂ) * H.Weight rho theta := by
  simp only [H.reorderBatches_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    H.batchOrders_card]
end MemoryHistory
end Erdos821.S2Core
end
end

section
noncomputable section
namespace Erdos821.S2Core
open Erdos821.Blueprint.Graph
def SpanBirthTask: Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (Q : ResiduePath A n) (S : LifespanAssignment P n),
    Q.Valid → ∀ hS : Q.lifespanValid S,
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, ¬ (p.val : ℤ) ∣ A.k) →
    ∀ y : P.SmallResidues, (Q.reconstructedHistory S hS y).DistinctBirths
end Erdos821.S2Core
end
end

section
namespace Erdos408.TypeII
open Finset Real Filter
theorem recipSum_le {E x γ: ℝ} {N: ℕ}
    (hE : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (h2 : 2 ≤ x ^ γ) (hN : x ^ γ ≤ N) (hEγ : E ≤ Real.log (x ^ γ)) :
    recipSum x γ N ≤ Real.log (Real.log N / Real.log (x ^ γ)) + 1 := by
  have h := hE _ _ h2 hN
  rw [abs_le] at h
  have hl : 0 < Real.log (x ^ γ) := Real.log_pos (by linarith)
  have : E / Real.log (x ^ γ) ≤ 1 := (div_le_one hl).2 hEγ
  unfold recipSum
  linarith [h.2]
theorem highProd_le {E x: ℝ} {N: ℕ} {ρ: ℝ} (hρ: 0 ≤ ρ)
    (hE : ∀ y z : ℝ, 2 ≤ y → y ≤ z →
      |∑ p ∈ primesIoc y z, (1 : ℝ) / p - Real.log (Real.log z / Real.log y)| ≤ E / Real.log y)
    (h2 : 2 ≤ proxyCutoff x) (hρY : 2 * ρ ≤ proxyCutoff x) (hN : proxyCutoff x ≤ N)
    (hEY : E ≤ Real.log (proxyCutoff x)) :
    highProd x N ρ ≤
      Real.exp (2 * ρ * (Real.log (Real.log N / Real.log (proxyCutoff x)) + 1)) := by
  unfold highProd
  have hY0 : 0 < proxyCutoff x := by linarith
  have hpos : ∀ p ∈ primesIoc (proxyCutoff x) N, (0 : ℝ) < p := fun p hp => by
    have := (mem_primesIoc.1 hp).2.1
    linarith
  refine (prod_inv_one_sub_le_exp (primesIoc (proxyCutoff x) N) (fun p : ℕ => ρ / (p : ℝ))
    (fun p hp => div_nonneg hρ (hpos p hp).le) fun p hp => ?_).trans ?_
  · have := (mem_primesIoc.1 hp).2.1
    rw [div_le_iff₀ (by linarith)]; linarith
  · apply Real.exp_le_exp.2
    have h := hE _ _ h2 hN
    rw [abs_le] at h
    have hl : 0 < Real.log (proxyCutoff x) := Real.log_pos (by linarith)
    have : E / Real.log (proxyCutoff x) ≤ 1 := (div_le_one hl).2 hEY
    have hρs : ∑ i ∈ primesIoc (proxyCutoff x) N, ρ / (i : ℝ) =
        ρ * ∑ i ∈ primesIoc (proxyCutoff x) N, (1 : ℝ) / i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [hρs]
    have hsum : ∑ p ∈ primesIoc (proxyCutoff x) N, (1 : ℝ) / p ≤
        Real.log (Real.log N / Real.log (proxyCutoff x)) + 1 := by linarith [h.2]
    nlinarith
theorem cube_bounds {s: ℝ} (hs: 0 ≤ s): s + 1 ≤ 2 * (s ^ 3 + 1) ∧
    (s + 1) ^ 3 ≤ 4 * (s ^ 3 + 1) ∧ s ^ 2 + 1 ≤ 2 * (s ^ 3 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  · nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1))]
  · nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1))]
theorem poly_le {s R b: ℝ} (hs: 0 ≤ s) (hR: 0 ≤ R) (hb: 0 ≤ b) (hRb: R ≤ b * (s + 1)) :
    R + 2 * R ^ 2 * (25 * s + 2) ≤ (2 * b + 216 * b ^ 2) * (s ^ 3 + 1) := by
  obtain ⟨h1, h2, -⟩ := cube_bounds hs
  have hR2 : R ^ 2 ≤ b ^ 2 * (s + 1) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hR hRb 2
  have h3 : (s + 1) ^ 2 * (25 * s + 2) ≤ 27 * (s + 1) ^ 3 := by nlinarith
  have hA : R ≤ 2 * b * (s ^ 3 + 1) := by nlinarith
  have hB : 2 * R ^ 2 * (25 * s + 2) ≤ 216 * b ^ 2 * (s ^ 3 + 1) := by
    calc 2 * R ^ 2 * (25 * s + 2) ≤ 2 * (b ^ 2 * (s + 1) ^ 2) * (25 * s + 2) := by gcongr
      _ = 2 * b ^ 2 * ((s + 1) ^ 2 * (25 * s + 2)) := by ring
      _ ≤ 2 * b ^ 2 * (27 * (s + 1) ^ 3) := by gcongr
      _ ≤ 2 * b ^ 2 * (27 * (4 * (s ^ 3 + 1))) := by gcongr
      _ = 216 * b ^ 2 * (s ^ 3 + 1) := by ring
  linarith
end Erdos408.TypeII
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
