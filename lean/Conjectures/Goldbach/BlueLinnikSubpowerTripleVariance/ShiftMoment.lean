import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.PrimeTuple

/- TupleSite -/
section

/-! Integral periods and restriction of a weight to a residue class. -/
namespace GBLin

def tupleH (M d : ℕ) {m : ℕ} (a : Fin d) (i : Fin m) : ℕ :=
  2^(a.val + 1) * (2^(d * i.val) - 1) / M

def tupleSite {T : ℕ} [NeZero T] (M r : ℕ) (s : ℤ → ℝ) (t : ZMod T) : ℝ :=
  s ((r:ℤ) + (t.val:ℤ)*M)

end GBLin

end

/- TupleOrderDefs -/
section

/-! A finite form of the weighted reciprocal-order bound for the
conditional powers of two, and their two independent shifts. -/
namespace GBLin
open Finset

def TupleOrder (d M : ℕ) (A C : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ ¬ p ∣ M) →
    (∑ t ∈ s.powerset, (∏ p ∈ t, A / (p : ℝ)) /
      (orderOf ((2 : ZMod (∏ p ∈ t, p)) ^ d) : ℝ)) ≤ C

def tupleShift (d a b : ℕ) {m : ℕ} (i : Fin m × Fin m) : ℤ :=
  (2 : ℤ) ^ (a + d * i.1.val) + (2 : ℤ) ^ (b + d * i.2.val)

end GBLin

end

/- TupleShiftCount -/
section

/-! Binary sums have at most two ordered representations. After fixing
one index, divisibility picks at most one residue class of the other. -/
namespace GBLin
open Finset
open scoped BigOperators

namespace TupleShift

private theorem sorted_unique {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l)
    (he : (2 : ℤ)^i + 2^j = 2^k + 2^l) : i = k ∧ j = l := by
  have bnd (x y z : ℕ) (h : x ≤ y) (ht : y < z) :
      (2 : ℤ)^x + 2^y ≤ 2^z := by
    calc
      _ ≤ (2 : ℤ)^y + 2^y := add_le_add_left (pow_le_pow_right₀ (by norm_num) h) _
      _ = (2 : ℤ)^(y+1) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ht
  have hj : j = l := by
    rcases lt_trichotomy j l with h|h|h
    · have := bnd i j l hij h
      linarith only [this, he, show (0:ℤ) < 2^k by positivity]
    · exact h
    · have := bnd k l j hkl h
      linarith only [this, he, show (0:ℤ) < 2^i by positivity]
  subst l
  exact ⟨(pow_right_strictMono₀ (by norm_num : (1:ℤ) < 2)).injective
    (add_right_cancel he), rfl⟩

theorem fibres {d m : ℕ} (hd : 0 < d) (a b : ℕ) (v : ℤ) :
    (univ.filter fun i : Fin m × Fin m => tupleShift d a b i = v).card ≤ 2 := by
  let S := univ.filter fun i : Fin m × Fin m => tupleShift d a b i = v
  let P := fun i : Fin m × Fin m => a + d*i.1.val ≤ b + d*i.2.val
  have h (x y : Fin m × Fin m) (hx : x ∈ S) (hy : y ∈ S)
      (hp : P x ↔ P y) : x = y := by
    have e := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    unfold tupleShift at e
    have hxy : a+d*x.1.val = a+d*y.1.val ∧ b+d*x.2.val = b+d*y.2.val := by
      by_cases he : P x
      · exact sorted_unique he (hp.mp he) e
      · have he' := mt hp.mpr he
        rw [add_comm, add_comm ((2:ℤ)^(a+d*y.1.val))] at e
        exact (sorted_unique (le_of_not_ge he) (le_of_not_ge he') e).symm
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hxy.1)))
      (Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hxy.2)))
  have hp : (S.filter P).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨xs,xp⟩ := mem_filter.mp hx
    obtain ⟨ys,yp⟩ := mem_filter.mp hy
    exact h x y xs ys (iff_of_true xp yp)
  have hn : (S.filter (fun i => ¬P i)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨xs,xp⟩ := mem_filter.mp hx
    obtain ⟨ys,yp⟩ := mem_filter.mp hy
    exact h x y xs ys (iff_of_false xp yp)
  change S.card ≤ 2
  rw [← card_filter_add_card_filter_not P]
  exact add_le_add hp hn

private theorem index_div {m q : ℕ} (hq : 0 < q) (hc : Nat.Coprime 2 q)
    (d a : ℕ) (z : ℤ) :
    (univ.filter fun i : Fin m => q ∣ ((2 : ℤ)^(a + d*i.val) + z).natAbs).card ≤
      m / orderOf ((2 : ZMod q)^d) + 1 := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu : IsUnit (2 : ZMod q) := by simpa using (ZMod.isUnit_iff_coprime 2 q).mpr hc
  let r := orderOf ((2 : ZMod q)^d)
  have eqv (i : Fin m) (hi : q ∣ ((2 : ℤ)^(a + d*i.val) + z).natAbs) :
      (2 : ZMod q)^a * ((2 : ZMod q)^d)^i.val + (z : ZMod q) = 0 := by
    have he : (q : ℤ) ∣ (2 : ℤ)^(a + d*i.val) + z :=
      Int.natAbs_dvd_natAbs.mp (by simpa using hi)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add, pow_mul]
      using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr he
  rw [← card_range (m / orderOf ((2 : ZMod q)^d) + 1)]
  refine card_le_card_of_injOn (fun i : Fin m => i.val / r) ?_ ?_
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  intro i hi j hj ht
  have he := (hu.pow a).mul_right_inj.mp
    (add_right_cancel ((eqv i (mem_filter.mp hi).2).trans (eqv j (mem_filter.mp hj).2).symm))
  have hrem : i.val % r = j.val % r := (hu.pow d).isOfFinOrder.pow_eq_pow_iff_modEq.mp he
  apply Fin.ext
  change i.val / r = j.val / r at ht
  calc
    _ = i.val % r + r*(i.val / r) := (Nat.mod_add_div _ _).symm
    _ = j.val % r + r*(j.val / r) := by rw [hrem, ht]
    _ = _ := Nat.mod_add_div _ _

theorem divisibility {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hc : Nat.Coprime 2 q)
    (d a b : ℕ) (z : ℤ) :
    (𝔼 i : Fin m × Fin m, if q ∣ (tupleShift d a b i - z).natAbs then (1 : ℝ) else 0) ≤
      1 / (orderOf ((2 : ZMod q)^d) : ℝ) + 1 / (m : ℝ) := by
  let r := orderOf ((2 : ZMod q)^d)
  have hm' : (0 : ℝ) < m := by positivity
  have hrow (x : Fin m) :
      (∑ y : Fin m, if q ∣ (tupleShift d a b (x,y) - z).natAbs then (1 : ℝ) else 0) ≤
        (m : ℝ) / r + 1 := by
    simp only [tupleShift, show ∀ y : ℤ, (2:ℤ)^(a+d*x.val)+y-z =
      y + ((2:ℤ)^(a+d*x.val)-z) from fun y => by ring, sum_boole]
    refine le_trans (Nat.cast_le.mpr (index_div hq hc d b ((2:ℤ)^(a+d*x.val)-z))) ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left Nat.cast_div_le _
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, div_le_iff₀ (by positivity)]
  refine (sum_le_sum (fun x _ => hrow x)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (m : ℝ) * ((m : ℝ) / r + 1) = (1 / (r:ℝ) + 1 / m) * (m * (m:ℝ))
  field_simp

end TupleShift

theorem tupleShift_atom {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (a b : ℕ)
    (i : Fin m × Fin m) :
    (𝔼 j : Fin m × Fin m, if tupleShift d a b j = tupleShift d a b i then (1:ℝ) else 0) ≤ 2 / (m:ℝ)^2 := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, ← sq]
  have hc := TupleShift.fibres (m := m) hd a b (tupleShift d a b i)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end GBLin

end

/- TupleShiftEuler -/
section

/-! A weak elementary Euler product estimate, with enough slack to pay
for the one incomplete period of each exponent progression. -/
namespace GBLin.TupleShift
open Finset Filter

private theorem log_factorial (n : ℕ) :
    (∑ p ∈ n.factorial.primeFactors, (n.factorial.factorization p : ℝ) *
      Real.log (p : ℝ)) ≤ n * Real.log (n : ℝ) := by
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Nat.cast_le.mpr (Nat.factorial_le_pow n))
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos n).ne'] at h
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos
    positivity), Nat.cast_pow, Real.log_pow] at h
  simpa only [Nat.cast_pow, Real.log_pow] using h

private theorem floor_lower {p n : ℕ} (hp : p.Prime) (hle : p ≤ n) :
    (n : ℝ) / p ≤ 2 * (n.factorial.factorization p : ℝ) := by
  have hpos := hp.pos
  have hk : 1 ≤ n / p := (Nat.le_div_iff_mul_le hpos).mpr (by simpa)
  have he : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using (single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩))
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ n hpos).le.trans
    (show p * (n / p + 1) ≤ 2 * n.factorial.factorization p * p by
      rw [mul_comm p]
      exact Nat.mul_le_mul_right p (by omega))

/-- A weak upper estimate without invoking a prime number theorem. -/
theorem log_primes {s : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n) :
    (∑ p ∈ s, Real.log (p : ℝ) / p) ≤ 2 * Real.log (n : ℝ) := by
  have hm : s ⊆ n.factorial.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1, Nat.dvd_factorial (hs p hp).1.pos
      (hs p hp).2, (Nat.factorial_pos _).ne'⟩
  have ha := (sum_le_sum_of_subset_of_nonneg (f := fun p =>
      (n.factorial.factorization p : ℝ) * Real.log p) hm (by
    intro p hp _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))).trans (log_factorial n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [Finset.mul_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (show 2 * (n * Real.log (n:ℝ)) = n * (2 * Real.log (n:ℝ)) by ring))
  rw [Finset.mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr, hle⟩ := hs p hp
  have he := mul_le_mul_of_nonneg_right (floor_lower hpr hle)
    (Real.log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ) ≤ p))
  rw [mul_assoc] at he
  refine le_trans ?_ he
  exact le_of_eq (by ring)

/-- The small-prime Euler product for a fixed exponent is eventually at
most the length of the progression, uniformly over all prime subsets. -/
theorem small_product (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≤ m^2) →
      (∏ p ∈ s, (1 + A / (p:ℝ))) ≤ m := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨L, hL⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (8*A))
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop (2 * L * A)] with m hm hlog
  intro s hs
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hterm (p : ℕ) (hp : p ∈ s) :
      A / p ≤ (if p < L then A else 0) + (Real.log p / p) / 8 := by
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).1.one_le
    have hpp : (0:ℝ) < p := zero_lt_one.trans_le hp'
    split
    · exact (div_le_self hA hp').trans
        (le_add_of_nonneg_right (div_nonneg (div_nonneg (Real.log_nonneg hp') hpp.le) (by norm_num)))
    · rename_i h
      rw [zero_add, le_div_iff₀ (by norm_num : (0:ℝ)<8), div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hpp.le
      rw [mul_comm]
      exact hL p (le_of_not_gt h)
  have hcard : (s.filter (· < L)).card ≤ L :=
    (card_le_card (show s.filter (· < L) ⊆ range L from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range L)
  have hc : (∑ p ∈ s, if p < L then A else 0) ≤ (L:ℝ) * A := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hA
  have hlarge := log_primes (n := m^2) (by positivity) hs
  rw [Nat.cast_pow, Real.log_pow] at hlarge
  have hb : (∑ p ∈ s, A / (p:ℝ)) ≤ Real.log (m:ℝ) := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, ← sum_div]
    norm_num at hlarge
    linarith only [hlarge, hc, hlog]
  refine le_trans ?_ ((Real.exp_le_exp.mpr hb).trans_eq (Real.exp_log hm'))
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem local_pow {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (1 + 2 / (p:ℝ))^k ≤ 1 + (3^k-1) / (p:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have h : (0:ℝ) ≤ 3^k-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have he : 1 + 2 / (p:ℝ) ≤ 3 := by
      have := div_le_self (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast hp : (1:ℝ) ≤ p)
      linarith
    apply (mul_le_mul_of_nonneg_right ih (by positivity : (0:ℝ) ≤ 1 + 2/p)).trans
    rw [add_mul, one_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
      (div_nonneg h (Nat.cast_nonneg p)))).trans_eq ?_
    ring

private theorem prime_count {n N : ℕ} (hn : n ≤ 2^N) :
    n.primeFactors.card ≤ N := by
  by_cases hn0 : n = 0
  · simp [hn0]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := hn

private theorem large_product {N : ℕ} (hN : 0 < N) (s : Finset ℕ)
    (hc : s.card ≤ N) (hs : ∀ p ∈ s, N < p) :
    (∏ p ∈ s, (1 + 2 / (p:ℝ))) ^ 24 ≤ Real.exp 48 := by
  have h : (∑ p ∈ s, 2 / (p:ℝ)) ≤ 2 := by
    calc
      _ ≤ ∑ _p ∈ s, 2 / (N:ℝ) := sum_le_sum fun p hp =>
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (hs p hp).le)
      _ ≤ (N:ℝ) * (2 / N) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
      _ = _ := by field_simp
  have hl : (∏ p ∈ s, (1 + 2 / (p:ℝ))) ≤ Real.exp 2 := by
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    rw [Real.exp_sum]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p _
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (prod_nonneg (fun _ _ => by positivity)) hl 24).trans_eq ?_
  rw [← Real.exp_nat_mul]
  norm_num

theorem split_primes {M n N : ℕ} (hN : 0 < N) (hn : n ≤ 2^N) :
    (∏ p ∈ n.primeFactors.filter (fun p => ¬p ∣ M), (1 + 2 / (p:ℝ)))^24 ≤
      Real.exp 48 * ∏ p ∈ n.primeFactors.filter (fun p => ¬p ∣ M ∧ p ≤ N),
        (1 + (3^24 - 1) / (p:ℝ)) := by
  let s := n.primeFactors.filter (fun p => ¬ p ∣ M)
  have hL := large_product hN (s.filter (fun p => ¬p ≤ N))
    ((card_filter_le _ _).trans ((card_filter_le _ _).trans (prime_count hn)))
    (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ N), mul_pow, mul_comm]
  refine mul_le_mul hL ?_ (by positivity) (Real.exp_pos _).le
  rw [← prod_pow, filter_filter]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp => local_pow (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le 24)

end GBLin.TupleShift

end

/- TupleShift -/
section

/-! Uniform control of the singular factors of two independent dyadic
translations, conditional only on a finite reciprocal-order estimate. -/
namespace GBLin
open Finset Filter
open scoped BigOperators

namespace TupleShift

noncomputable section

private def cut (M N : ℕ) : Finset ℕ := (Nat.primesLE N).filter (fun p => ¬ p ∣ M)
private def modulus (t : Finset ℕ) := ∏ p ∈ t, p
private def weight (t : Finset ℕ) : ℝ := ∏ p ∈ t, ((3:ℝ)^24 - 1) / p
private def term (t : Finset ℕ) (z : ℤ) : ℝ :=
  weight t * if modulus t ∣ z.natAbs then 1 else 0

private theorem weight_nn (t : Finset ℕ) : 0 ≤ weight t :=
  prod_nonneg fun _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg _)

private theorem pointwise {M N : ℕ} (hN : 0 < N) (z : ℤ) (hz : z.natAbs ≤ 2^N) :
    tupleLoss M z ^ 24 ≤ Real.exp 48 * ∑ t ∈ (cut M N).powerset, term t z := by
  refine (split_primes hN hz).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  let s := z.natAbs.primeFactors.filter (fun p => ¬ p ∣ M ∧ p ≤ N)
  have hsub : s ⊆ cut M N := by
    intro p hp
    obtain ⟨hp',hM,hN'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hN',Nat.prime_of_mem_primeFactors hp'⟩, hM⟩
  rw [prod_one_add]
  refine le_trans (b := ∑ t ∈ s.powerset, term t z) ?_
    (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hsub) (fun t _ _ =>
      mul_nonneg (weight_nn t) (by split <;> norm_num)))
  refine sum_le_sum fun t ht => ?_
  have hd : modulus t ∣ z.natAbs :=
    (prod_dvd_prod_of_subset t z.natAbs.primeFactors id
      ((mem_powerset.mp ht).trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd _)
  rw [term, ite_eq_left hd, mul_one]
  exact le_rfl

private theorem term_avg {m d M : ℕ} {C : ℝ} (hm : 0 < m) (hM : 2 ∣ M)
    (ho : TupleOrder d M (3^24-1) C)
    (hsmall : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ≤ m^2) →
      (∏ p ∈ s, (1 + ((3:ℝ)^24 - 1) / (p:ℝ))) ≤ (m:ℝ))
    (a b : ℕ) (z : ℤ) :
    (𝔼 i : Fin m × Fin m, ∑ t ∈ (cut M (m^2)).powerset,
      term t (tupleShift d a b i-z)) ≤ C+1 := by
  let s := cut M (m^2)
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ ¬ p ∣ M :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hq (t : Finset ℕ) (ht : t ∈ s.powerset) :
      0 < modulus t ∧ Nat.Coprime 2 (modulus t) := by
    refine ⟨prod_pos (fun p hp => (hs p (mem_powerset.mp ht hp)).1.pos), ?_⟩
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpr,hnd⟩ := hs p (mem_powerset.mp ht hp)
    apply Nat.coprime_primes Nat.prime_two hpr |>.mpr
    intro he
    exact hnd (he ▸ hM)
  have hsmall' : (∑ t ∈ s.powerset, weight t / m) ≤ 1 := by
    rw [← sum_div, div_le_iff₀ (by positivity : (0:ℝ) < m), one_mul]
    have hv := hsmall s (fun p hp => ⟨(hs p hp).1,
       (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩)
    rwa [prod_one_add] at hv
  rw [expect_sum_comm]
  refine le_trans ?_ (add_le_add (ho s hs) hsmall')
  rw [← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hq0,hcq⟩ := hq t ht
  unfold term
  rw [← mul_expect]
  refine (mul_le_mul_of_nonneg_left (divisibility hm hq0 hcq d a b z)
    (weight_nn t)).trans_eq ?_
  rw [mul_add, mul_one_div, mul_one_div]
  rfl

private theorem size {d m a b : ℕ} (hm : d+2 ≤ m) (ha : a ≤ d) (hb : b ≤ d)
    (x y : Fin m × Fin m) :
    (tupleShift d a b x - tupleShift d a b y).natAbs ≤ 2^(m^2) := by
  have hv (i : Fin m) (c : ℕ) (hc : c ≤ d) :
      ((2:ℤ)^(c+d*i.val)).natAbs ≤ 2^(d*m) := by
    have he : c+d*i.val ≤ d*m := by
      have hl := Nat.mul_le_mul_left d (show i.val+1 ≤ m from i.isLt)
      rw [mul_add, mul_one] at hl
      omega
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hp (t : Fin m × Fin m) : (tupleShift d a b t).natAbs ≤ 2^(d*m+1) := by
    rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hv t.1 a ha) (hv t.2 b hb))
  refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hp x) (hp y)).trans ?_)
  rw [← mul_two, ← pow_succ]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hl := Nat.mul_le_mul_right m hm
  rw [add_mul, ← sq] at hl
  omega

theorem mean {d M : ℕ} {C : ℝ} (hM : 2 ∣ M) (ho : TupleOrder d M (3^24-1) C) :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ i : Fin m × Fin m,
      (𝔼 j : Fin m × Fin m, tupleLoss M (tupleShift d a b j-tupleShift d a b i)^24)
        ≤ Real.exp 48 * (C+1) := by
  filter_upwards [eventually_ge_atTop (d+2), small_product ((3:ℝ)^24-1) (by norm_num)]
    with m hm hs
  intro a b ha hb i
  have hm' : 0 < m := by omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (term_avg hm' hM ho hs a b (tupleShift d a b i))
    (Real.exp_pos 48).le)
  rw [mul_expect]
  exact expect_le_expect fun j _ => pointwise (by positivity) _ (size hm ha hb j i)

end
end TupleShift

theorem TupleOrder.one_le {d M : ℕ} {A C : ℝ} (ho : TupleOrder d M A C) : 1 ≤ C := by
  have h := ho ∅ (by simp)
  have hu : (2 : ZMod 1)^d = 1 := Subsingleton.elim _ _
  simp at h
  change ((orderOf ((2:ZMod 1)^d)):ℝ)⁻¹ ≤ C at h
  simpa [hu] using h

theorem TupleOrder.one_le_cost {d M : ℕ} {A C : ℝ} (ho : TupleOrder d M A C) :
    1 ≤ Real.exp 48 * (C+1) :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (by linarith [ho.one_le])

theorem tupleShift_loss {d M : ℕ} {C : ℝ} (_hd : 0 < d) (hM : 2 ∣ M)
    (ho : TupleOrder d M (3^24-1) C) :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, a ≤ d → b ≤ d → ∀ i : Fin m × Fin m,
      (𝔼 j : Fin m × Fin m, if tupleShift d a b j = tupleShift d a b i then (0:ℝ)
        else tupleLoss M (tupleShift d a b j - tupleShift d a b i)^24) ≤ Real.exp 48 * (C+1) := by
  filter_upwards [TupleShift.mean hM ho] with m h
  intro a b ha hb i
  refine le_trans ?_ (h a b ha hb i)
  refine expect_le_expect fun j _ => ?_
  split
  · exact pow_nonneg (tupleLoss_nonneg _ _) _
  · exact le_rfl

/-- Both estimates are invariant under translations and reversal. -/
theorem tupleShift_bounds {d M : ℕ} {C : ℝ} (hd : 0 < d) (hM : 2 ∣ M)
    (ho : TupleOrder d M (3^24-1) C) :
    ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ, a ≤ d → b ≤ d →
      ∀ h : Fin m × Fin m → ℤ,
      (∀ x y, (h x - h y).natAbs = (tupleShift d a b x - tupleShift d a b y).natAbs) →
      (∀ i, (𝔼 j, if h j = h i then (1:ℝ) else 0) ≤ 2/(m:ℝ)^2) ∧
      (∀ i, (𝔼 j, if h j = h i then (0:ℝ) else tupleLoss M (h j - h i)^24) ≤
        Real.exp 48 * (C+1)) := by
  filter_upwards [eventually_ge_atTop 1, tupleShift_loss hd hM ho] with m hm hh
  intro a b ha hb h he
  have heq (x y : Fin m × Fin m) : h x = h y ↔ tupleShift d a b x = tupleShift d a b y := by
    rw [← sub_eq_zero, ← Int.natAbs_eq_zero, he, Int.natAbs_eq_zero, sub_eq_zero]
  have hel (x y : Fin m × Fin m) : tupleLoss M (h x - h y) =
      tupleLoss M (tupleShift d a b x - tupleShift d a b y) := by rw [tupleLoss,tupleLoss,he]
  constructor
  · intro i
    simp only [heq]
    exact tupleShift_atom hd hm a b i
  · intro i
    simp only [heq,hel]
    exact hh a b ha hb i

end GBLin

end

/- TupleShiftFourth -/
section

/-! A uniform fourth-moment bound for the two conditional translations. -/
namespace GBLin
open Finset Filter
open scoped BigOperators

theorem tupleShift_fourth :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d M : ℕ) (C : ℝ), 0 < d → 0 < M → 2 ∣ M →
      TupleOrder d M (3^24-1) C →
      ∀ᶠ N : ℕ in atTop, ∀ (s : ℤ → ℝ),
      (∀ z, 0 ≤ s z) →
      (∀ z, s z ≠ 0 → z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
        s z ≤ ((M.totient:ℝ) / M) * Real.log N) →
      ∀ (m : ℕ), 2 * Real.log N ≤ (m:ℝ)^2 →
      ∀ (a b : ℕ), a ≤ d → b ≤ d →
      ∀ (h : Fin m × Fin m → ℤ),
      (∀ x y, (h x - h y).natAbs = (tupleShift d a b x - tupleShift d a b y).natAbs) →
      ∀ (z : ℤ) (n : ℕ), M*n ≤ 4*N →
      (M:ℝ) / N * (∑ t ∈ range n, (𝔼 i, s (z + (t:ℤ)*M + h i))^4) ≤
        K * (4 + 3*(Real.exp 48 * (C+1)))^4 := by
  obtain ⟨K, hK, h⟩ := tuple_fourth
  refine ⟨K, hK, fun d M C hd hM h2 ho => ?_⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (tupleShift_bounds hd h2 ho)
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h M hM, ht.eventually (eventually_ge_atTop (((m₀:ℝ)+1)^2))]
    with N hs hN
  intro s hs0 hs1 m hm a b ha hb f hf
  have hm' : m₀ < m := by
    by_contra! he
    have he' : (m:ℝ) ≤ m₀ := by exact_mod_cast he
    have hb' := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)) he' 2
    nlinarith [Nat.cast_nonneg (α := ℝ) m₀]
  have hm1 : 0 < m := by omega
  let : NeZero m := ⟨hm1.ne'⟩
  obtain ⟨hatom,hloss⟩ := hm₀ m hm'.le a b ha hb f hf
  refine hs s hs0 hs1 f (2/(m:ℝ)^2) _ (by positivity) ho.one_le_cost ?_ hatom hloss
  rw [← mul_div_assoc, div_le_one (by positivity), mul_comm]
  exact hm

end GBLin

end

/- TuplePeriodic -/
section

/-! A pair of elementary translations crosses at most one period. For a
nonnegative weight one can retain both adjacent integer representatives. -/
namespace GBLin
open Finset Filter
open scoped BigOperators

namespace TuplePeriodic

variable {T M d m : ℕ} [NeZero T]

private theorem lifted (t : ZMod T) (k : ℕ) (hk : k ≤ T) :
    ((t - (k : ZMod T)).val : ℤ) = (t.val:ℤ) - k ∨
    ((t - (k : ZMod T)).val : ℤ) = (t.val:ℤ) + T - k := by
  have ht := t.val_lt
  by_cases h : k ≤ t.val
  · left
    have he : t - (k : ZMod T) = ((t.val - k : ℕ) : ZMod T) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast_of_lt (by omega), Nat.cast_sub h]
  · right
    have hu : k ≤ t.val + T := by omega
    have he : t - (k : ZMod T) = ((t.val + T - k : ℕ) : ZMod T) := by
      rw [Nat.cast_sub hu, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    rw [he, ZMod.val_natCast_of_lt (by omega), Nat.cast_sub hu, Nat.cast_add]

private theorem site_le {s : ℤ → ℝ} (hs : ∀ z, 0 ≤ s z)
    (r : ℕ) (t : ZMod T) (k : ℕ) (hk : k ≤ T) :
    tupleSite M r s (t - (k : ZMod T)) ≤
      s ((r:ℤ) + (t.val:ℤ)*M + -(k:ℤ)*M) +
      s ((r:ℤ) + (T:ℤ)*M + (t.val:ℤ)*M + -(k:ℤ)*M) := by
  unfold tupleSite
  rcases lifted t k hk with h | h
  · rw [h]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (hs _))
    congr 1
    ring
  · rw [h]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (hs _))
    congr 1
    ring

theorem mean_val (hM : 0 < M) (f : ℕ → ℝ) :
    (𝔼 t : ZMod T, f t.val) = (M:ℝ) / ((M*T:ℕ):ℝ) * ∑ i ∈ range T, f i := by
  have hev : (∑ t : ZMod T, f t.val) = ∑ i ∈ range T, f i := by
    refine sum_bij (fun t _ => t.val) (fun t _ => mem_range.mpr t.val_lt)
      (fun _ _ _ _ he => ZMod.val_injective T he) ?_ (fun _ _ => rfl)
    intro i hi
    exact ⟨(i : ZMod T), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hi)⟩
  rw [Fintype.expect_eq_sum_div_card, hev, ZMod.card, Nat.cast_mul]
  field_simp

theorem H_eq (a : Fin d) (i : Fin m)
    (h : M ∣ 2^(a.val+1)*(2^(d*i.val)-1)) :
    tupleH M d a i * M + 2^(a.val+1) = 2^(a.val+1+d*i.val) := by
  rw [tupleH, Nat.div_mul_cancel h, pow_add _ (a.val+1) (d*i.val)]
  have hl : 1 ≤ (2:ℕ)^(d*i.val) := Nat.one_le_pow _ _ (by decide)
  rw [show 2^(a.val+1)*(2^(d*i.val)-1)+2^(a.val+1) =
    2^(a.val+1)*((2^(d*i.val)-1)+1) from by ring, Nat.sub_add_cancel hl]

theorem H_le (a : Fin d) (i : Fin m)
    (h : M ∣ 2^(a.val+1)*(2^(d*i.val)-1)) :
    tupleH M d a i * M ≤ 2^(d*m) := by
  have hc : a.val+1+d*i.val ≤ d*m := by
    have hh := Nat.mul_le_mul_left d (show i.val+1 ≤ m from i.isLt)
    rw [mul_add, mul_one] at hh
    omega
  exact le_trans (Nat.le_add_right _ _) ((H_eq a i h).trans_le
    (Nat.pow_le_pow_right (by decide) hc))

private theorem shift_abs (a b : Fin d)
    (hdiv : ∀ a : Fin d, ∀ i : Fin m, M ∣ 2^(a.val+1)*(2^(d*i.val)-1)) :
    let h := fun x : Fin m × Fin m =>
      -((tupleH M d a x.1 + tupleH M d b x.2 : ℕ) : ℤ)*M
    ∀ x y, (h x - h y).natAbs =
      (tupleShift d (a.val+1) (b.val+1) x - tupleShift d (a.val+1) (b.val+1) y).natAbs := by
  intro h
  have he (x : Fin m × Fin m) :
      h x = (2:ℤ)^(a.val+1) + (2:ℤ)^(b.val+1) - tupleShift d (a.val+1) (b.val+1) x := by
    have h₁ : (tupleH M d a x.1:ℤ) * M + 2^(a.val+1) = 2^(a.val+1+d*x.1.val) := by
      exact_mod_cast H_eq a x.1 (hdiv a x.1)
    have h₂ : (tupleH M d b x.2:ℤ) * M + 2^(b.val+1) = 2^(b.val+1+d*x.2.val) := by
      exact_mod_cast H_eq b x.2 (hdiv b x.2)
    unfold tupleShift h
    rw [Nat.cast_add, ← h₁, ← h₂]
    ring
  intro x y
  rw [he x, he y, ← Int.natAbs_neg
    (tupleShift d (a.val+1) (b.val+1) x - tupleShift d (a.val+1) (b.val+1) y)]
  congr 1
  ring

theorem bound (hM : 0 < M) {s : ℤ → ℝ} (hs : ∀ z, 0 ≤ s z)
    (hsize : 2*2^(d*m) ≤ M*T)
    (hdiv : ∀ a : Fin d, ∀ i : Fin m, M ∣ 2^(a.val+1)*(2^(d*i.val)-1))
    (r : ℕ) (a b : Fin d) {B : ℝ}
    (hB : ∀ h : Fin m × Fin m → ℤ,
      (∀ x y, (h x - h y).natAbs =
        (tupleShift d (a.val+1) (b.val+1) x - tupleShift d (a.val+1) (b.val+1) y).natAbs) →
      ∀ z : ℤ, (M:ℝ) / ((M*T:ℕ):ℝ) *
        (∑ t ∈ range T, (𝔼 i, s (z + (t:ℤ)*M + h i))^4) ≤ B) :
    (𝔼 t : ZMod T, (𝔼 i : Fin m, 𝔼 j : Fin m,
      tupleSite M r s (t - (tupleH M d a i : ZMod T) - (tupleH M d b j : ZMod T)))^4)
      ≤ 16*B := by
  let k := fun x : Fin m × Fin m => tupleH M d a x.1 + tupleH M d b x.2
  let h := fun x : Fin m × Fin m => -(k x : ℤ)*M
  let f := fun (z : ℤ) (t : ℕ) => 𝔼 i, s (z + (t:ℤ)*M + h i)
  have hk (x : Fin m × Fin m) : k x ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ hM
    unfold k
    rw [add_mul, mul_comm T]
    refine (Nat.add_le_add (H_le _ _ (hdiv a x.1)) (H_le _ _ (hdiv b x.2))).trans ?_
    rwa [← two_mul]
  have hf (z : ℤ) : (𝔼 t : ZMod T, f z t.val ^ 4) ≤ B := by
    rw [mean_val hM (fun n => f z n ^ 4)]
    exact hB h (shift_abs a b hdiv) z
  have hu (t : ZMod T) :
      (𝔼 i : Fin m, 𝔼 j : Fin m,
        tupleSite M r s (t - (tupleH M d a i : ZMod T) - (tupleH M d b j : ZMod T))) ≤
        f r t.val + f ((r:ℤ) + (T:ℤ)*M) t.val := by
    unfold f
    rw [← expect_product', univ_product_univ, ← expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    rw [sub_sub, ← Nat.cast_add]
    exact site_le hs r t (k i) (hk i)
  calc
    _ ≤ 𝔼 t : ZMod T, (8:ℝ) * (f r t.val ^ 4 + f ((r:ℤ)+(T:ℤ)*M) t.val ^ 4) := by
      refine expect_le_expect fun t _ => ?_
      refine (pow_le_pow_left₀ (expect_nonneg fun _ _ =>
        expect_nonneg fun _ _ => hs _) (hu t) 4).trans ?_
      simpa only [show (2:ℝ)^(4-1:ℕ) = 8 by norm_num] using (show Even (4:ℕ) by decide).add_pow_le
        (a := f r t.val) (b := f ((r:ℤ)+(T:ℤ)*M) t.val)
    _ ≤ 8 * (B + B) := by
      rw [← mul_expect, expect_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hf _) (hf _)) (by norm_num)
    _ = 16*B := by ring

end TuplePeriodic

theorem tuple_periodic_fourth :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : ℕ) [NeZero d] (M : ℕ) (C : ℝ), 0 < M → 2 ∣ M →
      TupleOrder d M (3^24-1) C →
      ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) [NeZero T], N = M*T →
      ∀ (s : ℤ → ℝ), (∀ z, 0 ≤ s z) →
      (∀ z, s z ≠ 0 → z.toNat.Prime ∧ (N:ℝ)^(1/10:ℝ) < z.toNat ∧
        s z ≤ ((M.totient:ℝ) / M) * Real.log N) →
      ∀ (m : ℕ) [NeZero m], 2 * Real.log N ≤ (m:ℝ)^2 → 2*2^(d*m) ≤ N →
      (∀ a : Fin d, ∀ i : Fin m, M ∣ 2^(a.val+1)*(2^(d*i.val)-1)) →
      ∀ (r : ℕ) (a b : Fin d),
      (𝔼 t : ZMod T, (𝔼 i : Fin m, 𝔼 j : Fin m,
        tupleSite M r s (t - (tupleH M d a i : ZMod T) - (tupleH M d b j : ZMod T)))^4)
        ≤ 16*K*(4+3*(Real.exp 48*(C+1)))^4 := by
  obtain ⟨K,hK,h⟩ := tupleShift_fourth
  refine ⟨K,hK,fun d _ M C hM h2 ho => ?_⟩
  filter_upwards [h d M C (NeZero.pos d) hM h2 ho] with N hh
  intro T _ he s hs hs' m _ hm hsize hdiv r a b
  subst N
  rw [mul_assoc 16 K]
  refine TuplePeriodic.bound hM hs hsize hdiv r a b ?_
  intro f hf z
  exact hh s hs hs' m hm (a.val+1) (b.val+1) a.isLt b.isLt f hf z T (by omega)

end GBLin

end
