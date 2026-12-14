import Conjectures.Goldbach.Ogp07LocalLaw.Part1Base
import Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

namespace OgpLaw
open Filter
open scoped Classical
noncomputable section
variable {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}

def atom (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (j : Fin (primes P N).card) : ℕ × ℕ → ℝ :=
  block P N t ((primes P N).equivFin.symm j).val

def normal (v : ℝ) : ℂ := (Real.exp (-v/2) : ℝ)
def remainder (V : Sample) (S : ℕ × ℕ → ℝ) :=
  (1/6 : ℝ) * (∑ i, wt V i * |obs V S i|^3) + (1/8 : ℝ) * (moment V S 2)^2

lemma local_gaussian {V : Sample} (hv : V.Nonempty) {S : ℕ × ℕ → ℝ}
    (hc : moment V S 1 = 0) :
    ‖cf V S - normal (moment V S 2)‖ ≤ remainder V S := by
  exact Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep.2.2 V.card
    (wt V) (obs V S) (by intro i; unfold wt; positivity) (wt_sum hv)
      (by simpa only [moment, pow_one] using hc)

lemma contractions {V : Sample} (hv : V.Nonempty) (S : ℕ × ℕ → ℝ) :
    ‖cf V S‖ ≤ 1 ∧ ‖normal (moment V S 2)‖ ≤ 1 := by
  constructor
  · refine (norm_sum_le ..).trans ?_
    rw [← wt_sum hv]
    refine Finset.sum_le_sum fun i _ => ?_
    have hw : 0 ≤ wt V i := by unfold wt; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, cis, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  · have hn : 0 ≤ moment V S 2 := Finset.sum_nonneg fun i _ => by unfold wt; positivity
    rw [normal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    linarith

namespace Gauss
open Conjectures.Goldbach.Ogp07.Common
variable {N : ℕ}
abbrev Place (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) := ↥(primes P N)

lemma prime (p : Place P N) : p.val.Prime := (Finset.mem_filter.mp p.property).2

local instance nz (p : Place P N) : NeZero p.val := ⟨(prime p).ne_zero⟩

abbrev Pair (p : ℕ) := ZMod p × ZMod p
def reduce (p : ℕ) (z : ℕ × ℕ) : Pair p := (z.1, z.2)

lemma liftCoord (x : ∀ p : Place P N, ZMod p.val) :
    ∃ n < ∏ p ∈ primes P N, p, ∀ p : Place P N, (n : ZMod p.val) = x p := by
  let a := fun p : Place P N => (x p).val
  let s := fun p : Place P N => p.val
  have hn : ∀ p ∈ Finset.univ, s p ≠ 0 := fun p _ => (prime p).ne_zero
  have hp : Set.Pairwise (↑(Finset.univ : Finset (Place P N))) (Function.onFun Nat.Coprime s) :=
    fun p _ q _ hpq => (Nat.coprime_primes (prime p) (prime q)).mpr
      (fun e => hpq (Subtype.ext e))
  let n := Nat.chineseRemainderOfFinset a s Finset.univ hn hp
  refine ⟨n.val, ?_, fun p => ?_⟩
  · rw [← Finset.prod_coe_sort (primes P N) (fun p => p)]
    exact Nat.chineseRemainderOfFinset_lt_prod a s hn hp
  · exact ((ZMod.natCast_eq_natCast_iff _ (a p) p.val).mpr
      (n.property p (Finset.mem_univ _))).trans (ZMod.natCast_zmod_val _)

def residues (z : ↥(model P N)) (p : Place P N) : Pair p.val := reduce p.val z.val

lemma crt : Function.Bijective (residues (P := P) (N := N)) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro z
    obtain ⟨a, ha, ea⟩ := liftCoord (P := P) (N := N) (fun p => (z p).1)
    obtain ⟨b, hb, eb⟩ := liftCoord (P := P) (N := N) (fun p => (z p).2)
    exact ⟨⟨(a,b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩⟩,
      funext fun p => Prod.ext (ea p) (eb p)⟩
  · rw [Fintype.card_coe, Fintype.card_pi]
    simp only [model, Finset.card_product, Finset.card_range, Pair, Fintype.card_prod,
      ZMod.card, Finset.prod_mul_distrib]
    rw [Finset.prod_coe_sort (primes P N) (fun p => p)]

variable {K : Type} [Field K]

def mean (V : Sample) (f : ℕ × ℕ → K) : K :=
  (V.card : K)⁻¹ * ∑ i : Fin V.card, f (V.equivFin.symm i).val

def avg (p : ℕ) [NeZero p] (f : Pair p → K) : K :=
  (1 / (p : K)^2) * ∑ z, f z

lemma product_mean (f : ∀ p : Place P N, Pair p.val → K) :
    mean (model P N) (fun z => ∏ p, f p (reduce p.val z)) = ∏ p, avg p.val (f p) := by
  let e := (model P N).equivFin.symm.trans (Equiv.ofBijective residues crt)
  have hc : (model P N).card = ∏ p : Place P N, p.val ^ 2 := by
    simpa only [Fintype.card_fin, Fintype.card_pi, Pair, Fintype.card_prod, ZMod.card,
      sq] using Fintype.card_congr e
  unfold mean avg
  rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  congr 1
  · simp only [hc, Nat.cast_prod, Nat.cast_pow, one_div, Finset.prod_inv_distrib]
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable [CharZero K]

lemma marginal (p : Place P N) (g : Pair p.val → K) :
    mean (model P N) (fun z => g (reduce p.val z)) = avg p.val g := by
  let f : ∀ q : Place P N, Pair q.val → K := Function.update (fun _ _ => 1) p g
  have hf (q : Place P N) (h : q ≠ p) : f q = fun _ => 1 := Function.update_of_ne h _ _
  have hprod (z : ℕ × ℕ) : (∏ q, f q (reduce q.val z)) = g (reduce p.val z) := by
    rw [Finset.prod_eq_single p (fun q _ h => by rw [hf q h]) (by simp)]
    simp [f]
  have he := product_mean f
  simp_rw [hprod] at he
  rw [he, Finset.prod_eq_single p _ (by simp)]
  · simp [f]
  · intro q _ h
    have hq : (q.val : K) ≠ 0 := by exact_mod_cast (prime q).ne_zero
    simp [hf q h, avg, Pair, ZMod.card, sq]
    field_simp

def hit (Q : Polynomial ℤ) (p : ℕ) (z : Pair p) : ℝ :=
  letI := Classical.propDecidable
  if z.1 + (Q.map (Int.castRingHom (ZMod p))).eval z.2 = 0 then 1 else 0

def localBlock (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (p : ℕ) (z : Pair p) : ℝ :=
  (∑ i, t i * (hit (P i) p z - 1 / p)) / Real.sqrt (L N)

lemma block_eq (t : Fin (k+1) → ℝ) (p : ℕ) (z : ℕ × ℕ) :
    block P N t p z = localBlock P N t p (reduce p z) := by
  have he (i : Fin (k+1)) := Polynomial.eval_map_apply (p := P i)
    (Int.castRingHom (ZMod p)) (z.2 : ℤ)
  simp only [Int.coe_castRingHom, Int.cast_natCast] at he
  simp only [block, localBlock, hit, reduce, polyVal, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_add, Int.cast_natCast, he]

lemma cf_eq (t : Fin (k+1) → ℝ) (p : Place P N) :
    cf (model P N) (block P N t p.val) =
    avg p.val (fun z => cis (localBlock P N t p.val z)) := by
  rw [← marginal p]
  simp only [cf, wt, obs, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    mean, block_eq]

lemma moment_eq (t : Fin (k+1) → ℝ) (p : Place P N) (a : ℕ) :
    moment (model P N) (block P N t p.val) a =
    avg p.val (fun z => (localBlock P N t p.val z)^a) := by
  rw [← marginal p]
  simp only [moment, wt, obs, ← Finset.mul_sum, mean, block_eq]

lemma center (t : Fin (k+1) → ℝ) (p : Place P N) :
    moment (model P N) (block P N t p.val) 1 = 0 := by
  have hc (i : Fin (k+1)) :
      (1 / (p.val : ℝ)^2) * ∑ z : Pair p.val, (hit (P i) p.val z - 1 / (p.val : ℝ)) = 0 := by
    have hh : (1 / (p.val : ℝ)^2) * ∑ z : Pair p.val, hit (P i) p.val z =
        1 / (p.val : ℝ) :=
      (Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep.1 p.val
        (P i) (P i) (prime p)).1
    have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (prime p).ne_zero
    rw [Finset.sum_sub_distrib, mul_sub, hh, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
    field_simp
    ring
  rw [moment_eq]
  simp only [avg, pow_one, localBlock, ← Finset.sum_div]
  rw [Finset.sum_comm, ← mul_div_assoc, Finset.mul_sum]
  apply div_eq_zero_iff.mpr
  left
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hc, mul_zero]

lemma factor (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ) :
    cf (model P N) (truncSum P N t) = ∏ p : Place P N, cf (model P N) (block P N t p.val) := by
  simp_rw [cf_eq]
  rw [← product_mean]
  have he (z : ℕ × ℕ) :
      cis (truncSum P N t z) = ∏ p : Place P N, cis (localBlock P N t p.val (reduce p.val z)) := by
    unfold truncSum
    rw [← Finset.sum_coe_sort (primes P N) (fun p => block P N t p z)]
    simp only [block_eq, cis, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [cf, wt, obs, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum,
    mean, he]

end Gauss
open Gauss

theorem factor_model (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ) :
    cf (model P N) (truncSum P N t) = ∏ j, cf (model P N) (atom P N t j) := by
  rw [factor]
  exact Fintype.prod_equiv (primes P N).equivFin.symm _ _ (fun _ => rfl) |>.symm

/-- Centering is an exact single-prime identity. -/
theorem atom_center (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (j : Fin (primes P N).card) : moment (model P N) (atom P N t j) 1 = 0 := by
  exact center t ((primes P N).equivFin.symm j)

namespace Gauss
open Conjectures.Goldbach.Ogp07.Common
variable {N : ℕ}

local instance nz' (p : Place P N) : NeZero p.val := nz p

def rho (Q R : Polynomial ℤ) (p : ℕ) [NeZero p] :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (ZMod p)).filter (fun b =>
    (Q.map (Int.castRingHom (ZMod p))).eval b =
    (R.map (Int.castRingHom (ZMod p))).eval b)).card

def cov (Q R : Polynomial ℤ) (p : ℕ) [NeZero p] : ℝ :=
  ((rho Q R p : ℝ) - 1) / (p : ℝ)^2

lemma cov_eq (Q R : Polynomial ℤ) (p : Place P N) :
    avg p.val (fun z => (hit Q p.val z - 1 / (p.val : ℝ)) *
      (hit R p.val z - 1 / (p.val : ℝ))) = cov Q R p.val :=
  (Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep.1 p.val
    Q R (prime p)).2.2.1

def coeffBound (Q : Polynomial ℤ) : ℝ :=
  (max 1 Q.natDegree : ℕ) + (Q.leadingCoeff.natAbs : ℝ)

lemma discrepancy (Q R : Polynomial ℤ) (p : Place P N) :
    |cov Q R p.val - (if Q = R then 1 / (p.val : ℝ) else 0)| ≤
      coeffBound (Q - R) * (1 / (p.val : ℝ)^2) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast (prime p).pos
  have hb : ((max 1 (Q-R).natDegree : ℕ) : ℝ) ≤ coeffBound (Q-R) :=
    le_add_of_nonneg_right (by positivity)
  have hb1 : (1 : ℝ) ≤ coeffBound (Q-R) :=
    le_trans (by exact_mod_cast le_max_left 1 (Q-R).natDegree) hb
  rw [← mul_div_assoc, mul_one]
  split
  next e =>
    subst R
    have hr : rho Q Q p.val = p.val := by simp [rho, ZMod.card]
    rw [cov, hr, show ((p.val : ℝ) - 1) / (p.val : ℝ)^2 - 1 / (p.val : ℝ) =
        -(1 / (p.val : ℝ)^2) by field_simp; ring, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hb1 (by positivity)
  next hne =>
    rw [sub_zero]
    by_cases hmap : (Q-R).map (Int.castRingHom (ZMod p.val)) = 0
    · have hd : (p.val : ℤ) ∣ (Q-R).leadingCoeff := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        have hh := congrArg (fun A : Polynomial (ZMod p.val) => A.coeff (Q-R).natDegree) hmap
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.leadingCoeff,
          Int.coe_castRingHom] using hh
      have hc : p.val ≤ (Q-R).leadingCoeff.natAbs :=
        Int.natAbs_le_of_dvd_ne_zero hd (Polynomial.leadingCoeff_ne_zero.mpr
          (sub_ne_zero.mpr hne))
      have hr : rho Q R p.val ≤ p.val := by
        unfold rho
        let _ := Classical.propDecidable
        exact (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card])
      have hr' : (rho Q R p.val : ℝ) ≤ coeffBound (Q-R) :=
        le_trans (by exact_mod_cast hr.trans hc) (le_add_of_nonneg_left (by positivity))
      rw [cov, abs_div, abs_of_nonneg (sq_nonneg (p.val : ℝ))]
      exact div_le_div_of_nonneg_right (abs_le.mpr (by
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (rho Q R p.val)])) (sq_nonneg _)
    · exact (Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep.1 p.val
        Q R (prime p)).2.2.2 hmap |>.2.trans
          (div_le_div_of_nonneg_right hb (sq_nonneg _))

def reciprocalMass (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) : ℝ :=
  ∑ p ∈ primes P N, 1 / (p : ℝ)

def totalCov (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (i j : Fin (k+1)) : ℝ :=
  ∑ p : Place P N, cov (P i) (P j) p.val

lemma sum_discrepancy (h : Family P) (N : ℕ) (i j : Fin (k+1)) :
    |totalCov P N i j - (if i = j then reciprocalMass P N else 0)| ≤
      coeffBound (P i - P j) * ∑' p : ℕ, 1 / (p : ℝ)^2 := by
  have he : (if i = j then reciprocalMass P N else 0) =
      ∑ p : Place P N, if P i = P j then 1 / (p.val : ℝ) else 0 := by
    simp only [h.inj.eq_iff]
    by_cases hij : i = j
    · simp only [hij, ite_true, reciprocalMass]
      exact (Finset.sum_coe_sort _ (fun p : ℕ => 1 / (p : ℝ))).symm
    · simp [hij]
  rw [he, totalCov, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ =>
    discrepancy (P i) (P j) p).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_coe_sort _ (fun p : ℕ => 1 / (p : ℝ)^2)]
  exact mul_le_mul_of_nonneg_left ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum
    _ (fun _ _ => by positivity)) (by unfold coeffBound; positivity)

open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux

set_option maxHeartbeats 500000 in
lemma mass_budget (h : Family P) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c + |reciprocalMass P N - L N| ≤ Real.sqrt (L N) := by
  let A := 10 * (PolyDeg P : ℝ)
  have hA : 1 ≤ A := by
    have hD : (1 : ℝ) ≤ PolyDeg P := by exact_mod_cast polyDeg_pos h.hk h.zero h.inj h.eval
    unfold A
    linarith
  have hlim : Tendsto (fun N => L N ^ (1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/8)).comp L_grows
  filter_upwards [hlim.eventually_ge_atTop 1, hlim.eventually_ge_atTop
    (c + 2*mertensOneBound + |meisselMertensConstant|), hlim.eventually_ge_atTop (A+1),
    L_grows.eventually_ge_atTop 1, eventually_ge_atTop 2] with N hr hc hbig hl hn
  let r := L N ^ (1/8 : ℝ)
  let d := A * (order N : ℝ)
  let z := (N : ℝ) ^ (1 / d)
  have hl0 : 0 < L N := by linarith
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le hA (by
    suffices 1 ≤ order N by exact_mod_cast this
    exact Nat.le_floor (by simpa using hr))
  have hd0 : 0 < d := by linarith
  have hlog : 0 ≤ Real.log d := Real.log_nonneg hd
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hb : r + Real.log d ≤ Real.sqrt (L N) := by
    calc
      _ ≤ r + A * r := by
        apply add_le_add_right
        exact (Real.log_le_self hd0.le).trans (mul_le_mul_of_nonneg_left
          (Nat.floor_le hr0.le) (zero_le_one.trans hA))
      _ = (A+1) * r := by ring
      _ ≤ r * r := mul_le_mul_of_nonneg_right hbig hr0.le
      _ ≤ _ := by
        unfold r
        rw [← Real.rpow_add hl0, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hN0 : 0 < (N : ℝ) := by linarith
  have hz : 0 < z := by unfold z; positivity
  have hlogz : Real.log z = Real.log N / d := by
    unfold z
    rw [Real.log_rpow hN0, one_div, inv_mul_eq_div]
  have he : Real.log (Real.log z) = L N - Real.log d := by
    rw [hlogz, Real.log_div (Real.log_pos hN).ne' hd0.ne', L]
  have h1 : 1 ≤ Real.log z := by
    apply (Real.log_nonneg_iff (by rw [hlogz]; exact div_pos (Real.log_pos hN) hd0)).mp
    rw [he]
    have hs : Real.sqrt (L N) ≤ L N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_self_of_one_le hl (by norm_num)
    linarith
  have h2 : 2 ≤ z := by linarith [Real.log_le_sub_one_of_pos hz]
  have hm : |reciprocalMass P N - (L N - Real.log d + meisselMertensConstant)| ≤
      2 * mertensOneBound := by
    have ht : primes P N = Nat.primesLE ⌊z⌋₊ :=
      Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux.filter_eq _ _
    rw [reciprocalMass, ht]
    simp only [one_div]
    have hh := abs_mertens_two_sub_le h2
    rw [he] at hh
    exact hh.trans (div_le_self (mul_nonneg (by norm_num) mertensOneBound_pos.le) h1)
  have hc' : c + 2*mertensOneBound + |meisselMertensConstant| ≤ r := hc
  rw [abs_le] at hm
  have hle : |reciprocalMass P N - L N| ≤
      2*mertensOneBound + |meisselMertensConstant| + Real.log d := by
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self meisselMertensConstant, neg_le_abs meisselMertensConstant]
  linarith

lemma covariance_budget (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ i j, |totalCov P N i j - (if i = j then L N else 0)| ≤
      Real.sqrt (L N) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  filter_upwards [mass_budget h (coeffBound (P i - P j) * ∑' p : ℕ, 1 / (p : ℝ)^2)] with N hc
  have hd := sum_discrepancy h N i j
  by_cases hij : i = j
  · subst j
    simp only [ite_true] at hd ⊢
    exact (abs_sub_le _ (reciprocalMass P N) _).trans ((add_le_add_left hd _).trans hc)
  · simp only [hij, ite_false] at hd ⊢
    exact hd.trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hc)

lemma block_variance (t : Fin (k+1) → ℝ) (p : Place P N) (hl : 0 ≤ L N) :
    moment (model P N) (block P N t p.val) 2 =
    (∑ i, ∑ j, (t i * t j) * cov (P i) (P j) p.val) / L N := by
  let g := fun i z => hit (P i) p.val z - 1 / (p.val : ℝ)
  have hex (z : Pair p.val) : localBlock P N t p.val z ^ 2 =
      (∑ i, ∑ j, (t i * t j) * (g i z * g j z)) / L N := by
    rw [localBlock, div_pow, Real.sq_sqrt hl, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  rw [moment_eq, avg]
  simp_rw [hex]
  rw [← Finset.sum_div, ← mul_div_assoc, Finset.sum_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact congrArg (fun x => t i * t j * x) (cov_eq (P i) (P j) p)

lemma sum_variance (P : Fin (k+1) → Polynomial ℤ) (t : Fin (k+1) → ℝ) (hl : 0 ≤ L N) :
    (∑ j, moment (model P N) (atom P N t j) 2) =
    (∑ i, ∑ j, (t i * t j) * totalCov P N i j) / L N := by
  trans ∑ p : Place P N, moment (model P N) (block P N t p.val) 2
  · exact Fintype.sum_equiv (primes P N).equivFin.symm _ _ (fun _ => rfl)
  simp_rw [fun p : Place P N => block_variance t p hl]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [totalCov, Finset.mul_sum]

def dim (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)

lemma dim_pos (k : ℕ) : 0 < dim k := by unfold dim; positivity

lemma sq_mass {T : ℝ} {t : Fin (k+1) → ℝ} (ht : t ∈ cube k T) :
    ∑ i, t i ^ 2 ≤ dim k * T ^ 2 := by
  calc
    _ ≤ ∑ _i : Fin (k+1), T^2 := Finset.sum_le_sum fun i _ =>
      sq_le_sq.mpr ((abs_le.mpr (ht i (Set.mem_univ _))).trans (le_abs_self T))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma variance_bound (t : Fin (k+1) → ℝ) (ht : t ∈ cube k (window k (L N)))
    (hl : 0 < L N)
    (hc : ∀ i j, |totalCov P N i j - (if i = j then L N else 0)| ≤ Real.sqrt (L N)) :
    |(∑ j, moment (model P N) (atom P N t j) 2) - ∑ i, (t i)^2| ≤
      dim k ^ 2 * window k (L N)^2 / Real.sqrt (L N) := by
  let T := window k (L N)
  have he : (∑ i, (t i)^2) =
      (∑ i, ∑ j, (t i * t j) * (if i = j then L N else 0)) / L N := by
    rw [eq_div_iff hl.ne', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_ite, sq]
  rw [sum_variance P t hl.le, he, ← sub_div, abs_div, abs_of_pos hl, ← Finset.sum_sub_distrib]
  have hs : 0 < Real.sqrt (L N) := by positivity
  calc
    _ ≤ (∑ _i : Fin (k+1), ∑ _j : Fin (k+1), T^2 * Real.sqrt (L N)) / L N := by
      apply div_le_div_of_nonneg_right _ hl.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_sub, abs_mul, abs_mul, sq]
      have hb (i) : |t i| ≤ T := abs_le.mpr (ht i (Set.mem_univ _))
      exact mul_le_mul (mul_le_mul (hb i) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hb i)))
        (hc i j) (abs_nonneg _) (mul_self_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dim, T]
      rw [div_eq_div_iff hl.ne' hs.ne']
      ring_nf
      rw [Real.sq_sqrt hl.le]

lemma window_one (k : ℕ) {l : ℝ} (hl : 1 ≤ l) : 1 ≤ window k l :=
  Real.one_le_rpow hl (by positivity)

lemma scale_budget (k : ℕ) (C : ℝ) (_hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, C * window k (L N)^3 / Real.sqrt (L N) ≤ smallErr (L N) := by
  filter_upwards [L_grows.eventually_ge_atTop 1, L_grows.eventually
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/48)).eventually_ge_atTop C)] with N hl hc
  have hl' := zero_lt_one.trans_le hl
  have hw : window k (L N) ≤ L N ^ (1/48 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hl
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hw0 := zero_le_one.trans (window_one k hl)
  rw [Real.sqrt_eq_rpow, smallErr, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ L N ^ (1/48 : ℝ) * (L N ^ (1/48 : ℝ))^3 * L N ^ (5/12 : ℝ) := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_mul_natCast hl'.le, ← Real.rpow_add hl', ← Real.rpow_add hl', one_mul]
      norm_num

lemma smallErr_one {l : ℝ} (hl : 1 ≤ l) : smallErr l ≤ 1 :=
  div_le_self zero_le_one (Real.one_le_rpow hl (by norm_num))

lemma atom_bound (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (t : Fin (k+1) → ℝ)
    (ht : t ∈ cube k (window k (L N))) (j : Fin (primes P N).card) (z : ℕ × ℕ) :
    |atom P N t j z| ≤ dim k * window k (L N) / Real.sqrt (L N) := by
  let p := (primes P N).equivFin.symm j
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast (prime p).pos
  have hu : 1 / (p.val : ℝ) ≤ 1 := div_le_self zero_le_one hp
  have hv : 0 ≤ 1 / (p.val : ℝ) := by positivity
  change |block P N t p.val z| ≤ _
  rw [block, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  trans ∑ _i : Fin (k+1), window k (L N)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_le.mpr (ht i (Set.mem_univ _)))
    split <;> exact abs_le.mpr (by constructor <;> linarith)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_rfl

lemma remainder_le {V : Sample} (hv : V.Nonempty) {S : ℕ × ℕ → ℝ} {B : ℝ} (hb : B ≤ 1)
    (hs : ∀ z, |S z| ≤ B) : remainder V S ≤ B * moment V S 2 := by
  have hw (i) : 0 ≤ wt V i := by unfold wt; positivity
  have hobs (i) : |obs V S i| ≤ B := hs _
  have hv0 : 0 ≤ moment V S 2 := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (sq_nonneg _)
  have hv1 : moment V S 2 ≤ B := by
    calc
      _ ≤ ∑ i, wt V i * B := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        rw [← sq_abs, sq]
        exact (mul_le_of_le_one_right (abs_nonneg _) ((hobs i).trans hb)).trans (hobs i)
      _ = B := by rw [← Finset.sum_mul, wt_sum hv, one_mul]
  have h3 : ∑ i, wt V i * |obs V S i|^3 ≤ B * moment V S 2 := by
    rw [moment, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [pow_succ, sq_abs, ← mul_assoc, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hobs i) (mul_nonneg (hw i) (sq_nonneg _))
  unfold remainder
  nlinarith [mul_le_mul_of_nonneg_right hv1 hv0, sq_nonneg (moment V S 2)]

end Gauss

/-- Diagonal Mertens main term and summable off-diagonal root covariances. -/
theorem variance_budget (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)),
      |(∑ j, moment (model P N) (atom P N t j) 2) - ∑ i, (t i)^2| ≤ smallErr (L N) := by
  filter_upwards [covariance_budget h, L_grows.eventually_ge_atTop 1,
    scale_budget k (dim k ^ 2) (sq_nonneg _)] with N hc hl hs t ht
  have hw := window_one k hl
  refine (variance_bound t ht (zero_lt_one.trans_le hl) hc).trans (le_trans ?_ hs)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide))
    (sq_nonneg _)) (Real.sqrt_nonneg _)

theorem third_budget (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)),
      (∑ j, remainder (model P N) (atom P N t j)) ≤ smallErr (L N) := by
  have hd := dim_pos k
  filter_upwards [variance_budget h, L_grows.eventually_ge_atTop 1, scale_budget k (dim k) hd.le,
    scale_budget k (dim k * (dim k + 1)) (by positivity)] with N hv hl hs hc t ht
  let T := window k (L N)
  let B := dim k * T / Real.sqrt (L N)
  have hw : 1 ≤ T := window_one k hl
  have hw0 : 0 < T := zero_lt_one.trans_le hw
  have hB0 : 0 ≤ B := by unfold B; positivity
  have hB : B ≤ 1 := by
    refine le_trans ?_ (hs.trans (smallErr_one hl))
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by decide : 3 ≠ 0)) hd.le
  have hV : ∑ j, moment (model P N) (atom P N t j) 2 ≤ (dim k + 1) * T^2 := by
    have he : (∑ i, t i ^ 2) ≤ dim k * T ^ 2 := sq_mass ht
    have hv' := (abs_le.mp ((hv t ht).trans (smallErr_one hl))).2
    linarith [one_le_pow₀ hw (n := 2)]
  calc
    _ ≤ ∑ j, B * moment (model P N) (atom P N t j) 2 :=
      Finset.sum_le_sum fun j _ =>
        remainder_le (model_nonempty P N) hB (atom_bound P N t ht j)
    _ ≤ B * ((dim k + 1) * T^2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hV hB0
    _ = dim k * (dim k + 1) * window k (L N)^3 / Real.sqrt (L N) := by
      unfold B T
      ring
    _ ≤ _ := hc

lemma normal_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖normal x - normal y‖ ≤ |x-y| := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      Real.exp (-a/2) - Real.exp (-b/2) ≤ b - a := by
    have h := Real.add_one_le_exp (-b/2 - -a/2)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at h
    have h' : Real.exp (-a/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hab)]
  unfold normal
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith : -y/2 ≤ -x/2)))]
    linarith [aux x y hx h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith : -x/2 ≤ -y/2)))]
    linarith [aux y x hy h]

lemma normal_prod {m : ℕ} (v : Fin m → ℝ) :
    (∏ i, normal (v i)) = normal (∑ i, v i) := by
  simp only [normal, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem model_gaussian (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ cube k (window k (L N)),
      ‖cf (model P N) (truncSum P N t) - gaussian t‖ ≤ 2 * smallErr (L N) := by
  filter_upwards [third_budget h, variance_budget h] with N ht hv t hw
  let V := model P N
  let S := atom P N t
  let v := fun j => moment V (S j) 2
  have hn := model_nonempty P N
  rw [factor_model, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∏ j, normal (v j)) _).trans (add_le_add ?_ ?_)
  · refine (Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep.2.1 _
      (fun j => cf V (S j)) (fun j => normal (v j)) (fun j => contractions hn (S j))).trans ?_
    exact (Finset.sum_le_sum fun j _ => local_gaussian hn (atom_center P N t j)).trans (ht t hw)
  · rw [normal_prod]
    have hv0 : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => by unfold wt; positivity
    exact (normal_lip hv0 (Finset.sum_nonneg fun i _ => sq_nonneg (t i))).trans (hv t hw)

end
end OgpLaw
