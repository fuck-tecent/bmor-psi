import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments
import Conjectures.Goldbach.Ramanujan1919PartitionCongruences5Part7Part11.FiveAndSeven
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

-- Adapted from 66maer, Goldbach commit 36599b1f0.
namespace ShimuraPosDTauPack

-- Balanced digits separate the coefficients of the eighth power.
def base : ℤ := 79228162514264337593543950336
def mid : ℤ := 39614081257132168796771975168
def digit (z : ℤ) := (z + mid) % base - mid
def step (z : ℤ) := (z + mid) / base
def check (i : ℕ) (z : ℤ) : ℕ → Bool
  | 0 => true
  | k+1 => (i == 799 || decide ((digit z)^2 ≤ 4 * (i:ℤ)^11)) && check (i+1) (step z) k
def val : ℕ → ℤ
  | 0 => 0
  | n+1 => val n + (-1 : ℤ)^n * (2*(n:ℤ)+1) * base ^ ((n+1)*n/2)

-- The only exceptional index is 799, equal to 17 times 47.
theorem checkTable : check 1 ((val 52)^8 % (base^1343)) 1343 = true := by decide +kernel

end ShimuraPosDTauPack

namespace ShimuraPosDTauPack
open Polynomial

theorem readFirst (P : Polynomial ℤ) (k : ℕ) (u : ℤ)
    (hc : |P.coeff 0| < mid) :
    let z := P.eval base + base^(k+1) * u
    digit z = P.coeff 0 ∧ step z = P.divX.eval base + base^k * u := by
  have he := congrArg (Polynomial.eval base) (X_mul_divX_add P)
  rw [eval_add, eval_mul, eval_X, eval_C] at he
  intro z
  have h : z = P.coeff 0 + base * (P.divX.eval base + base^k * u) := by
    unfold z
    rw [← he, pow_succ]
    ring
  rw [h]
  rw [abs_lt] at hc
  unfold digit step base mid at *
  omega

theorem checkSound (k i : ℕ) (P : Polynomial ℤ) (u : ℤ)
    (hc : ∀ n, |P.coeff n| < mid)
    (ht : check i (P.eval base + base^k * u) k = true) :
    ∀ n < k, i+n ≠ 799 → P.coeff n ^ 2 ≤ 4*((i+n:ℕ):ℤ)^11 := by
  induction k generalizing i P with
  | zero => intro n hn; omega
  | succ k ih =>
    obtain ⟨hd,hs⟩ := readFirst P k u (hc 0)
    rw [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, hd, hs] at ht
    rintro (_|n) hn hn'
    · simpa only [Nat.add_zero] using ht.1.resolve_left hn'
    · have h := ih (i+1) P.divX (fun m => by rw [coeff_divX]; exact hc _) ht.2 n
        (by omega) (by omega)
      rw [coeff_divX, show i+1+n = i+n.succ by omega] at h
      exact h

end ShimuraPosDTauPack

namespace ShimuraPosDTauPack
open Polynomial
noncomputable def poly (r : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range r, C ((-1 : ℤ)^t * (2*(t:ℤ)+1)) * X^((t+1).choose 2)

theorem eval_poly (r : ℕ) : (poly r).eval base = val r := by
  induction r with
  | zero => simp [poly, val]
  | succ r ih =>
    unfold poly at *
    rw [Finset.sum_range_succ,eval_add,eval_mul,eval_C,eval_pow,eval_X,ih,val,
      Nat.choose_two_right, Nat.add_sub_cancel]

theorem bound_aux (Q : Polynomial ℤ) (M : ℤ) (hM : 0 ≤ M)
    (hq : ∀ n : ℕ, |Q.coeff n| ≤ M) (r n : ℕ) :
    |(Q * poly r).coeff n| ≤ M * (r:ℤ)^2 := by
  induction r with
  | zero => simp [poly]
  | succ r ih =>
    unfold poly at *
    rw [Finset.sum_range_succ,mul_add,coeff_add,← mul_assoc,coeff_mul_X_pow']
    refine (abs_add_le _ _).trans ?_
    have he : |if (r+1).choose 2 ≤ n then
        (Q * C ((-1 : ℤ)^r * (2*(r:ℤ)+1))).coeff (n - (r+1).choose 2) else 0| ≤
        M*(2*(r:ℤ)+1) := by
      split
      · rw [coeff_mul_C, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2*(r:ℤ)+1)]
        exact mul_le_mul_of_nonneg_right (hq _) (by positivity)
      · rw [abs_zero]
        positivity
    refine (add_le_add ih he).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem bound_pow (k n : ℕ) : |((poly 52)^k).coeff n| ≤ (2704:ℤ)^k := by
  induction k generalizing n with
  | zero => rw [pow_zero,coeff_one,pow_zero]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact bound_aux _ _ (by positivity) ih 52 n

theorem small (n : ℕ) (hn : n < 1343) (hne : n+1 ≠ 799) :
    ((poly 52)^8).coeff n ^ 2 ≤ 4*((n+1:ℕ):ℤ)^11 := by
  have ht := checkTable
  rw [← eval_poly, ← eval_pow,Int.emod_def, sub_eq_add_neg, ← mul_neg] at ht
  have hb : ∀ m, |((poly 52)^8).coeff m| < mid :=
    fun m => (bound_pow 8 m).trans_lt (by decide)
  rw [Nat.add_comm n 1]
  exact checkSound 1343 1 _ _ hb ht n hn (by omega)

end ShimuraPosDTauPack

namespace ShimuraPosDTauPack
open Polynomial MetaMathlibExt

theorem poly_eq : poly 52 = PowerSeries.trunc 1343 jacobiCubeSeries := by
  ext n
  rw [poly, finsetSum_coeff, PowerSeries.coeff_trunc]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < 1343
  · rw [if_pos hn]
    by_cases h : ∃ t : ℕ, (t+1).choose 2 = n
    · obtain ⟨t,rfl⟩ := h
      have ht : t < 52 := by
        by_contra! h
        have := Nat.choose_le_choose 2 (show 53 ≤ t+1 by omega)
        have : 1378 ≤ (t+1).choose 2 := this
        omega
      rw [coeff_jacobiCubeSeries_triangle, Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr ht),
        if_pos rfl]
      intro s hs hne
      refine if_neg ?_
      have hm : StrictMono (fun t : ℕ => (t+1).choose 2) := by
        intro a b hab
        dsimp only
        nlinarith [two_mul_choose_two_succ a,two_mul_choose_two_succ b]
      exact fun he => hne (hm.injective he.symm)
    · push Not at h
      rw [coeff_jacobiCubeSeries_eq_zero h]
      exact Finset.sum_eq_zero fun t _ => if_neg (Ne.symm (h t))
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro t ht
    have hu : (t+1).choose 2 ≤ 1326 :=
      Nat.choose_le_choose 2 (show t+1 ≤ 52 from Finset.mem_range.mp ht)
    exact if_neg (by omega)

theorem read_tau (n : ℕ) (hn : n < 1343) :
    (Polynomial.X * (∏ k ∈ Finset.Icc 1 (n+1), (1-(Polynomial.X:Polynomial ℤ)^k)^24)).coeff (n+1)
      = ((poly 52)^8).coeff n := by
  rw [GoldbachShortDisplacements.frozenPentagonal, show 24 = 3*8 by decide, pow_mul,
    pentagonalSeries_pow_three, poly_eq]
  have h := congrArg (fun P : Polynomial ℤ => P.coeff n)
    (PowerSeries.trunc_trunc_pow jacobiCubeSeries 1343 8)
  simp only [PowerSeries.coeff_trunc,if_pos hn,← Polynomial.coe_pow,Polynomial.coeff_coe] at h
  exact h.symm

end ShimuraPosDTauPack

theorem ShimuraPosDTauPack.reduction (large : ∀ (p : ℕ), Nat.Prime p → 1344 ≤ p →
    ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 p,
      (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff p ^ 2 ≤ 4*(p:ℤ)^11) : (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (p : ℕ), Nat.Prime p →
  (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11) := by
  intro tau p hp
  obtain _|n := p
  · exact (Nat.not_prime_zero hp).elim
  have he : tau (n+1) =
      ((Polynomial.X : Polynomial ℤ) * (∏ k ∈ Finset.Icc 1 (n+1),
        (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff (n+1) := by
    simp only [tau, Nat.add_sub_cancel, Polynomial.coeff_X_mul]
  rw [he]
  by_cases h : 1344 ≤ n+1
  · exact large _ hp h
  have hn : n < 1343 := by omega
  rw [ShimuraPosDTauPack.read_tau n hn]
  exact ShimuraPosDTauPack.small n hn (fun h799 => (by norm_num : ¬ Nat.Prime 799) (h799 ▸ hp))

theorem ShimuraPos.tauBound : (letI := Classical.propDecidable;
let tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1);
∀ (p : ℕ), Nat.Prime p →
  (tau p) ^ 2 ≤ 4 * (p : ℤ) ^ 11) := by
  apply ShimuraPosDTauPack.reduction
  intro p hp h
  letI : Fact p.Prime := ⟨hp⟩
  exact R67.tau_bound (p := p) h


open Complex Filter Topology Nat
open scoped ComplexConjugate

noncomputable section
namespace ShimuraPos

def U : Set ℂ := {s | 1 < s.re}

theorem op : IsOpen U := isOpen_lt continuous_const continuous_re

def q (p : Primes) (s : ℂ) := (p.val : ℂ) ^ (-s)
def lin (a : Primes → ℂ) (p : Primes) (s : ℂ) := 1 - a p * q p s
def P (a : Primes → ℂ) (s : ℂ) := ∏' p, lin a p s

theorem ppos (p : Primes) : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
theorem pgt (p : Primes) : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt

theorem small {p : Primes} {s : ℂ} (hs : s ∈ U) {a : ℂ} (ha : ‖a‖ = 1) :
    ‖a * q p s‖ < 1 := by
  change 1 < s.re at hs
  rw [norm_mul, ha, one_mul, q, norm_natCast_cpow_of_pos p.property.pos, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (pgt p) (by linarith)

theorem nz {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U)
    (p : Primes) : lin a p s ≠ 0 := by
  have h := small (p := p) hs (ha p)
  intro e
  rw [← sub_eq_zero.mp e, norm_one] at h
  exact lt_irrefl _ h

theorem dq (p : Primes) (s : ℂ) :
    HasDerivAt (q p) (q p s * log (p.val : ℂ) * (-1)) s :=
  (hasDerivAt_id' s).neg.const_cpow (Or.inl (ppos p))

theorem dl (a : Primes → ℂ) (p : Primes) (s : ℂ) :
    DifferentiableAt ℂ (lin a p) s :=
  (((dq p s).const_mul (a p)).const_sub 1).differentiableAt

theorem loc {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) :
    HasProdLocallyUniformlyOn (lin a) (P a) U := by
  unfold P lin
  simp_rw [sub_eq_add_neg]
  apply hasProdLocallyUniformlyOn_of_forall_compact op
  intro K hK hc
  rcases K.eq_empty_or_nonempty with e|ne
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, e] using tendstoUniformlyOn_empty
  obtain ⟨w, hw, hm⟩ := hc.exists_isMinOn ne continuous_re.continuousOn
  have hw' : 1 < w.re := hK hw
  have hu : Summable fun p : Primes => (p.val : ℝ) ^ (-w.re) :=
    (Real.summable_nat_rpow.mpr (show -w.re < -1 by linarith)).subtype Nat.Prime
  refine hu.hasProdUniformlyOn_one_add hc (.of_forall fun p z hz => ?_) ?_
  · rw [norm_neg, norm_mul, ha p, one_mul, q, norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le (pgt p).le (neg_le_neg (hm hz))
  · intro p
    exact (continuous_const.mul (show Continuous (q p) from
      (show Differentiable ℂ (q p) from fun s => (dq p s).differentiableAt).continuous)).neg.continuousOn

theorem dp {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U) :
    DifferentiableAt ℂ (P a) s := by
  refine ((loc ha).differentiableOn (.of_forall fun b => ?_) op).differentiableAt (op.mem_nhds hs)
  simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (s := U) (u := b)
    (f := lin a) (fun p _ z _ => (dl a p z).differentiableWithinAt)

theorem sumP {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U)
    (hn : P a s ≠ 0) :
    HasSum (fun p => logDeriv (lin a p) s) (logDeriv (P a) s) := by
  refine (logDeriv_tendsto op hs (loc ha) (.of_forall fun b => ?_) hn).congr fun b => ?_
  · simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (s := U) (u := b)
      (f := lin a) (fun p _ z _ => (dl a p z).differentiableWithinAt)
  · rw [logDeriv_fun_prod (fun p _ => nz ha hs p) (fun p _ => dl a p s)]

def coeff (a : ℂ) (p : Primes) (s : ℂ) (k : ℕ) :=
  (Real.log p.val : ℂ) * (a * q p s) ^ (k+1)

theorem localSum {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U)
    (p : Primes) : HasSum (coeff (a p) p s) (logDeriv (lin a p) s) := by
  have hd := (((dq p s).const_mul (a p)).const_sub 1).deriv
  change deriv (lin a p) s = _ at hd
  rw [logDeriv_apply, hd]
  have e : (Real.log p.val : ℂ) = log (p.val : ℂ) := by
    rw [ofReal_log (by positivity), ofReal_natCast]
  have h := (hasSum_geometric_of_norm_lt_one (small (p := p) hs (ha p))).mul_left
    ((Real.log p.val : ℂ) * (a p * q p s))
  unfold lin
  rw [show -(a p * (q p s * log (p.val : ℂ) * -1)) / (1 - a p * q p s) =
      (Real.log p.val : ℂ) * (a p * q p s) * (1 - a p * q p s)⁻¹ by rw [e, div_eq_mul_inv]; ring]
  exact h.congr_fun fun k => by unfold coeff; rw [pow_succ]; ring

def weight (x y z : ℂ) := 3 * x.re + 4 * y.re + z.re

theorem weight_sum {ι : Type} {f g h : ι → ℂ} {x y z : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) (hh : HasSum h z)
    (hn : ∀ i, 0 ≤ weight (f i) (g i) (h i)) : 0 ≤ weight x y z :=
  HasSum.nonneg hn ((((hasSum_re hf).mul_left 3).add ((hasSum_re hg).mul_left 4)).add
    (hasSum_re hh))

theorem trig (r : ℝ) (hr : 0 ≤ r) (v : ℂ) (hv : ‖v‖ = 1) :
    0 ≤ weight (r : ℂ) (r * v) (r * (v * v)) := by
  have h := Complex.sq_norm v
  rw [hv, one_pow, normSq_apply] at h
  have he : weight (r : ℂ) (r * v) (r * (v * v)) = 2 * r * (1 + v.re)^2 := by
    simp only [weight, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linear_combination r * h
  rw [he]
  positivity

def four (a : ℂ) (p : Primes) (s : ℂ) (k : ℕ) :=
  coeff 1 p s k + coeff 1 p s k + coeff a p s k + coeff (conj a) p s k

theorem four_eq (a : ℂ) (p : Primes) (s : ℂ) (k : ℕ) :
    four a p s k = ((Real.log p.val * (2 + 2 * (a^(k+1)).re) : ℝ) : ℂ) *
      (q p s)^(k+1) := by
  simp only [four, coeff, one_mul, mul_pow, ← map_pow]
  rw [ofReal_mul, ofReal_add, ← add_conj]
  push_cast
  ring

theorem qadd (p : Primes) (s t : ℂ) : q p (s + t) = q p s * q p t := by
  unfold q
  rw [neg_add, cpow_add _ _ (ppos p)]

theorem four_pos {a : ℂ} (ha : ‖a‖ = 1) (p : Primes) (σ : ℝ) (y : ℂ)
    (hy : y.re = 0) (k : ℕ) :
    0 ≤ weight (four a p σ k) (four a p (σ+y) k) (four a p (σ+y+y) k) := by
  have hb := abs_le.mp ((abs_re_le_norm (a^(k+1))).trans_eq
    (by rw [norm_pow, ha, one_pow] : ‖a^(k+1)‖ = 1))
  have hc : 0 ≤ 2 + 2 * (a^(k+1)).re := by linarith [hb.1]
  have hlog := Real.log_nonneg (pgt p).le
  have hq : q p σ = ((p.val : ℝ) ^ (-σ) : ℝ) := by
    rw [ofReal_cpow (by positivity), ofReal_neg, ofReal_natCast]; rfl
  have hv : ‖(q p y)^(k+1)‖ = 1 := by
    rw [norm_pow, q, norm_natCast_cpow_of_pos p.property.pos, neg_re, hy, neg_zero,
      Real.rpow_zero, one_pow]
  let r := Real.log p.val * (2 + 2 * (a^(k+1)).re) * ((p.val : ℝ) ^ (-σ))^(k+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have ht := trig r hr _ hv
  simp only [r, ofReal_mul, ofReal_pow] at ht
  simp only [four_eq, qadd, hq, mul_pow, ofReal_mul, mul_assoc]
  simpa only [mul_assoc] using ht

def ca (a : Primes → ℂ) (p : Primes) := conj (a p)
theorem unit1 (p : Primes) : ‖(1 : Primes → ℂ) p‖ = 1 := norm_one
theorem unitc {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) (p : Primes) : ‖ca a p‖ = 1 :=
  (norm_conj _).trans (ha p)

def primeTerm (a : Primes → ℂ) (s : ℂ) (p : Primes) :=
  logDeriv (lin 1 p) s + logDeriv (lin 1 p) s +
    logDeriv (lin a p) s + logDeriv (lin (ca a) p) s

theorem powers {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U)
    (p : Primes) : HasSum (four (a p) p s) (primeTerm a s p) :=
  (((localSum unit1 hs p).add (localSum unit1 hs p)).add (localSum ha hs p)).add
    (localSum (unitc ha) hs p)

def whole (a : Primes → ℂ) (s : ℂ) := P 1 s * P 1 s * P a s * P (ca a) s

theorem whole_diff {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U) :
    DifferentiableAt ℂ (whole a) s :=
  (((dp unit1 hs).mul (dp unit1 hs)).mul (dp ha hs)).mul (dp (unitc ha) hs)

theorem primes_sum {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1) {s : ℂ} (hs : s ∈ U)
    (hn : whole a s ≠ 0) : HasSum (primeTerm a s) (logDeriv (whole a) s) := by
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨h11,hb⟩ := mul_ne_zero_iff.mp hab
  have h1 := (mul_ne_zero_iff.mp h11).1
  have d1 := dp unit1 hs
  have db := dp ha hs
  have dc := dp (unitc ha) hs
  unfold whole
  rw [logDeriv_fun_mul s hab hc ((d1.fun_mul d1).fun_mul db) dc,
    logDeriv_fun_mul s h11 hb (d1.fun_mul d1) db, logDeriv_fun_mul s h1 h1 d1 d1]
  exact (((sumP unit1 hs h1).add (sumP unit1 hs h1)).add (sumP ha hs hb)).add
    (sumP (unitc ha) hs hc)

def tau (n : ℕ) : ℤ :=
  (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)

def traceP (p : ℕ) := (tau p : ℂ)^2 / (p : ℂ)^11 - 2

def fac (s : ℂ) (p : ℕ) :=
  if Nat.Prime p then
    let u := (p : ℂ) ^ (-s)
    ((1 - u) * (1 - traceP p * u + u^2))⁻¹
  else (1 : ℂ)

theorem root (p : Primes) : ∃ z : ℂ, ‖z‖ = 1 ∧ z + conj z = traceP p.val := by
  have hd : (tau p.val)^2 ≤ 4 * (p.val : ℤ)^11 :=
    ShimuraPos.tauBound p.val p.property
  have h : (tau p.val : ℝ)^2 ≤ 4 * (p.val : ℝ)^11 := by exact_mod_cast hd
  have hp := pgt p
  let x : ℝ := (tau p.val : ℝ)^2 / (p.val : ℝ)^11
  have hlo : 0 ≤ x := by unfold x; positivity
  have hhi : x ≤ 4 := (div_le_iff₀ (by positivity : (0:ℝ) < (p.val : ℝ)^11)).mpr h
  let y := (x - 2) / 2
  have hy : 0 ≤ 1 - y^2 := by
    unfold y
    nlinarith [mul_nonneg hlo (sub_nonneg.mpr hhi)]
  let z : ℂ := ⟨y, Real.sqrt (1 - y^2)⟩
  refine ⟨z, ?_, ?_⟩
  · have hn : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm, normSq_apply]
      change y * y + Real.sqrt (1-y^2) * Real.sqrt (1-y^2) = 1
      rw [← pow_two (Real.sqrt _), Real.sq_sqrt hy]
      ring
    nlinarith [norm_nonneg z]
  · rw [add_conj, show 2 * z.re = x - 2 by change 2 * ((x - 2) / 2) = _; ring]
    unfold traceP x
    push_cast
    rfl

theorem quadratic {z : ℂ} (hz : ‖z‖ = 1) (u : ℂ) :
    1 - (z + conj z) * u + u^2 = (1 - z * u) * (1 - conj z * u) := by
  have e : z * conj z = 1 := by rw [mul_conj, normSq_eq_norm_sq, hz, one_pow, ofReal_one]
  linear_combination -u^2 * e

theorem euler {L : ℂ → ℂ} (hL : ∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s))
    {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (ht : ∀ p, a p + conj (a p) = traceP p.val)
    {s : ℂ} (hs : s ∈ U) : riemannZeta s * L s * whole a s = 1 := by
  have hf : HasProd (fun p : Primes => fac s p.val) (L s) := by
    have hsub : Function.mulSupport (fac s) ⊆ {p | Nat.Prime p} := by
      intro p h
      change fac s p ≠ 1 at h
      by_contra he
      exact h (ite_eq_right he)
    exact (hasProd_subtype_iff_of_mulSupport_subset hsub).mpr (hL s hs)
  have h1 := (loc unit1).hasProd hs
  have hb := (loc ha).hasProd hs
  have hc := (loc (unitc ha)).hasProd hs
  have hp := ((riemannZeta_eulerProduct_hasProd hs).mul hf).mul
    (((h1.mul h1).mul hb).mul hc)
  refine (hp.congr_fun (g := fun _ => 1) ?_).unique hasProd_one
  intro p
  have hne := nz unit1 hs p
  have hbe := nz ha hs p
  have hce := nz (unitc ha) hs p
  have ef : fac s p.val = (lin 1 p s * (lin a p s * lin (ca a) p s))⁻¹ := by
    rw [fac, ite_eq_left p.property]
    change ((1 - q p s) * (1 - traceP p.val * q p s + q p s^2))⁻¹ = _
    rw [← ht p, quadratic (ha p)]
    simp [lin, ca]
  rw [ef, show 1 - (p.val : ℂ) ^ (-s) = lin 1 p s by simp [lin, q]]
  field_simp

theorem sign {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (F : ℂ → ℂ) (he : ∀ s ∈ U, F s * whole a s = 1) {s : ℂ} (hs : s ∈ U) :
    -(deriv F s / F s).re = (logDeriv (whole a) s).re := by
  have hn : whole a s ≠ 0 := (mul_ne_zero_iff.mp (show F s * whole a s ≠ 0 by
    rw [he s hs]; exact one_ne_zero)).2
  have eq : F =ᶠ[𝓝 s] (fun w => (whole a w)⁻¹) := by
    filter_upwards [op.mem_nhds hs] with w hw
    exact eq_inv_of_mul_eq_one_left (he w hw)
  rw [eq.deriv_eq, eq.eq_of_nhds, deriv_fun_inv'' (whole_diff ha hs) hn, logDeriv_apply,
    ← neg_re]
  congr 1
  field_simp

theorem finish {a : Primes → ℂ} (ha : ∀ p, ‖a p‖ = 1)
    (F : ℂ → ℂ) (he : ∀ s ∈ U, F s * whole a s = 1) :
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I)) := by
  have hn : ∀ s ∈ U, F s ≠ 0 ∧ whole a s ≠ 0 := fun s hs =>
    mul_ne_zero_iff.mp (by rw [he s hs]; exact one_ne_zero)
  dsimp only
  refine ⟨fun s hs => (hn s hs).1, ?_⟩
  intro σ t h
  let y : ℂ := t * I
  have hy : y.re = 0 := by simp [y]
  have h0 : (σ : ℂ) ∈ U := h
  have h1 : (σ : ℂ) + y ∈ U := by simpa [U, hy] using h
  have h2 : (σ : ℂ) + y + y ∈ U := by simpa [U, hy] using h
  rw [show (σ : ℂ) + 2 * t * I = σ + y + y by unfold y; ring,
      sign ha F he h0, sign ha F he h1, sign ha F he h2]
  refine weight_sum (primes_sum ha h0 (hn _ h0).2) (primes_sum ha h1 (hn _ h1).2)
    (primes_sum ha h2 (hn _ h2).2) (fun p => ?_)
  exact weight_sum (powers ha h0 p) (powers ha h1 p) (powers ha h2 p)
    (four_pos (ha p) p σ y hy)

end ShimuraPos
end

open ShimuraPos in
theorem Conjectures.Goldbach.Shimura1975PositiveLogDerivative : (by
  classical
  exact
    let tau (n : ℕ) : ℤ :=
      (Finset.prod (Finset.Icc 1 n) (fun m => (1 - (Polynomial.X : Polynomial ℤ) ^ m) ^ 24)).coeff (n - 1)
    let fac := fun (s : ℂ) (p : ℕ) =>
      if Nat.Prime p then
        let u := (p : ℂ) ^ (-s)
        ((1 - u) * (1 - ((tau p : ℂ)^2 / (p : ℂ)^11 - 2) * u + u^2))⁻¹
      else (1 : ℂ)
    ∀ L : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → HasProd (fac s) (L s)) →
    let F := fun s : ℂ => riemannZeta s * L s
    let A := fun s : ℂ => -(deriv F s / F s).re
    (∀ s : ℂ, 1 < s.re → F s ≠ 0) ∧
    (∀ σ t : ℝ, 1 < σ →
        0 ≤ 3 * A σ + 4 * A ((σ : ℂ) + t * Complex.I) + A ((σ : ℂ) + 2 * t * Complex.I))) := by
  intro _ _ L hL
  choose a ha ht using ShimuraPos.root
  exact ShimuraPos.finish ha (fun s => riemannZeta s * L s)
    (fun s hs => ShimuraPos.euler hL ha ht hs)
