import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
import Conjectures.Goldbach.Ogp07LocalLaw.Part1Base

namespace OgpLaw
open Conjectures.Goldbach.Ogp07.Common
open Filter
open scoped Classical
noncomputable section

theorem cf_mean (V : Sample) (S : ℕ × ℕ → ℝ) :
    cf V S = (∑ z ∈ V, cis (S z)) / (V.card : ℂ) := by
  unfold cf wt obs
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.mul_sum]
  rw [div_eq_inv_mul, ← Finset.sum_coe_sort V (fun z => cis (S z))]
  congr 1
  exact Fintype.sum_equiv V.equivFin.symm _ _ (fun _ => rfl)

theorem cis_lip (x y : ℝ) : ‖cis x - cis y‖ ≤ |x - y| := by
  have he : cis x - cis y = (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) * cis y := by
    unfold cis
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

namespace Trim
variable {k : ℕ} {P : Fin (k+1) → Polynomial ℤ}

def hits (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (z : ℕ × ℕ) (i : Fin (k+1)) : ℝ :=
  ∑ p ∈ primes P N, if (p : ℤ) ∣ polyVal P z i then (1 : ℝ) else 0

def mass (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) : ℝ := ∑ p ∈ primes P N, (1 : ℝ) / p

def distinct (P : Fin (k+1) → Polynomial ℤ) (z : ℕ × ℕ) (i : Fin (k+1)) : ℝ :=
  (polyVal P z i).toNat.primeFactors.card

def loss (l : ℝ) := l ^ (1/24 : ℝ)

/-- Injection into the product of the quotient interval and the row set.
The estimate applies also to prime powers larger than the width of a row. -/
theorem divisor_card (h : Family P) (N : ℕ) (i : Fin (k+1)) (d : ℕ) :
    d * ((polyValid P N).filter (fun z => (d : ℤ) ∣ polyVal P z i)).card ≤
      polyScale P * (polyBox P N).card := by
  let A := (polyValid P N).filter (fun z => (d : ℤ) ∣ polyVal P z i)
  let Y := Finset.Icc 1 ⌊(N : ℝ) ^ (1 / (PolyDeg P : ℝ))⌋₊
  let H := polyScale P * N
  let f := fun z => ((polyVal P z i).toNat / d, z.2)
  have eq (z) (hz : z ∈ A) : d * (f z).1 = (polyVal P z i).toNat := by
    apply Nat.mul_div_cancel'
    apply Int.natCast_dvd_natCast.mp
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hz
    rwa [Int.toNat_of_nonneg ((Finset.mem_filter.mp hv).2 i).le]
  have hm : A.card ≤ (Finset.Icc 1 (H / d) ×ˢ Y).card := by
    apply Finset.card_le_card_of_injOn f
    · intro z hz
      have hv := (Finset.mem_filter.mp hz).1
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (polyVal_mem_Icc_halfX (polyDeg_pos h.hk h.zero h.inj h.eval) hv i)
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,
        (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2⟩
      · have he := eq z hz
        by_contra! hn
        rw [show (f z).1 = 0 by omega, mul_zero] at he
        omega
      · exact Nat.div_le_div_right (hu.trans (Nat.div_le_self _ _))
    · intro z hz w hw he
      have hv := eq z hz
      rw [he, eq w hw] at hv
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2 i
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 i
      have hy := congrArg Prod.snd he
      change z.2 = w.2 at hy
      apply Prod.ext _ hy
      unfold polyVal at hv h1 h2
      rw [hy] at hv h1
      omega
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at hm
  change d * A.card ≤ polyScale P * (Finset.Icc 1 N ×ˢ Y).card
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc]
  refine (Nat.mul_le_mul_left d hm).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le H d)

open AnalyticNumberTheory.PrimeDistribution
open Conjectures.Goldbach.Mertens1874ThreePrimeTheoremsAux

lemma log_grows : Tendsto (fun N => Real.log (L N)) atTop atTop :=
  Real.tendsto_log_atTop.comp L_grows

lemma log_budget {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, a * Real.log (L N) ≤ b * L N ^ r := by
  filter_upwards [L_grows.eventually ((isLittleO_log_rpow_atTop hr).bound (div_pos hb ha)),
    L_grows.eventually_ge_atTop 1] with N h hL
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) r)] at h
  rw [div_mul_eq_mul_div] at h
  rw [mul_comm a]
  exact (le_div_iff₀ ha).mp h

/-- The real form of Mertens' estimate already rounds the endpoint down. -/
lemma mertens_bound {x : ℝ} (hx : 1 ≤ Real.log x) (hx0 : 0 < x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - Real.log (Real.log x)| ≤
      2 * mertensOneBound + |meisselMertensConstant| := by
  have hx2 : 2 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h := (abs_mertens_two_sub_le hx2).trans
    (div_le_self (mul_nonneg (by norm_num) mertensOneBound_pos.le) hx)
  simp only [one_div]
  rw [abs_le] at h ⊢
  constructor <;> linarith [le_abs_self meisselMertensConstant, neg_le_abs meisselMertensConstant]

lemma cutoff_bounds (h : Family P) :
    ∀ᶠ N : ℕ in atTop, primes P N ⊆ Nat.primesLE (polyScale P * N) ∧
      |mass P N - L N| ≤ 3 * Real.log (L N) := by
  let D := 10 * (PolyDeg P : ℝ)
  have hd : 1 ≤ D := by
    have : (1 : ℝ) ≤ PolyDeg P := by exact_mod_cast polyDeg_pos h.hk h.zero h.inj h.eval
    unfold D
    linarith
  filter_upwards [eventually_ge_atTop 2, L_grows.eventually_ge_atTop D,
    log_grows.eventually_ge_atTop (2 * mertensOneBound + |meisselMertensConstant|),
    log_budget (a:=2) (b:=1) (r:=1) (by norm_num) (by norm_num) (by norm_num)]
    with N hN hL hc hsmall
  rw [Real.rpow_one, one_mul] at hsmall
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn0 : 0 < (N : ℝ) := by linarith
  have hl := hd.trans hL
  have ho : 1 ≤ (order N : ℝ) := by
    suffices 1 ≤ order N by exact_mod_cast this
    exact Nat.le_floor (by simpa using Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 1/8))
  have hu : (order N : ℝ) ≤ L N :=
    (Nat.floor_le (Real.rpow_nonneg (zero_le_one.trans hl) _)).trans
      (Real.rpow_le_self_of_one_le hl (by norm_num))
  let d := D * (order N : ℝ)
  have hd1 : 1 ≤ d := one_le_mul_of_one_le_of_one_le hd ho
  have hd0 := zero_lt_one.trans_le hd1
  have hlog : Real.log d ≤ 2 * Real.log (L N) := by
    unfold d
    rw [Real.log_mul
      (zero_lt_one.trans_le hd).ne' (zero_lt_one.trans_le ho).ne', two_mul]
    exact add_le_add (Real.log_le_log (zero_lt_one.trans_le hd) hL)
      (Real.log_le_log (zero_lt_one.trans_le ho) hu)
  let x := (N : ℝ) ^ (1 / d)
  have hx : Real.log x = Real.log N / d := by
    unfold x
    rw [Real.log_rpow hn0]
    ring
  have hx1 : 1 ≤ Real.log x := by
    rw [hx, le_div_iff₀ hd0, one_mul]
    exact (Real.log_le_log_iff hd0 (Real.log_pos hn)).mp (hlog.trans hsmall)
  have he : Real.log (Real.log x) = L N - Real.log d := by
    rw [hx, Real.log_div (Real.log_pos hn).ne' hd0.ne']
    rfl
  have hp : primes P N = Nat.primesLE ⌊x⌋₊ := filter_eq _ _
  constructor
  · rw [hp]
    apply Nat.primesLE_mono
    have hfloor : ⌊x⌋₊ ≤ N := by
      exact_mod_cast (Nat.floor_le (by unfold x; positivity : 0 ≤ x)).trans
        (Real.rpow_le_self_of_one_le hn.le (div_le_self zero_le_one hd1))
    exact hfloor.trans (Nat.le_mul_of_pos_left _ (by have := polyScale_ge_16 P; omega))
  · unfold mass
    rw [hp]
    have hm := (mertens_bound hx1 (by unfold x; positivity)).trans hc
    rw [he, abs_le] at hm
    rw [abs_le]
    constructor <;> linarith [Real.log_nonneg hd1]

/-- Mertens at the cutoff, with log log z equal to L minus log (10 D r). -/
theorem center (h : Family P) :
    ∀ᶠ N : ℕ in atTop, |mass P N - L N| ≤ loss (L N) := by
  filter_upwards [cutoff_bounds h, log_budget (a:=3) (b:=1) (r:=1/24)
    (by norm_num) (by norm_num) (by norm_num)] with N hb hl
  rw [one_mul] at hl
  exact hb.2.trans hl

lemma scale_bound (P : Fin (k+1) → Polynomial ℤ) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ Nat.primesLE (polyScale P * N), (1 : ℝ) / p) ≤
      L N + 2 * Real.log (L N) := by
  have hs : 1 ≤ (polyScale P : ℝ) := by
    exact_mod_cast (show 1 ≤ polyScale P by have := polyScale_ge_16 P; omega)
  have hs0 := zero_lt_one.trans_le hs
  filter_upwards [eventually_ge_atTop (polyScale P),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    log_grows.eventually_ge_atTop (Real.log 2),
    log_grows.eventually_ge_atTop (2 * mertensOneBound + |meisselMertensConstant|)]
    with N hN hl h2 hc
  change 1 ≤ Real.log (N : ℝ) at hl
  have hn : (polyScale P : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 := hs0.trans_le hn
  let X : ℝ := ↑(polyScale P * N : ℕ)
  have he : Real.log X = Real.log (polyScale P : ℝ) + Real.log N := by
    unfold X
    rw [Nat.cast_mul, Real.log_mul hs0.ne' hn0.ne']
  have hx : 1 ≤ Real.log X := by linarith [Real.log_nonneg hs]
  have hb : Real.log (Real.log X) ≤ Real.log (L N) + L N := by
    refine (Real.log_le_log (zero_lt_one.trans_le hx)
      (show Real.log X ≤ 2 * Real.log N by linarith [Real.log_le_log hs0 hn])).trans ?_
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le hl).ne']
    exact add_le_add h2 le_rfl
  have hm := (mertens_bound hx (by unfold X; rw [Nat.cast_mul]; positivity)).trans hc
  unfold X at hm hb
  rw [Nat.floor_natCast, abs_le] at hm
  linarith

lemma average_budget (h : Family P) :
    ∀ᶠ N : ℕ in atTop,
      (polyScale P : ℝ) * (polyBox P N).card * (5 * Real.log (L N)) ≤
        (polyValid P N).card * loss (L N) := by
  obtain ⟨c,hc,hv⟩ := valid_density h
  have hs : 0 < (polyScale P : ℝ) := by
    exact_mod_cast (show 0 < polyScale P by have := polyScale_ge_16 P; omega)
  filter_upwards [hv, L_grows.eventually_ge_atTop 0,
    log_budget (a:=(polyScale P : ℝ) * 5) (r:=1/24) (by positivity) hc (by norm_num)]
    with N hN hl hb
  calc
    _ = (polyScale P * 5 * Real.log (L N)) * (polyBox P N).card := by ring
    _ ≤ c * L N ^ (1/24 : ℝ) * (polyBox P N).card :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = c * (polyBox P N).card * loss (L N) := by unfold loss; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hN.1 (Real.rpow_nonneg hl _)

def divides (P : Fin (k+1) → Polynomial ℤ) (i : Fin (k+1)) (z : ℕ × ℕ) (d : ℕ) : ℝ :=
  if (d : ℤ) ∣ polyVal P z i then 1 else 0

lemma divides_sum (h : Family P) (N : ℕ) (i : Fin (k+1)) {d : ℕ} (hd : 0 < d) :
    (∑ z ∈ polyValid P N, divides P i z d) ≤
      (polyScale P : ℝ) * (polyBox P N).card * (1 / d) := by
  unfold divides
  rw [Finset.sum_boole, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), mul_comm]
  exact_mod_cast divisor_card h N i d

lemma slot_range (h : Family P) {N : ℕ} {z : ℕ × ℕ} (hz : z ∈ polyValid P N)
    (i : Fin (k+1)) : 0 < (polyVal P z i).toNat ∧ (polyVal P z i).toNat ≤ polyScale P * N := by
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp
    (polyVal_mem_Icc_halfX (polyDeg_pos h.hk h.zero h.inj h.eval) hz i)
  exact ⟨ha,hb.trans (Nat.div_le_self _ _)⟩

lemma factors_subset {n X : ℕ} (hn : 0 < n) (hX : n ≤ X) :
    n.primeFactors ⊆ Nat.primesLE X := by
  intro p hp
  obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hb).trans hX, ha⟩

lemma omitted_eq (h : Family P) {N : ℕ} (hs : primes P N ⊆ Nat.primesLE (polyScale P * N))
    {z : ℕ × ℕ} (hz : z ∈ polyValid P N) (i : Fin (k+1)) :
    |distinct P z i - hits P N z i| =
      ∑ p ∈ Nat.primesLE (polyScale P * N) \ primes P N, divides P i z p := by
  obtain ⟨hn,hX⟩ := slot_range h hz i
  have he : distinct P z i = ∑ p ∈ Nat.primesLE (polyScale P * N), divides P i z p := by
    unfold distinct divides
    rw [Finset.sum_boole]
    congr 2
    ext p
    rw [Finset.mem_filter, ← Int.toNat_of_nonneg ((Finset.mem_filter.mp hz).2 i).le,
      Int.natCast_dvd_natCast]
    constructor
    · intro hp
      exact ⟨factors_subset hn hX hp, (Nat.mem_primeFactors.mp hp).2.1⟩
    · rintro ⟨hp,hd⟩
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2, hd, hn.ne'⟩
  rw [he, ← Finset.sum_sdiff hs]
  change |(_ + hits P N z i) - hits P N z i| = _
  rw [add_sub_cancel_right, abs_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => by unfold divides; split <;> norm_num

/-- For fixed y each positive slot value occurs at most once. Sum over
multiples above the prime cutoff, then apply the density bound and Mertens. -/
theorem omitted (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ i,
    (∑ z ∈ polyValid P N, |distinct P z i - hits P N z i|) ≤
      (polyValid P N).card * loss (L N) := by
  filter_upwards [cutoff_bounds h, scale_bound P, average_budget h] with N hc hs hb i
  let S := Nat.primesLE (polyScale P * N) \ primes P N
  have hm : (∑ p ∈ S, (1 : ℝ) / p) ≤ 5 * Real.log (L N) := by
    have he := Finset.sum_sdiff (f:=fun p : ℕ => (1 : ℝ) / p) hc.1
    have hl := (abs_le.mp hc.2).1
    unfold mass at hl
    unfold S
    linarith
  refine le_trans ?_ hb
  calc
    _ = ∑ p ∈ S, ∑ z ∈ polyValid P N, divides P i z p := by
      rw [Finset.sum_comm (s:=S)]
      exact Finset.sum_congr rfl fun z hz => omitted_eq h hc.1 hz i
    _ ≤ ∑ p ∈ S, (polyScale P : ℝ) * (polyBox P N).card * (1 / p) := by
      refine Finset.sum_le_sum fun p hp => divides_sum h N i ?_
      exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2.pos
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- Sum the geometric tail for each base, then telescope over all bases. -/
lemma power_mass {X : ℕ} (hX : 2 ≤ X) :
    (∑ p ∈ Finset.Icc 2 X, ∑ a ∈ Finset.Icc 2 X, (1 : ℝ) / (p ^ a : ℕ)) ≤ 1 := by
  let f (p : ℕ) := -(1 / ((p : ℝ) - 1))
  calc
    _ ≤ ∑ p ∈ Finset.Icc 2 X, (f (p+1) - f p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      have hp0 : 0 < (p : ℝ) := by linarith
      have hp1 : 0 < (p : ℝ) - 1 := by linarith
      let g (a : ℕ) := -((p : ℝ) / ((p : ℝ)^a * ((p : ℝ) - 1)))
      calc
        _ = ∑ a ∈ Finset.Icc 2 X, (g (a+1) - g a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold g
          rw [Nat.cast_pow, pow_succ]
          field_simp
          ring
        _ ≤ -g 2 := by
          rw [Finset.sum_Icc_sub hX]
          have hg : g (X+1) ≤ 0 := neg_nonpos.mpr (by positivity)
          linarith
        _ = f (p+1) - f p := by
          unfold f g
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          field_simp
          ring
    _ ≤ 1 := by
      rw [Finset.sum_Icc_sub hX]
      have h : f (X+1) ≤ 0 := by
        unfold f
        rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        exact neg_nonpos.mpr (by positivity)
      have hf : f 2 = -1 := by norm_num [f]
      linarith

lemma excess_per_prime {N : ℕ} {z : ℕ × ℕ} (hz : z ∈ polyValid P N) (i : Fin (k+1))
    {X : ℕ} (hX : (polyVal P z i).toNat ≤ X) {p : ℕ}
    (hp : p ∈ (polyVal P z i).toNat.primeFactors) :
    |((polyVal P z i).toNat.factorization p : ℝ) - 1| ≤
      ∑ a ∈ Finset.Icc 2 X, divides P i z (p ^ a) := by
  let n := (polyVal P z i).toNat
  obtain ⟨hp',hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have he : 1 ≤ n.factorization p := hp'.factorization_pos_of_dvd hn hd
  have hu : n.factorization p ≤ X := by
    rw [Nat.factorization_def n hp']
    exact (Nat.multiplicity_le_self _).trans hX
  calc
    _ = ∑ _a ∈ Finset.Icc 2 (n.factorization p), (1 : ℝ) := by
      change |(n.factorization p : ℝ) - 1| = _
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he)), Finset.sum_const,
        nsmul_eq_mul, mul_one, Nat.card_Icc, show n.factorization p + 1 - 2 =
          n.factorization p - 1 by omega, Nat.cast_sub he, Nat.cast_one]
    _ = ∑ a ∈ Finset.Icc 2 (n.factorization p), divides P i z (p ^ a) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hdvd : p ^ a ∣ n := (hp'.pow_dvd_iff_le_factorization hn).mpr (Finset.mem_Icc.mp ha).2
      have hi := Int.natCast_dvd_natCast.mpr hdvd
      unfold n at hi
      rw [Int.toNat_of_nonneg ((Finset.mem_filter.mp hz).2 i).le] at hi
      exact (ite_eq_left hi).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hu)
      intro a _ _
      unfold divides
      split <;> norm_num

lemma excess_bound (h : Family P) {N : ℕ} {z : ℕ × ℕ} (hz : z ∈ polyValid P N)
    (b : Fin (k+1) → Bool) (i : Fin (k+1)) :
    |(counts P b z i : ℝ) - distinct P z i| ≤
      ∑ p ∈ Finset.Icc 2 (polyScale P * N), ∑ a ∈ Finset.Icc 2 (polyScale P * N),
        divides P i z (p ^ a) := by
  let n := (polyVal P z i).toNat
  have hX := (slot_range h hz i).2
  have hnonneg (p a : ℕ) : 0 ≤ divides P i z (p ^ a) := by unfold divides; split <;> norm_num
  unfold counts distinct Conjectures.Goldbach.Ogp07.L2.arithCount
  split
  · have he : (n.primeFactorsList.length : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
      rw [← Nat.cast_sum]
      simp only [← Nat.primeFactorsList_count_eq, Nat.primeFactors, List.sum_toFinset_count_eq_length]
    have hc : (n.primeFactors.card : ℝ) = ∑ _p ∈ n.primeFactors, (1 : ℝ) := by simp
    rw [Int.cast_natCast, he, hc, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p hp => excess_per_prime hz i hX hp).trans ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
        (Nat.le_of_mem_primeFactors hp).trans hX⟩
    · exact fun p _ _ => Finset.sum_nonneg fun a _ => hnonneg p a
  · rw [Int.cast_natCast, sub_self, abs_zero]
    exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun a _ => hnonneg p a

/-- Charge occurrences after the first to prime powers with exponent at
least two. Their total reciprocal sum is at most the sum of 1/(n(n-1)). -/
theorem repeated (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Fin (k+1) → Bool) i,
    (∑ z ∈ polyValid P N, |(counts P b z i : ℝ) - distinct P z i|) ≤
      (polyValid P N).card * loss (L N) := by
  filter_upwards [average_budget h, log_grows.eventually_ge_atTop 1,
    eventually_ge_atTop 2] with N hb hl hN b i
  let X := polyScale P * N
  let S := Finset.Icc 2 X
  let C := (polyScale P : ℝ) * (polyBox P N).card
  have hx : 2 ≤ X := hN.trans (Nat.le_mul_of_pos_left _ (by have := polyScale_ge_16 P; omega))
  refine le_trans ?_ hb
  calc
    _ ≤ ∑ z ∈ polyValid P N, ∑ p ∈ S, ∑ a ∈ S, divides P i z (p ^ a) :=
      Finset.sum_le_sum fun _ hz => excess_bound h hz b i
    _ ≤ ∑ p ∈ S, ∑ a ∈ S, C * (1 / (p ^ a : ℕ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.sum_comm]
      have hp0 : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hp).1
      exact Finset.sum_le_sum fun a _ => divides_sum h N i (pow_pos hp0 a)
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((power_mass hx).trans (by linarith)) (by unfold C; positivity)

def delta (P : Fin (k+1) → Polynomial ℤ) (N : ℕ) (b : Fin (k+1) → Bool)
    (z : ℕ × ℕ) (i : Fin (k+1)) :=
  ((counts P b z i : ℝ) - L N) - (hits P N z i - mass P N)

theorem slot (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Fin (k+1) → Bool) i,
    (∑ z ∈ polyValid P N, |delta P N b z i|) ≤ (polyValid P N).card * (3 * loss (L N)) := by
  filter_upwards [center h, omitted h, repeated h] with N h1 h2 h3 b i
  calc
    _ ≤ ∑ z ∈ polyValid P N, (|(counts P b z i : ℝ) - distinct P z i| +
          |distinct P z i - hits P N z i| + loss (L N)) := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [show delta P N b z i = ((counts P b z i : ℝ) - distinct P z i) +
        (distinct P z i - hits P N z i) + (mass P N - L N) by unfold delta; ring]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) h1)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith only [h2 i, h3 b i]

theorem pointwise (N : ℕ) (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ)
    (ht : t ∈ cube k (window k (L N))) (z : ℕ × ℕ) :
    ‖wave (L N) (counts P b z) t - cis (truncSum P N t z)‖ ≤
      (∑ i, window k (L N) * |delta P N b z i|) / Real.sqrt (L N) := by
  have htr : truncSum P N t z =
      (∑ i, t i * (hits P N z i - mass P N)) / Real.sqrt (L N) := by
    unfold truncSum block hits mass
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold wave
  rw [htr]
  refine (cis_lip _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (Real.sqrt_nonneg _)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (ht i (Set.mem_univ _))) (abs_nonneg _)

theorem budget (k : ℕ) : ∀ᶠ l : ℝ in atTop,
    ((k+1 : ℕ) : ℝ) * window k l * (3 * loss l) / Real.sqrt l ≤ smallErr l := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/48)).eventually_ge_atTop
      (((k+1 : ℕ) : ℝ) * 3)] with l hl hc
  have hl' : 0 < l := by linarith
  have hw : window k l ≤ l ^ (1/48 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hl
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Real.sqrt_eq_rpow, smallErr, loss, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (((k+1 : ℕ) : ℝ) * 3) * window k l * l ^ (1/24 : ℝ) * l ^ (5/12 : ℝ) := by ring
    _ ≤ l ^ (1/48 : ℝ) * l ^ (1/48 : ℝ) * l ^ (1/24 : ℝ) * l ^ (5/12 : ℝ) := by
      have hw0 : 0 ≤ window k l := Real.rpow_nonneg hl'.le _
      gcongr
    _ = _ := by rw [← Real.rpow_add hl', ← Real.rpow_add hl', ← Real.rpow_add hl', one_mul]; norm_num

end Trim

open Trim

theorem trim {k : ℕ} {P : Fin (k+1) → Polynomial ℤ} (h : Family P) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Fin (k+1) → Bool) (t : Fin (k+1) → ℝ),
    t ∈ cube k (window k (L N)) →
    ‖phi (polyValid P N) (counts P b) (L N) t - cf (polyValid P N) (truncSum P N t)‖ ≤
      smallErr (L N) := by
  obtain ⟨_,_,hv⟩ := valid_density h
  filter_upwards [slot h, L_grows.eventually (budget k), hv, L_grows.eventually_ge_atTop 0]
    with N hs hb hn hl b t ht
  have hc : (0 : ℝ) < (polyValid P N).card := by exact_mod_cast Finset.card_pos.mpr hn.2
  have hw : 0 ≤ window k (L N) := Real.rpow_nonneg hl _
  rw [phi, cf_mean, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  refine le_trans ?_ hb
  refine div_le_iff₀ hc |>.mpr ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun z _ => pointwise (P:=P) N b t ht z)).trans ?_)
  rw [← Finset.sum_div, Finset.sum_comm, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ _i : Fin (k+1), window k (L N) * ((polyValid P N).card * (3 * loss (L N))) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs b i) hw
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end
end OgpLaw
