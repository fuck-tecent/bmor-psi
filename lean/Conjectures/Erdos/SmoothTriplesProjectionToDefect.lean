import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Conjectures.Erdos.SmoothTriplesCofactorEulerProduct
import Conjectures.Erdos.SmoothTriplesRankinDivisorTail
import Conjectures.Erdos.SmoothTriplesPoissonCurveWitness
import Conjectures.Erdos.SmoothTriplesPoissonPolynomialTransfer

-- Problem by lXiaoSel1: https://github.com/lXiaoSel1/two-point-local-limit-notes/blob/9c4f1e249c4166af9ad739db46807ac317e93a2b/three-consecutive-smooth/exact-density/exact-square-root-triples-reduction.zh.md
-- We use the four verified auxiliary theorems. The exponent estimates below
-- use two tilted measures, a finite Rankin mesh, and weighted Young.

noncomputable section
open Finset Filter
open scoped BigOperators Topology Classical
namespace SmoothDefect

def s : ℝ := 1 - Real.log 2
def S (X : ℝ) (m : ℕ) : ℝ :=
  if 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → ((p ^ 2 : ℕ) : ℝ) ≤ X then 1 else 0
def B (X : ℝ) (n : ℕ) : ℝ := (S X (n - 1) - s) * (S X (n + 1) - s)
def N (X : ℝ) := ⌊X⌋₊ - 1
def P (X : ℝ) := (Icc 2 (N X)).filter (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
def R (X : ℝ) := Real.log (Real.log X)
def T (X : ℝ) := R X / (20 * Real.log (R X))
def W (X : ℝ) := Real.log (T X)
def Y (X : ℝ) := Real.exp (3 * T X * W X / (5 * Real.log (W X)))
def I (X : ℝ) := range (N X + 1)
def J (X : ℝ) := (I X).filter
  (fun j : ℕ => 19 * W X / 100 < (j : ℝ) ∧ (j : ℝ) < 11 * W X / 5)
def A (X : ℝ) (p j : ℕ) :=
  (Icc 1 (min ⌊Y X⌋₊ (N X / p))).filter (fun d : ℕ =>
    Squarefree d ∧ d.primeFactors.card = j ∧
      ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X))
def m (X : ℝ) (j : ℕ) : ℝ :=
  (∑ p ∈ P X, ∑ d ∈ A X p j, ((N X / (p * d) : ℕ) : ℝ)) / X
def row (X : ℝ) (p d : ℕ) := ∑ q ∈ Icc 1 (N X / (p * d)), B X (p * d * q)
def b (X : ℝ) (j : ℕ) := (∑ p ∈ P X, ∑ d ∈ A X p j, row X p d) / X
def E (X : ℝ) := ∑ j ∈ J X, (b X j) ^ 2 / m X j
def D (X : ℝ) := (∑ p ∈ P X, ∑ q ∈ Icc 1 (N X / p), B X (p*q)) / X
def omegaX (X : ℝ) (q : ℕ) :=
  (q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))).card
def ZP (X : ℝ) := (Icc 2 ⌊Real.exp (T X)⌋₊).filter Nat.Prime
def G (X v : ℝ) := (∑ p ∈ P X, ∑ q ∈ Icc 1 (N X / p), v ^ omegaX X q) / X
def U (X u : ℝ) := ∏ l ∈ ZP X, (1 + u / (l : ℝ))
def F (X : ℝ) : Polynomial ℂ :=
  (∑ p ∈ P X, ∑ q ∈ Icc 1 (N X / p),
    Polynomial.C (B X (p*q) : ℂ) * (1 + Polynomial.X) ^ omegaX X q)
    * Polynomial.C (X : ℂ)⁻¹
def dt (X : ℝ) (p : ℕ) := (Icc 1 (N X / p)).filter (fun d : ℕ =>
  Squarefree d ∧ ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X))
def tr (X : ℝ) (p : ℕ) := (dt X p).filter (fun d : ℕ => (d : ℝ) ≤ Y X)
def tl (X : ℝ) (p : ℕ) := (dt X p).filter (fun d : ℕ => Y X < (d : ℝ))
def H (r : ℝ) := (639 / 1250 + r ^ 2) / 2
def M (X u : ℝ) := ∑ j ∈ I X, m X j * u ^ j
def ps (X : ℝ) := ∑ p ∈ P X, (1 : ℝ) / p

lemma absB (X : ℝ) (n : ℕ) : |B X n| ≤ 1 := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hu := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hs (m : ℕ) : |S X m - s| ≤ 1 := by
    unfold S s
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [B, abs_mul]
  exact (mul_le_mul (hs _) (hs _) (abs_nonneg _) zero_le_one).trans (by norm_num)

lemma absrow (X : ℝ) (p d : ℕ) : |row X p d| ≤ (N X / (p*d) : ℕ) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _ => absB _ _).trans ?_)
  simp [Nat.card_Icc]

lemma absb {X : ℝ} (hx : 0 < X) (j : ℕ) : |b X j| ≤ m X j := by
  rw [b, abs_div, abs_of_pos hx]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hx.le
  exact sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => absrow _ _ _)

lemma m_nonneg {X : ℝ} (hx : 0 < X) (j : ℕ) : 0 ≤ m X j :=
  (abs_nonneg _).trans (absb hx j)

lemma evalF (X : ℝ) (z : ℂ) : (F X).eval z =
    (∑ p ∈ P X, ∑ q ∈ Icc 1 (N X / p),
       (B X (p*q) : ℂ) * (1+z) ^ omegaX X q) / (X : ℂ) := by
  simp only [F, Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, div_eq_mul_inv]

lemma evalF_zero (X : ℝ) : (F X).eval 0 = (D X : ℂ) := by
  simp [evalF, D]

lemma tendsto_T : Tendsto T atTop atTop := by
  have hR : Tendsto R atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine tendsto_atTop.2 fun b => ?_
  let a := |b| + 1
  have ha : 0 < a := by unfold a; positivity
  have h : ∀ᶠ r : ℝ in atTop, Real.log r ≤ (1 / (20*a)) * r := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by positivity : (0 : ℝ) < 1 / (20*a)),
      eventually_ge_atTop (0 : ℝ)] with r hh hr
    simpa only [id_eq, Real.norm_eq_abs, abs_of_nonneg hr] using (le_abs_self (Real.log r)).trans hh
  filter_upwards [hR.eventually h, hR.eventually (eventually_gt_atTop 1)] with X hh hr
  have h1 : 0 < Real.log (R X) := Real.log_pos hr
  apply le_trans (show b ≤ a by dsimp [a]; linarith [le_abs_self b])
  rw [T, le_div_iff₀ (by positivity)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hh
  linarith

lemma tendsto_W : Tendsto W atTop atTop := Real.tendsto_log_atTop.comp tendsto_T
end SmoothDefect
end

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace SmoothDefect

lemma expand {X : ℝ} {q p : ℕ} (hq : q ∈ Icc 1 (N X / p)) (z : ℂ) :
    (1+z) ^ omegaX X q =
      ∑ d ∈ (dt X p).filter (fun d => d ∣ q), z ^ d.primeFactors.card := by
  classical
  let a := q.primeFactors.filter (fun l : ℕ => (l : ℝ) ≤ Real.exp (T X))
  have hq0 : q ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hq).1
  change (1+z) ^ a.card = _
  rw [← prod_const, prod_one_add]
  simp only [prod_const]
  symm
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (fun d _ => rfl)
  · intro d hd
    obtain ⟨hd, hdq⟩ := mem_filter.mp hd
    exact mem_powerset.mpr fun l hl =>
      mem_filter.mpr ⟨Nat.primeFactors_mono hdq hq0 hl, (mem_filter.mp hd).2.2 l hl⟩
  · intro d hd e he h
    have hd' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp hd).1).2.1
    have he' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp he).1).2.1
    rw [h, he'] at hd'
    exact hd'.symm
  · intro t ht
    let d := ∏ l ∈ t, l
    have hp : ∀ l ∈ t, Nat.Prime l :=
      fun l hl => Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_powerset.mp ht hl)).1
    have hd : d.primeFactors = t := Nat.primeFactors_prod hp
    have hdq := Nat.prod_primeFactors_dvd_iff (n := d) hq0
    rw [hd] at hdq
    have hdiv : d ∣ q := hdq.mpr fun l hl => (mem_filter.mp (mem_powerset.mp ht hl)).1
    have hf := Nat.squarefree_prod_primeFactors d
    rw [hd] at hf
    refine ⟨d, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hf, ?_⟩, hdiv⟩, hd⟩
    · exact Nat.one_le_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hq0 hdiv)
    · exact (Nat.le_of_dvd (mem_Icc.mp hq).1 hdiv).trans (mem_Icc.mp hq).2
    · rw [hd]
      exact fun l hl => (mem_filter.mp (mem_powerset.mp ht hl)).2

lemma sum_dvd {X : ℝ} {p d : ℕ} (hd : d ∈ dt X p) :
    (∑ q ∈ (Icc 1 (N X / p)).filter (fun q => d ∣ q), B X (p*q)) = row X p d := by
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [row, ← Nat.div_div_eq_div_mul]
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 h1,
      (Nat.mul_le_mul_left d h2).trans (Nat.mul_div_le _ d)⟩, dvd_mul_right _ _⟩
  · exact fun m _ k _ h => mul_left_cancel₀ hd0.ne' h
  · intro q hq
    obtain ⟨hq, m, rfl⟩ := mem_filter.mp hq
    obtain ⟨h1, h2⟩ := mem_Icc.mp hq
    refine ⟨m, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd0).mpr (by rwa [mul_comm])⟩, rfl⟩
    exact Nat.pos_of_mul_pos_left h1
  · intro m hm
    rw [mul_assoc]

lemma eval_by_d (X : ℝ) (z : ℂ) :
    (F X).eval z = (∑ p ∈ P X, ∑ d ∈ dt X p,
      (row X p d : ℂ) * z ^ d.primeFactors.card) / (X : ℂ) := by
  rw [evalF]
  congr 1
  apply sum_congr rfl
  intro p hp
  calc
    _ = ∑ q ∈ Icc 1 (N X / p), ∑ d ∈ dt X p,
        if d ∣ q then (B X (p*q) : ℂ) * z ^ d.primeFactors.card else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [expand hq, ← sum_filter, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, ← sum_mul, ← Complex.ofReal_sum, sum_dvd hd]

lemma layer_maps {X : ℝ} {p d : ℕ} (hd : d ∈ tr X p) :
    d.primeFactors.card ∈ I X := by
  have h := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
  have hs : d.primeFactors ⊆ Icc 1 (N X) := by
    intro l hl
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hl).pos,
      (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
        (Nat.dvd_of_mem_primeFactors hl)).trans (h.trans (Nat.div_le_self _ _))⟩
  rw [I, mem_range_succ_iff]
  simpa [Nat.card_Icc] using card_le_card hs

lemma layer_set (X : ℝ) (p j : ℕ) :
    (tr X p).filter (fun d => d.primeFactors.card = j) = A X p j := by
  ext d
  simp only [tr, dt, A, mem_filter, mem_Icc, le_min_iff, Nat.le_floor_iff (show 0 ≤ Y X from (Real.exp_pos _).le)]
  tauto

lemma sum_layer {K : Type*} [CommSemiring K] (X : ℝ) (a : ℕ → ℕ → K) (z : K) :
    ∑ p ∈ P X, ∑ d ∈ tr X p, a p d * z ^ d.primeFactors.card =
      ∑ j ∈ I X, (∑ p ∈ P X, ∑ d ∈ A X p j, a p d) * z ^ j := by
  simp_rw [sum_mul]
  rw [sum_comm (s := I X) (t := P X)]
  apply sum_congr rfl
  intro p _
  rw [← sum_fiberwise_of_maps_to (s := tr X p) (t := I X)
    (g := fun d : ℕ => d.primeFactors.card) (f := fun d => a p d * z ^ d.primeFactors.card)
    (fun _ hd => layer_maps hd)]
  refine sum_congr rfl fun j _ => ?_
  rw [← layer_set]
  exact sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]

lemma eval_tr (X : ℝ) (z : ℂ) :
    (∑ p ∈ P X, ∑ d ∈ tr X p, (row X p d : ℂ) * z ^ d.primeFactors.card) / (X : ℂ)
      = ∑ j ∈ I X, (b X j : ℂ) * z ^ j := by
  rw [sum_layer X (fun p d => (row X p d : ℂ)) z, sum_div]
  refine sum_congr rfl fun j hj => ?_
  simp only [b, Complex.ofReal_div, Complex.ofReal_sum, div_mul_eq_mul_div]

lemma M_tr (X u : ℝ) : M X u =
    (∑ p ∈ P X, ∑ d ∈ tr X p, ((N X / (p*d) : ℕ) : ℝ) * u ^ d.primeFactors.card) / X := by
  rw [sum_layer X (fun p d => ((N X / (p*d) : ℕ) : ℝ)) u, sum_div]
  exact sum_congr rfl fun j hj => div_mul_eq_mul_div₀ _ _ _

lemma eval_split (X : ℝ) (z : ℂ) :
    (F X).eval z = (∑ j ∈ I X, (b X j : ℂ) * z ^ j) +
      (∑ p ∈ P X, ∑ d ∈ tl X p, (row X p d : ℂ) * z ^ d.primeFactors.card) / (X : ℂ) := by
  rw [eval_by_d, ← eval_tr, ← add_div, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  simpa only [tr, tl, not_le] using (sum_filter_add_sum_filter_not (dt X p)
    (fun d : ℕ => (d : ℝ) ≤ Y X) (fun d => (row X p d : ℂ) * z ^ d.primeFactors.card)).symm
end SmoothDefect
end

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace SmoothDefect

lemma bound_U : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ u : ℝ, -1 ≤ u → u ≤ 4 → U X u ≤ K * Real.exp (W X * u) := by
  obtain ⟨a, c, hc, hm⟩ := SmoothTriplesMertens.mertens_reciprocal_sum
  refine ⟨Real.exp (4 * (|a| + c)), Real.exp_pos _, ?_⟩
  filter_upwards [tendsto_T.eventually (eventually_ge_atTop 1)] with X ht
  have hx : 2 ≤ Real.exp (T X) := by linarith [Real.add_one_le_exp (T X)]
  have hh := hm _ hx
  have hs : (range (⌊Real.exp (T X)⌋₊ + 1)).filter Nat.Prime = ZP X := by
    ext l
    simp only [ZP, mem_filter, mem_range_succ_iff, mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [hs, Real.log_exp] at hh
  change |(∑ l ∈ ZP X, (1:ℝ) / l) - (W X + a)| ≤ c / T X at hh
  have h1 : |(∑ l ∈ ZP X, (1:ℝ) / l) - W X| ≤ |a| + c := by
    have hle := hh.trans (div_le_self hc.le ht)
    rw [abs_le] at hle ⊢
    constructor <;> linarith [neg_le_abs a, le_abs_self a]
  intro u hu hv
  calc
    _ ≤ ∏ l ∈ ZP X, Real.exp (u / l) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro l hl
        have hl2 : (2:ℝ) ≤ l := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hl).1).1
        have hl0 : 0 < (l:ℝ) := by linarith
        have : -1 ≤ u / l := (le_div_iff₀ hl0).mpr (by linarith)
        linarith
      · intro l _
        simpa [add_comm] using Real.add_one_le_exp (u / l)
    _ = Real.exp (u * (∑ l ∈ ZP X, (1:ℝ) / l)) := by
      rw [← Real.exp_sum, mul_sum]
      simp only [mul_one_div]
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h := mul_le_mul (show |u| ≤ 4 by rw [abs_le]; constructor <;> linarith)
        h1 (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at h
      linarith [(le_abs_self _).trans h]

lemma bound_G : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ v : ℝ, 0 ≤ v → v ≤ 3 → G X v ≤ K * Real.exp (W X * (v-1)) := by
  obtain ⟨K,hK,hU⟩ := bound_U
  obtain ⟨C,hC,hG⟩ := Conjectures.Erdos.SmoothTriplesCofactorEulerProduct
  refine ⟨Real.log 2 * K + C, by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity, ?_⟩
  filter_upwards [hU, hG, tendsto_T.eventually (eventually_ge_atTop 1)] with X hu hg ht
  intro v hv hv3
  have ht0 : 0 < T X := by linarith
  have hw : 0 ≤ W X := Real.log_nonneg ht
  have hh : ‖(G X v : ℂ) - ((Real.log 2 * U X (v-1) : ℝ) : ℂ)‖ ≤ C / (T X) ^ 10 := by
    have h' := hg (v : ℂ) (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith)
    simp only [G, U, ZP, omegaX, N, P, T, R, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_prod, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    exact h'
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  have he : C / (T X)^10 ≤ C * Real.exp (W X * (v-1)) := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hC.le
    calc
      _ ≤ (T X)⁻¹ := inv_anti₀ ht0 (le_self_pow₀ ht (by norm_num : (10:ℕ) ≠ 0))
      _ = Real.exp (-W X) := by rw [W, Real.exp_neg, Real.exp_log ht0]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hmain := mul_le_mul_of_nonneg_left (hu (v-1) (by linarith) (by linarith))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith [(le_abs_self _).trans hh]

lemma bound_F_one : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ z : ℂ, ‖z‖ ≤ 2 → ‖(F X).eval z‖ ≤ K * Real.exp (W X * (‖1+z‖-1)) := by
  obtain ⟨K,hK,h⟩ := bound_G
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with X hg hx
  intro z hz
  have hv : ‖1+z‖ ≤ 3 := by simpa using (norm_add_le (1:ℂ) z).trans (by rw [norm_one]; linarith : ‖(1:ℂ)‖ + ‖z‖ ≤ 3)
  refine le_trans ?_ (hg _ (norm_nonneg _) hv)
  rw [evalF, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  apply div_le_div_of_nonneg_right _ hx.le
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (absB _ _)

lemma bound_ps : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ps X ≤ K := by
  obtain ⟨K,hK,h⟩ := bound_G
  refine ⟨4*K, by positivity, ?_⟩
  filter_upwards [h, eventually_ge_atTop (4:ℝ)] with X hg hx
  have hx0 : 0 < X := by linarith
  have hn : X ≤ 2 * (N X : ℝ) := by
    have hfloor : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; linarith)
    rw [N, Nat.cast_sub hfloor, Nat.cast_one]
    linarith [Nat.lt_floor_add_one X]
  have h1 : G X 1 ≤ K := by simpa using hg 1 zero_le_one (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4))
  simp only [G, one_pow, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel,
    ← mul_div_assoc, mul_sum, sum_div, ps]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp2, hpN⟩ := mem_Icc.mp (mem_filter.mp hp).1
  have hp0 : 0 < p := by omega
  have hpn : 1 ≤ N X / p := (Nat.le_div_iff_mul_le hp0).mpr (by simpa)
  have hnp : N X ≤ 2 * (N X / p) * p := by
    have hh := Nat.div_add_mod (N X) p
    have hm := Nat.mod_lt (N X) hp0
    nlinarith
  rw [div_le_div_iff₀ (by exact_mod_cast hp0 : 0 < (p : ℝ)) hx0]
  have hh : (N X : ℝ) ≤ 2 * ((N X / p : ℕ) : ℝ) * p := by exact_mod_cast hnp
  linarith

end SmoothDefect
end

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace SmoothDefect

lemma majorize {X u : ℝ} (hx : 0 < X) (hu : 0 ≤ u) (L : ℕ → Finset ℕ)
    (hl : ∀ p, L p ⊆ dt X p) (K : ℝ)
    (hk : ∀ p, ∑ d ∈ L p, u ^ d.primeFactors.card / (d:ℝ) ≤ K) :
    (∑ p ∈ P X, ∑ d ∈ L p, ((N X / (p*d) : ℕ) : ℝ) * u ^ d.primeFactors.card) / X
      ≤ ps X * K := by
  rw [sum_div, ps, sum_mul]
  apply sum_le_sum
  intro p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.1.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk p) (by positivity : (0:ℝ) ≤ 1/p))
  rw [sum_div, mul_sum]
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp (hl p hd)).1).1
  have hn : ((N X / (p*d) : ℕ) : ℝ) * (p*d : ℝ) ≤ X := by
    have ha : (N X:ℝ) ≤ X := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hx.le)
    apply le_trans _ ha
    exact_mod_cast Nat.div_mul_le_self (N X) (p*d)
  have hh := mul_le_mul_of_nonneg_right hn (pow_nonneg hu d.primeFactors.card)
  field_simp
  linarith

lemma sum_tr_bound {X u : ℝ} (hu : 0 ≤ u) (p : ℕ) :
    ∑ d ∈ tr X p, u ^ d.primeFactors.card / (d:ℝ) ≤ U X u := by
  rw [U, prod_one_add]
  apply sum_le_sum_of_injOn Nat.primeFactors
  · intro d hd e he h
    have hd' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp hd).1).2.1
    have he' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp he).1).2.1
    rw [h, he'] at hd'
    exact hd'.symm
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    apply mem_powerset.mpr
    intro l hl
    have hp := Nat.prime_of_mem_primeFactors hl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,
      Nat.le_floor ((mem_filter.mp (mem_filter.mp hd).1).2.2 l hl)⟩, hp⟩
  · intro d hd
    have hd' := Nat.prod_primeFactors_of_squarefree (mem_filter.mp (mem_filter.mp hd).1).2.1
    rw [prod_div_distrib, prod_const, ← Nat.cast_prod, hd']
  · exact fun t _ _ => prod_nonneg fun _ _ => by positivity

lemma bound_M : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ u : ℝ, 0 ≤ u → u ≤ 4 → M X u ≤ K * Real.exp (W X * u) := by
  obtain ⟨a,ha,hp⟩ := bound_ps
  obtain ⟨c,hc,hU⟩ := bound_U
  refine ⟨a*c, by positivity, ?_⟩
  filter_upwards [hp, hU, eventually_gt_atTop (0:ℝ)] with X hp hu hx
  intro u hu0 hu4
  rw [M_tr, mul_assoc]
  refine (majorize hx hu0 (tr X) (fun p => filter_subset _ _) (U X u) (sum_tr_bound hu0)).trans ?_
  exact mul_le_mul hp (hu u (by linarith) hu4) (prod_nonneg fun _ _ => by positivity) ha.le

lemma rankin (u : ℝ) (hu : 0 < u) :
    ∀ᶠ X : ℝ in atTop, ∀ p : ℕ, (∑ d ∈ tl X p, u ^ d.primeFactors.card / (d:ℝ)) ≤
      Real.exp (W X * (u - 53/100)) := by
  have h := Conjectures.Erdos.SmoothTriplesRankinDivisorTail
    u (3/5) (1/100) hu (by norm_num) (by norm_num)
  filter_upwards [tendsto_T.eventually h, tendsto_T.eventually (eventually_gt_atTop 0)] with X hX ht
  intro p
  have h' := hX (N X / p)
  dsimp only at h'
  have hY : Real.exp (3 / 5 * T X * Real.log (T X) / Real.log (Real.log (T X))) = Y X := by
    unfold Y W
    congr 1
    ring
  rw [hY, Real.rpow_def_of_pos ht] at h'
  have htl : tl X p = (Icc 1 (N X / p)).filter (fun d : ℕ =>
      Y X < (d:ℝ) ∧ Squarefree d ∧ ∀ l ∈ d.primeFactors, (l:ℝ) ≤ Real.exp (T X)) := by
    ext d
    simp only [tl, dt, mem_filter]
    tauto
  rw [htl]
  exact h'.trans_eq (by unfold W; congr 2; ring)

lemma rankin_uniform : ∀ᶠ X : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 2 → ∀ p : ℕ,
    ∑ d ∈ tl X p, r ^ d.primeFactors.card / (d:ℝ) ≤ Real.exp (W X * H r) := by
  let v : Fin 9 → ℝ := fun i => ((i.val:ℝ)+1)/4
  have hall : ∀ᶠ X : ℝ in atTop, ∀ i : Fin 9, ∀ p : ℕ,
      (∑ d ∈ tl X p, (v i) ^ d.primeFactors.card / (d:ℝ)) ≤
        Real.exp (W X * (v i - 53/100)) :=
    eventually_all.mpr fun i => rankin _ (by dsimp [v]; positivity)
  filter_upwards [hall, tendsto_W.eventually (eventually_ge_atTop 0)] with X hh hw
  intro r hr hr2 p
  have hi : ⌊4*r⌋₊ < 9 := by
    rw [Nat.floor_lt (by positivity)]
    norm_num; linarith
  let i : Fin 9 := ⟨⌊4*r⌋₊, hi⟩
  have hv : r ≤ v i := by dsimp [i,v]; linarith [Nat.lt_floor_add_one (4*r)]
  have hv' : v i - 53/100 ≤ H r := by
    dsimp [i,v,H]
    nlinarith [Nat.floor_le (by positivity : 0 ≤ 4*r), sq_nonneg (r-1)]
  refine le_trans ?_ ((hh i p).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv' hw)))
  exact sum_le_sum fun d hd => div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hv _) (by positivity)

lemma bound_tail : ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ 2 →
    ‖(∑ p ∈ P X, ∑ d ∈ tl X p, (row X p d : ℂ) * z ^ d.primeFactors.card) / (X : ℂ)‖
      ≤ K * Real.exp (W X * H ‖z‖) := by
  obtain ⟨K,hK,hp⟩ := bound_ps
  refine ⟨K,hK,?_⟩
  filter_upwards [hp, rankin_uniform, eventually_gt_atTop (0:ℝ)] with X hp h hx
  intro z hz
  refine le_trans ?_ ((majorize hx (norm_nonneg z) (tl X) (fun p => filter_subset _ _) _
    (h _ (norm_nonneg _) hz)).trans (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le))
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  apply div_le_div_of_nonneg_right _ hx.le
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (absrow _ _ _) (by positivity)
end SmoothDefect
end

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace SmoothDefect

lemma low_cost {r : ℝ} :
    r / (23/10) + (19/100) * Real.log (23/10) ≤ H r := by
  have hl : Real.log (23/10) ≤ 84/100 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 84/100) 6)
    norm_num [sum_range_succ, Nat.factorial]
  unfold H
  nlinarith [sq_nonneg (r - 10/23)]

lemma high_cost {r : ℝ} :
    r / (2/3) + (11/5) * Real.log (2/3) ≤ H r := by
  have hl := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num) 1
  norm_num at hl
  have hm : Real.log (2/3) = -Real.log (3/2) := by
    rw [← Real.log_inv]
    norm_num
  unfold H
  rw [hm]
  nlinarith [sq_nonneg (r-3/2)]

lemma tilt {X r : ℝ} (hx : 0 < X) (hr : 0 ≤ r) (j : ℕ) {a c : ℝ}
    (ha : 0 < a) (hj : (j:ℝ) * Real.log a ≤ W X * c) :
    |b X j| * r ^ j ≤ m X j * (r/a)^j * Real.exp (W X * c) := by
  calc
    _ ≤ m X j * r ^ j := mul_le_mul_of_nonneg_right (absb hx j) (pow_nonneg hr _)
    _ = m X j * (r/a)^j * Real.exp ((j:ℝ)*Real.log a) := by
      rw [Real.exp_nat_mul, Real.exp_log ha, mul_assoc, ← mul_pow, div_mul_cancel₀ _ ha.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hj)
      (mul_nonneg (m_nonneg hx _) (by positivity))

lemma outside {X r : ℝ} (hx : 0 < X) (hr : 0 ≤ r) {j : ℕ} (hj : j ∈ I X)
    (hn : j ∉ J X) :
    |b X j| * r ^ j ≤
      m X j * (r/(23/10))^j * Real.exp (W X * (19/100 * Real.log (23/10))) +
      m X j * (r/(2/3))^j * Real.exp (W X * (11/5 * Real.log (2/3))) := by
  have hm := m_nonneg hx j
  by_cases hlow : (j:ℝ) ≤ 19 * W X / 100
  · refine le_add_of_le_of_nonneg (tilt hx hr j (by norm_num) ?_) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hlow (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 23/10))]
  · have hhigh : 11 * W X / 5 ≤ (j:ℝ) :=
      le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj, not_le.mp hlow,h⟩)
    refine le_add_of_nonneg_of_le (by positivity) (tilt hx hr j (by norm_num) ?_)
    linarith [mul_le_mul_of_nonpos_right hhigh
      (Real.log_nonpos (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))]

lemma young_layer {X r a : ℝ} (hx : 0 < X) (ha : 0 < a) (j : ℕ) :
    |b X j| * r ^ j ≤ (b X j)^2 / m X j * a + m X j * (r^2)^j / a := by
  rcases (m_nonneg hx j).eq_or_lt with hm | hm
  · have hb : b X j = 0 := abs_nonpos_iff.mp ((absb hx j).trans hm.ge)
    simp [← hm, hb]
  · have hsq := sq_nonneg (a * |b X j| - m X j * r ^ j)
    have he : (r^2)^j = (r^j)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [he]
    have hsq' := sq_nonneg (a * |b X j| + m X j * r ^ j)
    simp only [sub_sq,add_sq,mul_pow,sq_abs] at hsq hsq'
    field_simp
    linarith only [hsq, hsq']

lemma sum_layer_estimate {X r a : ℝ} (hx : 0 < X) (hr : 0 ≤ r) (ha : 0 < a) :
    (∑ j ∈ I X, |b X j| * r ^ j) ≤
      M X (r/(23/10)) * Real.exp (W X * (19/100 * Real.log (23/10))) +
      M X (r/(2/3)) * Real.exp (W X * (11/5 * Real.log (2/3))) +
      (E X * a + M X (r^2) / a) := by
  have hJ : J X ⊆ I X := filter_subset _ _
  have hid : E X = ∑ j ∈ I X, if j ∈ J X then (b X j)^2 / m X j else 0 := by
    rw [← sum_filter, show (I X).filter (fun j => j ∈ J X) = J X by
      ext j
      exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hJ h, h⟩⟩]
    rfl
  rw [hid]
  simp only [M, sum_mul, sum_div, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hm := m_nonneg hx j
  by_cases h : j ∈ J X
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_of_le (by positivity) (young_layer hx ha j)
  · rw [ite_eq_right h, zero_mul, zero_add]
    exact le_add_of_le_of_nonneg (outside hx hr hj h) (by positivity)

lemma layer_bound {X r c k : ℝ} (hx : 0 < X) (hw : 0 ≤ W X) (hr : 0 ≤ r) (hr2 : r ≤ 2)
    (hk : 0 < k) (ht : 0 < T X) (he : E X ≤ c * (T X) ^ ((639:ℝ)/1250))
    (hm : ∀ u : ℝ, 0 ≤ u → u ≤ 4 → M X u ≤ k * Real.exp (W X * u)) :
    (∑ j ∈ I X, |b X j| * r ^ j) ≤ (3*k+c) * Real.exp (W X * H r) := by
  let a := Real.exp (W X * (H r - 639/1250))
  have ha : 0 < a := Real.exp_pos _
  have htilt (u v : ℝ) (hu : 0 ≤ u) (hu4 : u ≤ 4) (huv : u + v ≤ H r) :
      M X u * Real.exp (W X * v) ≤ k * Real.exp (W X * H r) := by
    apply le_trans (mul_le_mul_of_nonneg_right (hm u hu hu4) (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huv hw)) hk.le
  have hlow := htilt _ _ (by positivity) (by linarith) (low_cost (r:=r))
  have hhigh := htilt _ _ (by positivity) (by linarith) (high_cost (r:=r))
  have hE : E X * a ≤ c * Real.exp (W X * H r) := by
    apply le_trans (mul_le_mul_of_nonneg_right he ha.le)
    rw [Real.rpow_def_of_pos ht, mul_assoc, show Real.log (T X) = W X from rfl]
    unfold a
    rw [← Real.exp_add]
    exact le_of_eq (by congr 2; ring)
  have hM : M X (r^2) / a ≤ k * Real.exp (W X * H r) := by
    apply le_trans (div_le_div_of_nonneg_right (hm _ (sq_nonneg r) (by nlinarith)) ha.le)
    unfold a
    rw [mul_div_assoc, ← Real.exp_sub]
    exact le_of_eq (by unfold H; congr 2; ring)
  exact (sum_layer_estimate hx hr ha).trans (by linarith)
end SmoothDefect
end

noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace SmoothDefect

lemma bound_F_two (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      E X ≤ C * (T X) ^ ((639 : ℝ) / 1250)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖(F X).eval z‖ ≤ K * Real.exp (W X * H ‖z‖) := by
  obtain ⟨c,hc,hE⟩ := h
  obtain ⟨k,hk,hM⟩ := bound_M
  obtain ⟨a,ha,htl⟩ := bound_tail
  refine ⟨3*k+c+a,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_T.eventually (eventually_gt_atTop 0),
    tendsto_W.eventually (eventually_ge_atTop 0), hE, hM, htl] with X hx ht hw he hm hl
  intro z hz
  rw [eval_split, add_mul (3*k+c) a]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hl z hz))
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow] using
    layer_bound hx hw (norm_nonneg z) hz hk ht he hm

lemma transfer (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      E X ≤ C * (T X) ^ ((639 : ℝ) / 1250)) : Tendsto D atTop (𝓝 0) := by
  obtain ⟨f,hf⟩ := Conjectures.Erdos.SmoothTriplesPoissonCurveWitness
  obtain ⟨a, ha, h1⟩ := bound_F_one
  obtain ⟨c, hc, h2⟩ := bound_F_two h
  have ht : Tendsto (fun X => (a+c) * Real.exp (-W X / 100000000000)) atTop (𝓝 0) := by
    have hlim := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_W.atTop_div_const (by norm_num : (0:ℝ) < 100000000000))
    simpa only [Function.comp_def, neg_div, mul_zero] using hlim.const_mul (a+c)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [h1, h2, tendsto_W.eventually (eventually_ge_atTop 0)] with X hh1 hh2 hw
  rw [← Complex.norm_real, ← evalF_zero]
  apply Conjectures.Erdos.SmoothTriplesPoissonPolynomialTransfer f _ _ _ hf hw
    (by positivity : 0 < a+c)
  intro z hz _
  change ‖(F X).eval z‖ ≤ (a+c) * Real.exp (W X * min (‖1+z‖-1) (H ‖z‖))
  rcases le_total (‖1+z‖-1) (H ‖z‖) with hle | hle
  · rw [min_eq_left hle]
    exact (hh1 z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · rw [min_eq_right hle]
    exact (hh2 z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
end SmoothDefect
end

theorem Conjectures.Erdos.SmoothTriplesProjectionToDefect : (by
  classical
  exact
    let s : ℝ := 1 - Real.log 2
    let B := fun (X : ℝ) (n : ℕ) =>
      let S := fun m : ℕ =>
        if 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → ((p ^ 2 : ℕ) : ℝ) ≤ X then (1 : ℝ) else 0
      (S (n - 1) - s) * (S (n + 1) - s)
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let P := fun X : ℝ => (Finset.Icc 2 (N X)).filter
      (fun p : ℕ => p.Prime ∧ X < ((p ^ 2 : ℕ) : ℝ))
    let R := fun X : ℝ => Real.log (Real.log X)
    let T := fun X : ℝ => R X / (20 * Real.log (R X))
    let W := fun X : ℝ => Real.log (T X)
    let Y := fun X : ℝ => Real.exp (3 * T X * W X / (5 * Real.log (W X)))
    let J := fun X : ℝ => (Finset.range (N X + 1)).filter
      (fun j : ℕ => 19 * W X / 100 < (j : ℝ) ∧ (j : ℝ) < 11 * W X / 5)
    let A := fun (X : ℝ) (p j : ℕ) =>
      (Finset.Icc 1 (min ⌊Y X⌋₊ (N X / p))).filter (fun d : ℕ =>
        Squarefree d ∧ d.primeFactors.card = j ∧
          ∀ l ∈ d.primeFactors, (l : ℝ) ≤ Real.exp (T X))
    let m := fun (X : ℝ) (j : ℕ) =>
      (∑ p ∈ P X, ∑ d ∈ A X p j, ((N X / (p * d) : ℕ) : ℝ)) / X
    let b := fun (X : ℝ) (j : ℕ) =>
      (∑ p ∈ P X, ∑ d ∈ A X p j,
        ∑ q ∈ Finset.Icc 1 (N X / (p * d)), B X (p * d * q)) / X
    let E := fun X : ℝ => ∑ j ∈ J X, (b X j) ^ 2 / m X j
    let D := fun X : ℝ =>
      (∑ p ∈ P X, ∑ q ∈ Finset.Icc 1 (N X / p), B X (p*q)) / X
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      E X ≤ C * (T X) ^ ((639 : ℝ) / 1250)) →
      Filter.Tendsto D Filter.atTop (nhds 0)) := by
  exact SmoothDefect.transfer
