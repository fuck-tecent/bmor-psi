import Mathlib
import Conjectures.Goldbach.RhShortIntervalLarge
import Conjectures.Cuts.Task24f96fe2b619ebde398d2004

namespace ReversePairs
open Finset

private lemma reverseOrder (I : Finset ℕ) (f : ℕ → ℝ) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ I I ∧
      ∀ i ∈ I, ∀ j ∈ I, f i < f j → f (σ j) ≤ f (σ i) := by
  let e := (Fintype.equivFin ↥I).symm
  let a := fun i => f (e i).val
  let b := (Tuple.sort a).trans e
  let c := (Tuple.sortDesc a).trans e
  let p := b.symm.trans c
  let σ := fun i => if h : i ∈ I then (p ⟨i,h⟩).val else i
  have ev (i : ↥I) : σ i.val = (p i).val := dite_eq_left i.property
  refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [ev ⟨i,hi⟩]
    exact (p _).property
  · intro i hi j hj eq
    rw [ev ⟨i,hi⟩, ev ⟨j,hj⟩] at eq
    exact congrArg Subtype.val (p.injective (Subtype.ext eq))
  · intro i hi
    let x : ↥I := ⟨i,hi⟩
    exact ⟨(p.symm x).val, (p.symm x).property, (ev _).trans
      (congrArg Subtype.val (p.apply_symm_apply x))⟩
  · intro i hi j hj h
    rw [ev ⟨i,hi⟩, ev ⟨j,hj⟩]
    apply Tuple.antitone_sortDesc a
    by_contra! he
    have hh : f (b (b.symm ⟨j,hj⟩)).val ≤ f (b (b.symm ⟨i,hi⟩)).val :=
      Tuple.monotone_sort a he.le
    rw [b.apply_symm_apply, b.apply_symm_apply] at hh
    exact h.not_ge hh

private lemma reindex {I : Finset ℕ} {σ : ℕ → ℕ} (hs : Set.BijOn σ I I) (f : ℕ → ℝ) :
    ∑ i ∈ I, f (σ i) = ∑ i ∈ I, f i :=
  sum_nbij σ (fun _ hi => hs.mapsTo hi) hs.injOn hs.surjOn (fun _ _ => rfl)

private noncomputable def up (x u : ℝ) := max (x-u) 0

private lemma jump (x u v t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (htv : t < v)
    (h : u < |x| → v ≤ |x|) :
    up x u - up x v = if t < x then v-u else 0 := by
  unfold up
  by_cases hx : u < x
  · have e := h (hx.trans_le (le_abs_self _))
    rw [abs_of_pos (hu.trans_lt hx)] at e
    rw [ite_eq_left (htv.trans_le e), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  rw [ite_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

private noncomputable def gap (f : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ) (u : ℝ) :=
  up (f i) u - up (-f (σ i)) u

private lemma oneSign (I : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, 0 < g i → g j < 0 → False) :
    ∑ i ∈ I, |g i| = |∑ i ∈ I, g i| := by
  by_cases hp : ∃ i ∈ I, 0 < g i
  · obtain ⟨i,hi,hi'⟩ := hp
    have hn : ∀ j ∈ I, 0 ≤ g j := fun j hj => le_of_not_gt (h i hi j hj hi')
    rw [abs_of_nonneg (sum_nonneg hn)]
    exact sum_congr rfl fun j hj => abs_of_nonneg (hn _ hj)
  push Not at hp
  rw [abs_of_nonpos (sum_nonpos hp), ← sum_neg_distrib]
  exact sum_congr rfl fun j hj => abs_of_nonpos (hp _ hj)

private lemma layerStep (I : Finset ℕ) (f : ℕ → ℝ) (σ : ℕ → ℕ) (hs : Set.BijOn σ (I : Set ℕ) I)
    (hr : ∀ i ∈ I, ∀ j ∈ I, f i < f j → f (σ j) ≤ f (σ i))
    (u v t : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (htv : t < v)
    (h : ∀ i ∈ I, u < |f i| → v ≤ |f i|) :
    (∑ i ∈ I, |gap f σ i u|) - (∑ i ∈ I, |gap f σ i v|) ≤
    |(((I.filter fun i => t < f i).card:ℝ) - ((I.filter fun i => f i < -t).card:ℝ)) * (v-u)| := by
  let g := fun i => (if t < f i then v-u else 0) - (if f (σ i) < -t then v-u else 0)
  have key : ∀ i ∈ I, gap f σ i u - gap f σ i v = g i := by
    intro i hi
    unfold gap g
    rw [sub_sub_sub_comm, jump (f i) u v t hu hut htv (h i hi),
      jump (-f (σ i)) u v t hu hut htv (by rw [abs_neg]; exact h _ (hs.mapsTo hi))]
    split_ifs <;> first | rfl | linarith
  have same : ∀ i ∈ I, ∀ j ∈ I, 0 < g i → g j < 0 → False := by
    intro i hi j hj hi' hj'
    have a : t < f i ∧ ¬ f (σ i) < -t := by
      unfold g at hi'
      split_ifs at hi' <;> first | exact ⟨by assumption, by assumption⟩ | linarith
    have b : ¬ t < f j ∧ f (σ j) < -t := by
      unfold g at hj'
      split_ifs at hj' <;> first | exact ⟨by assumption, by assumption⟩ | linarith
    exact a.2 (lt_of_le_of_lt (hr j hj i hi ((le_of_not_gt b.1).trans_lt a.1)) b.2)
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ I, |g i| := by
      apply sum_le_sum
      intro i hi
      rw [← key i hi]
      exact abs_sub_abs_le_abs_sub _ _
    _ = _ := by
      rw [oneSign I g same]
      unfold g
      rw [sum_sub_distrib, reindex hs (fun i => if f i < -t then v-u else 0),
        ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, sub_mul]

-- The finite threshold induction and the analytic estimates below are adapted
-- from sputnikl957, TriangleLogSaving.W07 (f7aebd4), under Apache 2.0.
-- Here the potential sums unsigned discrepancies after reversing the ranks.
private lemma signedUnit (p q : ℕ) (h : |(p:ℝ)-q| < 1) : (p:ℝ)-q = 0 := by
  obtain ⟨hm, hp⟩ := abs_lt.mp h
  have h₁ : (p:ℝ) < (q:ℝ)+1 := by linarith
  have h₂ : (q:ℝ) < (p:ℝ)+1 := by linarith
  have he : p = q := le_antisymm
    (Nat.le_of_lt_succ (by exact_mod_cast h₁))
    (Nat.le_of_lt_succ (by exact_mod_cast h₂))
  rw [he, sub_self]

set_option maxHeartbeats 800000 in
private lemma integrated (I : Finset ℕ) (f : ℕ → ℝ) (σ : ℕ → ℕ)
    (hs : Set.BijOn σ (I : Set ℕ) I)
    (hr : ∀ i ∈ I, ∀ j ∈ I, f i < f j → f (σ j) ≤ f (σ i))
    (L A : ℝ) (hl : 2 ≤ L) (ha : 0 < A)
    (ht : ∀ u : ℝ, L ≤ u → Real.sqrt u * |(((I.filter fun i => u < f i).card:ℝ) -
      ((I.filter fun i => f i < -u).card:ℝ))| ≤ A*L) :
    (∑ i ∈ I, |gap f σ i L|) ≤ 2*A*(A+1)*L^2 := by
  have lp : 0 < L := by linarith
  let R := (A+1)*L
  have rp : 0 < R := by unfold R; positivity
  let J := fun t : ℝ => ((I.filter fun i => t < f i).card:ℝ) -
    ((I.filter fun i => f i < -t).card:ℝ)
  let H := fun u : ℝ => ∑ i ∈ I, |gap f σ i u|
  let T := fun u : ℝ => I.filter fun i => u < |f i|
  have bound : ∀ k : ℕ, ∀ u : ℝ, L ≤ u → (T u).card = k →
      H u ≤ 2*A*L * max (R-Real.sqrt u) 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u hu hku
      have up := lp.trans_le hu
      by_cases ne : (T u).Nonempty
      · obtain ⟨i, hi, hmin⟩ := (T u).exists_min_image (fun j => |f j|) ne
        let v := |f i|
        have uv : u < v := (mem_filter.mp hi).2
        have hv : ∀ j ∈ I, u < |f j| → v ≤ |f j| :=
          fun j hj hj' => hmin j (mem_filter.mpr ⟨hj, hj'⟩)
        have hlt : (T v).card < k := by
          rw [← hku]
          apply card_lt_card
          constructor
          · intro j hj
            obtain ⟨hj₁, hj₂⟩ := mem_filter.mp hj
            exact mem_filter.mpr ⟨hj₁, uv.trans hj₂⟩
          · intro hs
            exact (lt_irrefl v) (mem_filter.mp (hs hi)).2
        have hrest := ih _ hlt v (hu.trans uv.le) rfl
        have splitAt (t : ℝ) (hut : u ≤ t) (htv : t < v) : H u - H v ≤ |J t*(v-u)| :=
          layerStep I f σ hs hr u v t up.le hut htv hv
        have sv := Real.sqrt_lt_sqrt up.le uv
        by_cases big : R^2 < v
        · let t := max u (R^2)
          have hut : u ≤ t := le_max_left _ _
          have htv : t < v := max_lt_iff.mpr ⟨uv, big⟩
          have ht' : Real.sqrt t * |J t| ≤ A*L := ht t (hu.trans hut)
          have hs : R ≤ Real.sqrt t := by
            exact (Real.sqrt_sq rp.le).symm.le.trans (Real.sqrt_le_sqrt (le_max_right u (R^2)))
          have small : |J t| < 1 := by
            by_contra! he
            have e := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg t)
            unfold R at hs
            linarith only [ht', hs, e, lp]
          have hz : J t = 0 := signedUnit _ _ small
          have he := splitAt t hut htv
          rw [hz, zero_mul, abs_zero, sub_nonpos] at he
          refine he.trans ?_
          exact hrest.trans (mul_le_mul_of_nonneg_left
            (max_le_max (sub_le_sub_left sv.le R) le_rfl) (by positivity))
        have vR : Real.sqrt v ≤ R := by
          simpa only [Real.sqrt_sq rp.le] using Real.sqrt_le_sqrt (le_of_not_gt big)
        let t := ((Real.sqrt u + Real.sqrt v)/2)^2
        have st : Real.sqrt t = (Real.sqrt u+Real.sqrt v)/2 :=
          Real.sqrt_sq (by positivity)
        have hut : u ≤ t := (Real.sqrt_le_sqrt_iff (show 0 ≤ t by unfold t; positivity)).mp
          (by rw [st]; linarith only [sv])
        have htv : t < v := (Real.sqrt_lt_sqrt_iff (show 0 ≤ t by unfold t; positivity)).mp
          (by rw [st]; linarith only [sv])
        have hc' : Real.sqrt t * |J t| ≤ A*L := ht t (hu.trans hut)
        have cost : H u - H v ≤ 2*A*L * (Real.sqrt v - Real.sqrt u) := by
          refine (splitAt t hut htv).trans ?_
          rw [abs_mul, abs_of_pos (sub_pos.mpr uv)]
          have eq : v-u = 2 * Real.sqrt t * (Real.sqrt v - Real.sqrt u) := by
            rw [st]
            nlinarith only [Real.sq_sqrt up.le, Real.sq_sqrt (up.trans uv).le]
          rw [eq]
          linarith only [mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr sv.le)]
        rw [max_eq_left (sub_nonneg.mpr vR)] at hrest
        rw [max_eq_left (sub_nonneg.mpr (sv.le.trans vR))]
        linarith only [cost, hrest]
      · have hx : H u = 0 := by
          have hsmall (i : ℕ) (hi : i ∈ I) : -u ≤ f i ∧ f i ≤ u :=
            abs_le.mp (le_of_not_gt fun h => ne ⟨i, mem_filter.mpr ⟨hi,h⟩⟩)
          apply sum_eq_zero
          intro i hi
          unfold gap ReversePairs.up
          rw [max_eq_right (sub_nonpos.mpr (hsmall i hi).2),
              max_eq_right (by linarith only [(hsmall (σ i) (hs.mapsTo hi)).1] : -f (σ i)-u ≤ 0),
              sub_self, abs_zero]
        rw [hx]
        exact mul_nonneg (by positivity) (le_max_right _ _)
  have h1 : H L ≤ 2*A*L * R :=
    (bound _ L le_rfl rfl).trans (mul_le_mul_of_nonneg_left
      (max_le (sub_le_self _ (Real.sqrt_nonneg _)) rp.le) (by positivity))
  unfold R at h1
  exact h1.trans (by right; ring)


private lemma pairing (I : Finset ℕ) (f : ℕ → ℝ) (L A : ℝ) (hl : 2 ≤ L) (ha : 0 < A)
    (hc : (I.card:ℝ) ≤ 2*L)
    (ht : ∀ u : ℝ, L ≤ u → Real.sqrt u * |(((I.filter fun i => u < f i).card:ℝ) -
      ((I.filter fun i => f i < -u).card:ℝ))| ≤ A*L) :
    ∃ σ : ℕ → ℕ, Set.BijOn σ (I : Set ℕ) I ∧
      (∑ i ∈ I, |f i + f (σ i)|) ≤ (4+4*A*(A+1))*L^2 := by
  obtain ⟨σ,hs,hr⟩ := reverseOrder I f
  refine ⟨σ,hs,?_⟩
  let g := fun i => -f i
  have hr' : ∀ i ∈ I, ∀ j ∈ I, g i < g j → g (σ j) ≤ g (σ i) := by
    intro i hi j hj hij
    exact neg_le_neg (hr j hj i hi (neg_lt_neg_iff.mp hij))
  have h1 := integrated I f σ hs hr L A hl ha ht
  have h2 := integrated I g σ hs hr' L A hl ha (by
    intro u hu
    have eq : (I.filter fun i => u < g i) = (I.filter fun i => f i < -u) := by
      ext i
      simp only [mem_filter, g]
      exact and_congr_right fun _ => by constructor <;> intro <;> linarith
    have eq' : (I.filter fun i => g i < -u) = (I.filter fun i => u < f i) := by
      ext i
      simp only [mem_filter, g, neg_lt_neg_iff]
    rw [eq, eq', abs_sub_comm]
    exact ht u hu)
  have cap (x : ℝ) : |x - (up x L - up (-x) L)| ≤ L := by
    rw [abs_le]
    simp only [up, max_def]
    split_ifs <;> constructor <;> linarith
  calc
    _ ≤ ∑ i ∈ I, (|gap f σ i L| + |gap g σ i L| + 2*L) := by
      refine sum_le_sum fun i _ => ?_
      have hh := abs_le.mp (cap (f i))
      have hh' := abs_le.mp (cap (f (σ i)))
      simp only [gap,g,neg_neg]
      rw [abs_le]
      constructor <;> linarith only [hh.1,hh.2,hh'.1,hh'.2,
        le_abs_self (up (f i) L - up (-f (σ i)) L), neg_le_abs (up (f i) L - up (-f (σ i)) L),
        le_abs_self (up (-f i) L - up (f (σ i)) L), neg_le_abs (up (-f i) L - up (f (σ i)) L)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith only [h1,h2,mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ L)]

private lemma cancel (I : Finset ℕ) (f : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (σ : ℕ → ℕ) (hs : Set.BijOn σ (I : Set ℕ) I)
    (hp : (∑ i ∈ I, |f i + f (σ i)|) ≤ B) :
    |∑ i ∈ I, f i| ≤ B := by
  have hh := (abs_sum_le_sum_abs (fun i => f i + f (σ i)) I).trans hp
  rw [sum_add_distrib, reindex hs f, abs_le] at hh
  rw [abs_le]
  constructor <;> linarith

end ReversePairs


-- Modified from Conjectures.TriangleLogSaving.W07 by sputnikl957.
-- Retain the analytic estimates for the outer scales and the telescoping
-- identity. The central sum now uses a change of variables in the pairing.
namespace PairBounds
open MeasureTheory Filter Chebyshev GoldbachShortInterval LinnikTwelveLowRange
open scoped Topology

private noncomputable def delta : ℝ := 1/10000000000000
private noncomputable def err (y : ℝ) := Chebyshev.psi y - y
private noncomputable def changeE (y : ℝ) := (err ((1+delta)*y) - err y)^2

private lemma chInt (a b : ℝ) : IntervalIntegrable changeE volume a b := by
  have e : changeE = fun y => (psi ((1+delta)*y) - psi y - delta*y)^2 := by
    funext y
    unfold changeE err
    congr 1
    ring
  rw [e]
  exact psi_increment_sq_intervalIntegrable delta a b

private lemma erInt (a b : ℝ) : IntervalIntegrable (fun y => err y ^ 2) volume a b := by
  have h := psi_increment_sq_intervalIntegrable (-1) a b
  have hq : (fun y : ℝ => err y ^ 2) =
      fun y => (psi ((1 + (-1:ℝ))*y) - psi y - -1*y)^2 := by
    funext y
    simp only [err,add_neg_cancel,zero_mul,Chebyshev.psi_zero]
    ring
  rw [hq]
  exact h

-- Fixed dilation version using GoldbachShortInterval and the weighted
-- energy and Fatou lemmas of LinnikTwelveLowRange. Doubling the upper
-- endpoint makes the weight identically one on the shell.
private lemma lfour {x : ℝ} (hx : 1 ≤ x) : (Real.log x)^4 ≤ 256*x := by
  have hx0 : 0 ≤ x := by linarith
  have h4 : (x ^ ((4:ℝ)⁻¹)) ^ (4:ℕ) = x := by
    simpa using Real.rpow_inv_natCast_pow hx0 (show (4:ℕ) ≠ 0 by decide)
  have h := Real.log_le_rpow_div hx0 (show 0 < (4:ℝ)⁻¹ by norm_num)
  refine (pow_le_pow_left₀ (Real.log_nonneg hx) h 4).trans_eq ?_
  rw [div_pow,h4]
  ring

private lemma sqErr {x r : ℝ} {w : ℂ} (hx : 1 ≤ x)
    (he : ‖(r:ℂ)+w‖ ≤ 0.5*(Real.log x)^2) :
    r^2 ≤ 2*‖w‖^2 + 128*x := by
  have hb : |r| ≤ 0.5*(Real.log x)^2 + ‖w‖ := by
    calc
      _ = ‖((r:ℂ)+w)-w‖ := by simp
      _ ≤ ‖(r:ℂ)+w‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add_left he _
  have hs := pow_le_pow_left₀ (abs_nonneg r) hb 2
  rw [sq_abs] at hs
  nlinarith only [hs, sq_nonneg (0.5*(Real.log x)^2 - ‖w‖), lfour hx]

private noncomputable def polyCost : ℝ :=
  0.5562 * delta * (Real.log (2.0001 / delta))^2 * 4

private lemma shellPoly {x : ℝ} (hx : 1100000000000000000 ≤ x)
    (rh : RiemannHypothesis) (S : Finset ℂ)
    (hS : ∀ z ∈ S, z.re = 1/2 ∧ riemannZeta z = 0) :
    (∫ y in (x/100)..x, ‖smoothedZeroPolynomial S delta (1/(4*x)) y‖^2) ≤
      polyCost * x^2 := by
  let P := smoothedZeroPolynomial S delta (1/(4*x))
  have hx0 : 0 < x := by linarith
  have hp : Continuous P := smoothedZeroPolynomial_continuous S _ _
    (fun z hz => (hS z hz).1)
  have hd : 0 < delta := by norm_num [delta]
  have hη : 1/(4*x) ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc : ContinuousOn (Kweight (2*x)) (Set.Icc 1 (2*x)) :=
    (continuousOn_Kweight (by positivity : 0 < 2*x)).mono (fun _ hy => hy.1)
  have hi : IntervalIntegrable (fun y => Kweight (2*x) y * ‖P y‖^2) volume 1 (2*x) :=
    (hc.mul (hp.norm.pow 2).continuousOn).intervalIntegrable_of_Icc (by linarith)
  have htx : x/100 ≤ x := by linarith
  calc
    _ = ∫ y in (x/100)..x, Kweight (2*x) y * ‖P y‖^2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le htx] at hy
      change ‖P y‖^2 = Kweight (2*x) y * ‖P y‖^2
      rw [Kweight, ite_eq_left (show y ≤ 2*x/2 by linarith [hy.2]), one_mul]
    _ ≤ ∫ y in (1:ℝ)..2*x, Kweight (2*x) y * ‖P y‖^2 :=
      intervalIntegral.integral_mono_interval (by linarith : 1 ≤ x/100) htx (by linarith : x ≤ 2*x)
        (Eventually.of_forall fun _ => mul_nonneg Kweight_nonneg (sq_nonneg _)) hi
    _ ≤ 0.5562 * delta * (Real.log (2.0001 / delta))^2 * (2*x)^2 := by
      apply centered_smoothedZeroPolynomial_energy rh S _ (by linarith : 2 ≤ 2*x) hd le_rfl
        (by positivity : 0 < 1/(4*x)) hη
      intro z hz
      obtain ⟨hr,hz0⟩ := hS z hz
      exact ⟨by linarith, by linarith, hz0⟩
    _ = _ := by unfold polyCost; ring

private lemma shell (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1100000000000000000 ≤ x →
      (∫ y in (x/100)..x, changeE y) ≤ B*x^2 := by
  have hd : 0 < delta := by norm_num [delta]
  have hcost : 0 ≤ polyCost := by unfold polyCost; positivity
  refine ⟨2*polyCost + 128, by positivity, ?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have htx : x/100 ≤ x := by linarith
  obtain ⟨u,v,hul,hvl,hu,hv,hsafe,hH⟩ := exists_smoothed_contour_heights rh
  let η : ℝ := 1/(4*x)
  let S (n : ℕ) := smoothedZeroCut (u n) (v n)
  let P (n : ℕ) := smoothedZeroPolynomial (S n) delta η
  let L := smoothedZeroLimit η delta
  let G (n : ℕ) (y : ℝ) := 2*‖P n y‖^2 + 128*x
  have hη : 0 < η := by dsimp [η]; positivity
  have hc (n : ℕ) : Continuous (P n) :=
    smoothedZeroPolynomial_continuous (S n) _ _ (fun _ hz => (mem_smoothedZeroCut.mp hz).1)
  have hG (n : ℕ) : Continuous (G n) :=
    (((hc n).norm.pow 2).const_mul (2:ℝ)).add continuous_const
  have hbound (n : ℕ) :
      (∫ y in Set.Ioc (x/100) x, G n y) ≤ (2*polyCost + 128)*x^2 := by
    have hs : (∫ y in (x/100)..x, ‖P n y‖^2) ≤ polyCost*x^2 := by
      apply shellPoly hx rh (S n)
      intro z hz
      obtain ⟨hr,_,_,hz0⟩ := mem_smoothedZeroCut.mp hz
      exact ⟨hr,hz0⟩
    have hi : IntervalIntegrable (fun y => 2*‖P n y‖^2) volume (x/100) x :=
      (((hc n).norm.pow 2).const_mul (2:ℝ)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_of_le htx]
    dsimp only [G]
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    nlinarith only [hs, sq_nonneg x]
  have he := smoothedZeroPolynomial_ae_input rh hx hd.le (by norm_num [delta])
    hul hvl hu hv hsafe zeta_logDeriv_left_bound
    (fun y hy => (hH hη hd.le (show 1 ≤ y by linarith [hy.1])).1)
    (fun y hy => (hH hη hd.le (show 1 ≤ y by linarith [hy.1])).2)
  rw [← restrict_Ioc_eq_restrict_Icc] at he
  rw [intervalIntegral.integral_of_le htx]
  refine integral_le_of_ae_limit_majorant' changeE (fun y => 2*‖L y‖^2 + 128*x) G
    (by positivity) (chInt _ _).1 (Eventually.of_forall fun _ => sq_nonneg _)
    (fun n => ((hG n).intervalIntegrable _ _).1)
    (fun n => Eventually.of_forall fun y => by dsimp only [G]; positivity) hbound ?_
  filter_upwards [he] with y hy
  refine ⟨((hy.1.norm.pow 2).const_mul (2:ℝ)).add_const (128*x), ?_⟩
  have hrewrite : changeE y = (psi ((1+delta)*y)-psi y-delta*y)^2 := by
    unfold changeE err
    ring
  rw [hrewrite]
  exact sqErr hx1 hy.2

private lemma wqContract (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hint : ∀ a b, IntervalIntegrable f volume a b)
    (q X a b : ℝ) (hq : 1 < q) (hX : 1 ≤ X) (ha : 0 ≤ a)
    (haq : a < q^2) (hb : 0 < b)
    (step : ∀ x : ℝ, X ≤ x →
      (∫ t in (0:ℝ)..q*x, f t) ≤ a*(∫ t in (0:ℝ)..x, f t) + b*x^2) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → (∫ t in (0:ℝ)..x, f t) ≤ B*x^2 := by
  let F (x : ℝ) := ∫ t in (0:ℝ)..x, f t
  let T := q*X
  let B := |F T| + b/(q^2-a)
  have hq0 : 0 < q := by linarith
  have hgap : 0 < q^2-a := sub_pos.mpr haq
  have hB : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos hb hgap)
  have hcoef : a*B+b ≤ B*q^2 := by
    have hc : b/(q^2-a) ≤ B := le_add_of_nonneg_left (abs_nonneg _)
    linarith only [(div_le_iff₀ hgap).mp hc]
  have hsmall (x : ℝ) (hx : 1 ≤ x) (ht : x ≤ T) : F x ≤ B*x^2 := by
    have hmono : F x ≤ F T := intervalIntegral.integral_mono_interval
      le_rfl (by linarith : (0:ℝ) ≤ x) ht (Filter.Eventually.of_forall hf) (hint 0 T)
    have hbt : F T ≤ B := (le_abs_self _).trans
      (le_add_of_nonneg_right (div_nonneg hb.le hgap.le))
    exact (hmono.trans hbt).trans (le_mul_of_one_le_right hB.le (by nlinarith))
  have hpow (n : ℕ) : ∀ x : ℝ, 1 ≤ x → x ≤ q^n*T → F x ≤ B*x^2 := by
    induction n with
    | zero =>
      intro x hx h
      exact hsmall x hx (by simpa only [pow_zero, one_mul] using h)
    | succ n ih =>
      intro x hx h
      by_cases ht : x ≤ T
      · exact hsmall x hx ht
      have ht' : X ≤ x/q := by
        apply (le_div_iff₀ hq0).mpr
        rw [mul_comm]
        exact (not_le.mp ht).le
      have hprev := ih (x/q) (hX.trans ht') ((div_le_iff₀ hq0).mpr (by
        rw [pow_succ] at h
        exact h.trans_eq (by ring)))
      have hs : F (q*(x/q)) ≤ a*F (x/q) + b*(x/q)^2 := step (x/q) ht'
      have heq : q*(x/q) = x := mul_div_cancel₀ x hq0.ne'
      calc
        F x = F (q*(x/q)) := congrArg F heq.symm
        _ ≤ a*F (x/q) + b*(x/q)^2 := hs
        _ ≤ a*(B*(x/q)^2) + b*(x/q)^2 :=
          by linarith only [mul_le_mul_of_nonneg_left hprev ha]
        _ = (a*B+b)*(x/q)^2 := by ring
        _ ≤ (B*q^2)*(x/q)^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = B*x^2 := by rw [mul_assoc, ← mul_pow, heq]
  refine ⟨B,hB,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x hq
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le hq.le hX
  exact hpow n x hx (hn.le.trans (le_mul_of_one_le_right (by positivity) ht))

private lemma wqYoung (u v : ℝ) :
    u^2 ≤ (1+delta/2)*v^2 + 20000000000001*(u-v)^2 := by
  unfold delta
  nlinarith only [sq_nonneg (v-20000000000000*(u-v))]

private lemma meanE (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → (∫ y in (0:ℝ)..x, err y ^ 2) ≤ B*x^2 := by
  obtain ⟨B,hB,hsh⟩ := shell rh
  have hc : ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, 1 ≤ x →
      (∫ y in (0:ℝ)..x, changeE y) ≤ A*x^2 := by
    refine wqContract changeE (fun y => sq_nonneg _) chInt 100 1100000000000000000 1
      (B*100^2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity) ?_
    intro x hx
    have hs := hsh (100*x) (by linarith)
    rw [show 100*x/100 = x by ring, mul_pow, ← mul_assoc] at hs
    rw [← intervalIntegral.integral_add_adjacent_intervals (chInt 0 x) (chInt x (100*x)),
      one_mul]
    exact add_le_add le_rfl hs
  obtain ⟨A,hA,hcA⟩ := hc
  let q := 1+delta
  let a := 1+delta/2
  let b : ℝ := 20000000000001
  have hq : 1 < q := by norm_num [q,delta]
  have hq0 : 0 < q := by linarith
  have hb : 0 < b := by norm_num [b]
  have ha : 0 < a := by norm_num [a,delta]
  refine wqContract (fun y => err y^2) (fun y => sq_nonneg _) erInt q 1 (q*a)
    (q*b*A) hq le_rfl (by positivity) (by norm_num [q,a,delta]) (by positivity) ?_
  intro x hx
  have hi : IntervalIntegrable (fun y => err (q*y)^2) volume 0 x := by
    simpa only [zero_div, mul_div_cancel_left₀ _ hq0.ne'] using
      ((erInt 0 (q*x)).comp_mul_left (c := q))
  have hy : (∫ y in (0:ℝ)..x, err (q*y)^2) ≤
      ∫ y in (0:ℝ)..x, a*err y^2 + b*changeE y :=
    intervalIntegral.integral_mono_on (by linarith : (0:ℝ) ≤ x) hi
      (((erInt 0 x).const_mul a).add ((chInt 0 x).const_mul b))
      (fun y _ => wqYoung (err (q*y)) (err y))
  rw [intervalIntegral.integral_add ((erInt 0 x).const_mul a) ((chInt 0 x).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hy
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := x) (fun y => err y^2) q
  rw [smul_eq_mul, mul_zero] at hscale
  rw [← hscale]
  refine (mul_le_mul_of_nonneg_left hy hq0.le).trans ?_
  calc
    _ ≤ q*(a*(∫ y in (0:ℝ)..x, err y^2) + b*(A*x^2)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcA x hx) hb.le)) hq0.le
    _ = _ := by ring


-- Finite convolutions and endpoint estimates adapted from my verified W06, commit 246c756b5.
open Finset

private noncomputable def z (a : ℕ) : ℝ := ArithmeticFunction.vonMangoldt a - 1
private noncomputable def D (h x : ℕ) := ∑ a ∈ Finset.Ioc (x-h) x, z a
private noncomputable def E (x : ℕ) := ∑ a ∈ Finset.Icc 1 x, z a
private noncomputable def M (h n : ℕ) := ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
private noncomputable def C (n : ℕ) := ∑ x ∈ Finset.Ico 1 n, E x * E (n-x)
private noncomputable def S (n : ℕ) := ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a*z b
private noncomputable def avg (n h : ℕ) := (∑ j ∈ Finset.range h, S (n-j))/(h:ℝ)
private noncomputable def layer (n h : ℕ) := avg n h - avg n (2*h)
private noncomputable def mid (N : ℕ) (L : ℝ) := (range N).filter fun i =>
  4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
private noncomputable def normM (N h n : ℕ) := M h n / ((h:ℝ)*N)
private noncomputable def inds (N : ℕ) := (range N).filter (fun i => 2 * 2^i ≤ N)
private noncomputable def total (N : ℕ) := |∑ i ∈ inds N, layer N (2^i)|

private lemma dPrefix (h x : ℕ) : D h x = E x - E (x-h) := by
  have ep (j : ℕ) : E j = ∑ a ∈ Ioc 0 j, z a := by
    unfold E
    rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [ep, ep, ← sum_Ioc_consecutive z (Nat.zero_le (x-h)) (Nat.sub_le x h)]
  unfold D
  ring

private lemma cShift (n a b : ℕ) :
    (∑ x ∈ Ico 1 n, E (x-a) * E (n-x-b)) = C (n-(a+b)) := by
  have ez : E 0 = 0 := by simp [E]
  calc
    _ = ∑ x ∈ Ico (1+a) (n-b), E (x-a) * E (n-x-b) := by
      symm
      apply sum_subset
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro x _ hx
        simp only [mem_Ico] at hx
        by_cases ha : x ≤ a
        · rw [Nat.sub_eq_zero_of_le ha, ez, zero_mul]
        · rw [show n-x-b = 0 by omega, ez, mul_zero]
    _ = C (n-(a+b)) := by
      unfold C
      refine sum_bij' (fun x _ => x-a) (fun y _ => y+a) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_Ico] at hx ⊢
        omega
      · intro y hy
        simp only [mem_Ico] at hy ⊢
        omega
      · intro x hx
        simp only [mem_Ico] at hx
        omega
      · intro y _
        exact Nat.add_sub_cancel y a
      · intro x hx
        simp only [mem_Ico] at hx
        rw [show n-x-b = n-(a+b)-(x-a) by omega]

private lemma sDiff (n : ℕ) : S n = C n - C (n-1) := by
  have hs := cShift n 1 0
  simp only [Nat.sub_zero, Nat.add_zero] at hs
  rw [← hs]
  unfold C S
  rw [← sum_sub_distrib]
  calc
    _ = ∑ a ∈ Icc 1 n, z a * E (n-a) := by
      simp only [E, mul_sum]
    _ = ∑ a ∈ Ico 1 n, z a * E (n-a) := by
      symm
      apply sum_subset
      · intro a ha
        simp only [mem_Ico, mem_Icc] at ha ⊢
        omega
      · intro a ha hna
        simp only [mem_Ico, mem_Icc] at ha hna
        simp [show a = n by omega, E]
    _ = _ := by
      refine sum_congr rfl ?_
      intro a ha
      have h1 := (mem_Ico.mp ha).1
      have hD : D 1 a = z a := by
        unfold D
        have hi : Ioc (a-1) a = {a} := by
          ext i
          simp only [mem_Ioc, mem_singleton]
          omega
        rw [hi, sum_singleton]
      rw [← sub_mul, ← dPrefix, hD]

private lemma avg_eq (n h : ℕ) (_hh : 0<h) (_hn : h ≤ n) :
    avg n h = (C n - C (n-h))/(h:ℝ) := by
  have hsum (k : ℕ) : (∑ j ∈ range k, S (n-j)) = C n - C (n-k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, sDiff, Nat.sub_sub]
      ring
  unfold avg
  rw [hsum]

private lemma layer_eq (n h : ℕ) (hh : 0<h) (hn : 2*h ≤ n) :
    layer n h = M h n / (2*(h:ℝ)) := by
  have h₁ := cShift n h 0
  have h₂ := cShift n 0 h
  have h₃ := cShift n h h
  simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at h₁ h₂
  have hm : M h n = C n - C (n-h) - (C (n-h) - C (n-2*h)) := by
    unfold M
    simp only [dPrefix, sub_mul, mul_sub, sum_sub_distrib]
    rw [h₁, h₂, h₃, ← two_mul]; rfl
  rw [layer, avg_eq n h hh (by omega), avg_eq n (2*h) (by omega) hn, hm]
  push_cast
  have hp : (h:ℝ) ≠ 0 := by positivity
  field_simp; ring

private lemma controlC (N n : ℕ) (hn : n ≤ N) :
    |C n| ≤ ∑ x ∈ Ico 1 N, (D N x)^2 := by
  have href : (∑ x ∈ Ico 1 n, E (n-x)^2) = ∑ x ∈ Ico 1 n, E x^2 := by
    refine sum_bij' (fun x _ => n-x) (fun y _ => n-y) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro i hi; simp only [mem_Ico] at hi ⊢; omega
  have hs : (∑ x ∈ Ico 1 n, E x^2) ≤ ∑ x ∈ Ico 1 N, (D N x)^2 := by
    calc
      _ = ∑ x ∈ Ico 1 n, (D N x)^2 := by
        apply sum_congr rfl
        intro x hx
        have h : x ≤ N := (mem_Ico.mp hx).2.le.trans hn
        rw [dPrefix, Nat.sub_eq_zero_of_le h, show E 0 = 0 by simp [E], sub_zero]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hn)
        (fun i _ _ => sq_nonneg _)
  unfold C
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hp : (∑ x ∈ Ico 1 n, |E x * E (n-x)|) ≤
      ∑ x ∈ Ico 1 n, (E x^2 + E (n-x)^2) / 2 := by
    apply sum_le_sum
    intro x _
    rw [abs_mul]
    have h := sq_nonneg (|E x| - |E (n-x)|)
    rw [sub_sq, sq_abs, sq_abs] at h
    linarith
  rw [← sum_div, sum_add_distrib, href] at hp
  linarith

private lemma zMass (N : ℕ) : (∑ a ∈ range N, |z a|) ≤ 40*(N:ℝ) := by
  calc
    _ ≤ ∑ a ∈ range N, (ArithmeticFunction.vonMangoldt a + 1) := by
      apply sum_le_sum
      intro a _
      have hp : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
      unfold z
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      have h4 : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
      have e := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) N)
      linarith [Chebyshev.sum_range_vonMangoldt_le N, Nat.cast_nonneg (α := ℝ) N]

private lemma dMass (N h : ℕ) :
    (∑ x ∈ Ico 1 N, |D h x|) ≤ (h:ℝ)*(40*N) := by
  calc
    _ ≤ ∑ x ∈ Ico 1 N, ∑ a ∈ range N, if a ∈ Ioc (x-h) x then |z a| else 0 := by
      apply sum_le_sum
      intro x hx
      rw [← sum_filter]
      unfold D
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_
        (fun a _ _ => abs_nonneg _))
      intro a ha
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_Ioc.mp ha).2.trans_lt (mem_Ico.mp hx).2), ha⟩
    _ = ∑ a ∈ range N, ∑ x ∈ Ico 1 N, if a ∈ Ioc (x-h) x then |z a| else 0 := sum_comm
    _ ≤ ∑ a ∈ range N, (h:ℝ)*|z a| := by
      apply sum_le_sum
      intro a _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      apply Nat.cast_le.mpr
      have hs : ((Ico 1 N).filter fun x => a ∈ Ioc (x-h) x) ⊆ Ico a (a+h) := by
        intro x hx
        have hax := mem_Ioc.mp (mem_filter.mp hx).2
        exact mem_Ico.mpr ⟨hax.2, by omega⟩
      simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card hs
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (zMass N) (Nat.cast_nonneg h)

private lemma shortM (N h : ℕ) (hN : 16 ≤ N) (hl : 2 ≤ Real.log N) :
    |M h N| ≤ 40*(h:ℝ)^2*N*Real.log N := by
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hb (x : ℕ) (hx : x ≤ N) : |D h x| ≤ (h:ℝ)*Real.log N := by
    unfold D
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a ∈ Ioc (x-h) x, Real.log N := by
        apply sum_le_sum
        intro a ha
        obtain ⟨ha1,ha2⟩ := mem_Ioc.mp ha
        have ha0 : (0:ℝ) < a := Nat.cast_pos.mpr (by omega)
        have hU : ArithmeticFunction.vonMangoldt a ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log ha0 (Nat.cast_le.mpr (ha2.trans hx)))
        have hL : 0 ≤ ArithmeticFunction.vonMangoldt a := ArithmeticFunction.vonMangoldt_nonneg
        unfold z
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ _ := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hl0
  unfold M
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ Ico 1 N, |D h x| * ((h:ℝ)*Real.log N) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _ (Nat.sub_le N x)) (abs_nonneg _)
    _ = (∑ x ∈ Ico 1 N, |D h x|) * ((h:ℝ)*Real.log N) := (sum_mul _ _ _).symm
    _ ≤ ((h:ℝ)*(40*N)) * ((h:ℝ)*Real.log N) :=
      mul_le_mul_of_nonneg_right (dMass N h) (by positivity)
    _ = _ := by ring

private lemma cell (k : ℕ) :
    (E k)^2 ≤ 2*(∫ x in (k:ℝ)..((k+1:ℕ):ℝ), err x ^ 2) + 2 := by
  have h := erInt (k:ℝ) ((k+1:ℕ):ℝ)
  have ha : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by simp
  have p (x : ℝ) (hx : x ∈ Set.Ioo (k:ℝ) ((k+1:ℕ):ℝ)) :
      (E k)^2 ≤ 2*err x^2+2 := by
    have hk := hx.1
    have hi := hx.2
    push_cast at hi
    have hfl : ⌊x⌋₊ = k := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α:=ℝ) k])).mpr ⟨hk.le,hi⟩
    have he : E k = Chebyshev.psi x - k := by
      unfold E z Chebyshev.psi
      have e : Finset.Icc 1 k = Finset.Ioc 0 k := by ext a; simp only [mem_Icc, mem_Ioc]; omega
      rw [hfl, e, sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul,mul_one]
    have heq : E k = err x + (x-k) := by unfold err; linarith
    rw [heq]
    nlinarith only [sq_nonneg (err x - (x-k)),show (x-k)^2 ≤ 1 by
      nlinarith only [hk, hi, mul_nonneg (sub_nonneg.mpr hk.le) (sub_nonneg.mpr hi.le)]]
  have bound := intervalIntegral.integral_mono_on_of_le_Ioo ha intervalIntegrable_const
    ((h.const_mul 2).add intervalIntegrable_const) p
  rw [intervalIntegral.integral_add (h.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul] at bound
  push_cast at bound ⊢
  linarith only [bound]

private lemma prefixBound (rh : RiemannHypothesis) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 16 ≤ N → ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2 := by
  obtain ⟨B,hB,q⟩ := meanE rh
  refine ⟨2*B+2, by positivity, ?_⟩
  intro N hn n hnn
  have hl : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have x := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k:ℝ))
    (n := N) (fun k _ => erInt k (k+1:ℕ))
  rw [Nat.cast_zero] at x
  refine (controlC N n hnn).trans ?_
  calc
    _ = ∑ k ∈ Ico 1 N, (E k)^2 := by
      apply sum_congr rfl
      intro k hk
      rw [dPrefix,Nat.sub_eq_zero_of_le (mem_Ico.mp hk).2.le]
      simp [E]
    _ ≤ ∑ k ∈ range N, (E k)^2 :=
      sum_le_sum_of_subset_of_nonneg (fun _ w => mem_range.mpr (mem_Ico.mp w).2) (fun i _ _ => sq_nonneg _)
    _ ≤ ∑ k ∈ range N, (2*(∫ y in (k:ℝ)..((k+1:ℕ):ℝ), err y ^ 2)+2) :=
      sum_le_sum (fun k _ => cell k)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,x,sum_const,card_range,nsmul_eq_mul]
      nlinarith only [q N hl, hl, sq_nonneg ((N:ℝ)-1)]

private lemma geoCap (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (gap : ∀ i j : ℕ, i ≠ j → 2*f i ≤ f j ∨ 2*f j ≤ f i)
    (K : ℝ) (hk : 0 ≤ K) (cap : ∀ i ∈ s, f i ≤ K) : ∑ i ∈ s, f i ≤ 2*K := by
  classical
  induction s using Finset.strongInductionOn generalizing K with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp [hk]
    obtain ⟨j,hj,hm⟩ := s.exists_max_image f hn
    have aux := ih (s.erase j) (erase_ssubset hj) (f j/2) (div_nonneg (hf j) (by norm_num))
    rw [← add_sum_erase _ _ hj]
    have h := aux (by
      intro i hi
      obtain ⟨hne,hmem⟩ := mem_erase.mp hi
      rcases gap i j hne with h | h <;> linarith [hm i hmem, hf j])
    linarith [cap j hj]

private lemma gap2 (i j : ℕ) (h : i < j) : 2*(2:ℝ)^i ≤ 2^j := by
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

private lemma logSize (N : ℕ) (hn : 16 ≤ N) :
    2 ≤ Real.log N ∧ ( (mid N (Real.log N)).card : ℝ) ≤ 2 * Real.log N := by
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4 ≤ N by norm_num; exact hn)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have low := Real.log_two_gt_d9
  refine ⟨by linarith, ?_⟩
  let k := Nat.log 2 N
  have ss : mid N (Real.log N) ⊆ range k := by
    intro i hi
    have hei := (mem_filter.mp hi).2.1
    rw [mem_range]
    apply Nat.succ_le_iff.mp
    exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ]; omega)
  have hk : (2:ℝ)^k ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have ht := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at ht
  have hc := card_le_card ss
  rw [card_range] at hc
  have hr : ((mid N (Real.log N)).card : ℝ) ≤ k := by exact_mod_cast hc
  nlinarith [show (0:ℝ) ≤ k by positivity]

private lemma avgBound (N h : ℕ) (A : ℝ)
    (hp : 0 < h) (hh : h ≤ N) (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2) :
    |avg N h| ≤ 2*A*(N:ℝ)^2/h := by
  rw [avg_eq N h hp hh, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  linarith only [hc N le_rfl, hc (N-h) (Nat.sub_le _ _)]

private lemma broad (N h : ℕ) (A : ℝ) (ha : 0 < A)
    (hp : 0 < h) (hh : 2*h ≤ N) (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2) :
    |layer N h| ≤ 4*A*(N:ℝ)^2/h := by
  have e := avgBound N h A hp (by omega) hc
  have d := avgBound N (2*h) A (by omega) hh hc
  have w : |avg N (2*h)| ≤ 2*A*(N:ℝ)^2/h :=
    d.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (Nat.cast_le.mpr (by omega)))
  exact (abs_sub _ _).trans ((add_le_add e w).trans_eq (by ring))

private lemma geomLarge (s : Finset ℕ) (N : ℕ) (A L : ℝ) (ha : 0 < A)
    (h : ∀ i ∈ s, (N:ℝ) ≤ 2^i * L^2) :
    ∑ i ∈ s, 4*A*(N:ℝ)^2/(2:ℝ)^i ≤ 8*A*N*L^2 := by
  have step (i j : ℕ) (hij : i < j) :
      2*(4*A*(N:ℝ)^2/(2:ℝ)^j) ≤ 4*A*N^2/2^i := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (gap2 i j hij)
      (show 0 ≤ 4*A*(N:ℝ)^2 by positivity)]
  rw [show 8*A*(N:ℝ)*L^2 = 2*(4*A*N*L^2) by ring]
  refine geoCap s _ (fun i => by positivity) ?_ _ (by positivity) ?_
  · intro i j ne
    exact (lt_or_gt_of_ne ne).elim (fun w => Or.inr (step i j w)) (fun w => Or.inl (step j i w))
  · intro i hi
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (h i hi) (show 0 ≤ 4*A*(N:ℝ) by positivity)]

private lemma geomShort (s : Finset ℕ) (N : ℕ) (L : ℝ) (hl : 2 ≤ L)
    (h : ∀ i ∈ s, (2:ℝ)^i ≤ L) :
    (∑ i ∈ s, 20*(2:ℝ)^i*N*L) ≤ 40*N*L^2 := by
  have lp : 0 < L := by linarith
  have step (i j : ℕ) (hij : i < j) :
      2*(20*(2:ℝ)^i*N*L) ≤ 20*2^j*N*L := by
    linarith only [mul_le_mul_of_nonneg_right (gap2 i j hij)
      (show 0 ≤ 20*(N:ℝ)*L by positivity)]
  rw [show 40*(N:ℝ)*L^2 = 2*(20*N*L^2) by ring]
  refine geoCap s _ (fun i => by positivity) ?_ _ (by positivity) ?_
  · intro i j ne
    exact (lt_or_gt_of_ne ne).elim (fun w => Or.inl (step i j w)) (fun w => Or.inr (step j i w))
  · intro i hi
    linarith only [mul_le_mul_of_nonneg_right (h i hi) (show 0 ≤ 20*(N:ℝ)*L by positivity)]

set_option maxHeartbeats 600000 in
private lemma pack (N : ℕ) (A B : ℝ) (hn : 16 ≤ N) (ha : 0 < A)
    (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2)
    (hv : |∑ i ∈ mid N (Real.log N), normM N (2^i) N| ≤
       B*(Real.log N)^2) :
    total N ≤ (40+8*A+B/2)*N*(Real.log N)^2 := by
  let L := Real.log N
  have hl : 2 ≤ L := (logSize N hn).1
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let s := (inds N).filter fun i => (2:ℝ)^i < L
  let t := (inds N).filter fun i => (N:ℝ) < 2^i * L^2
  have hs : (∑ i ∈ s, |layer N (2^i)|) ≤ 40*N*L^2 := by
    refine le_trans (sum_le_sum ?_) (geomShort s N L hl (fun _ hi => (mem_filter.mp hi).2.le))
    intro i hi
    have hn' := (mem_filter.mp (mem_filter.mp hi).1).2
    rw [layer_eq N _ (by positivity) hn', abs_div, abs_of_pos (by positivity : (0:ℝ)<2*((2^i:ℕ):ℝ)),
      div_le_iff₀ (by positivity)]
    have ss := shortM N (2^i) hn hl
    push_cast at ss ⊢
    unfold L
    linarith only [ss]
  have ht : (∑ i ∈ t, |layer N (2^i)|) ≤ 8*A*N*L^2 := by
    refine le_trans (sum_le_sum ?_) (geomLarge t N A L ha (fun _ hi => (mem_filter.mp hi).2.le))
    intro i hi
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      broad N (2^i) A ha (by positivity) (mem_filter.mp (mem_filter.mp hi).1).2 hc
  have hm : |∑ i ∈ mid N L, layer N (2^i)| ≤ B*L^2 * ((N:ℝ)/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (show (0:ℝ) ≤ N/2 by positivity))
    rw [← abs_of_nonneg (show 0 ≤ (N:ℝ)/2 by positivity)]
    rw [← abs_mul, sum_mul]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hn' := (mem_filter.mp hi).2.1
    rw [layer_eq N _ (by positivity) (by omega), normM]
    field_simp
  have hi : inds N ⊆ s ∪ t ∪ mid N L := by
    intro i hi
    by_cases h : (2:ℝ)^i < L
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    by_cases w : (N:ℝ) < 2^i*L^2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,w⟩))
    have r : 4*(2:ℕ)^i ≤ N := by
      have a := le_trans (mul_le_mul_of_nonneg_left (show 4 ≤ L^2 by nlinarith) (show 0 ≤ (2:ℝ)^i by positivity)) (le_of_not_gt w)
      rw [mul_comm] at a
      exact_mod_cast a
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,r,le_of_not_gt h,le_of_not_gt w⟩)
  let f := fun i : ℕ => |layer N (2^i)|
  have bound (u v : Finset ℕ) : ∑ i ∈ u ∪ v, f i ≤ (∑ i ∈ u, f i) + ∑ i ∈ v, f i := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => abs_nonneg _))
  have sub : mid N L ⊆ inds N := by
    intro i wi
    obtain ⟨hr, hh, _⟩ := mem_filter.mp wi
    exact mem_filter.mpr ⟨hr,by omega⟩
  have rest : inds N \ mid N L ⊆ s ∪ t := by
    intro i wi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp wi
    exact (mem_union.mp (hi ha)).resolve_right hb
  unfold total
  rw [← sum_sdiff sub (f := fun i => layer N (2^i))]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum_of_subset_of_nonneg rest (fun i _ _ => abs_nonneg _)).trans
      ((bound _ _).trans (add_le_add hs ht)))) hm |>.trans ?_)
  unfold L
  exact le_of_eq (by ring)

private lemma lastScale (N : ℕ) (A : ℝ) (hn : 16 ≤ N) (ha : 0 < A)
    (hc : ∀ n ≤ N, |C n| ≤ A*(N:ℝ)^2) :
    |S N| ≤ 4*A*N + total N := by
  let k := Nat.log 2 N
  have hk : 2^k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hn' : N < 2^k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hk' : k ≤ N := Nat.log_le_self 2 N
  have small : |avg N (2^k)| ≤ 4*A*N := by
    refine (avgBound N (2^k) A (by positivity) hk hc).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have ht : (N:ℝ) ≤ ((2^k:ℕ):ℝ)*2 := by exact_mod_cast hn'.le
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*A*(N:ℝ) by positivity)]
  have sub : range k ⊆ inds N := by
    intro i hi
    have h := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [mul_comm, ← pow_succ]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans hk
  have tel : S N = avg N (2^k) + ∑ i ∈ range k, layer N (2^i) := by
    have h := sum_range_sub' (fun i => avg N (2^i)) k
    simp only [pow_zero, pow_succ', show avg N 1 = S N by simp [avg]] at h
    unfold layer
    rw [h]
    ring
  rw [tel]
  have back : inds N ⊆ range k := by
    intro i hi
    have h := (mem_filter.mp hi).2
    have hh : 2^(i+1) ≤ N := by rw [pow_succ, mul_comm]; exact h
    exact mem_range.mpr (Nat.succ_le_iff.mp (Nat.le_log_of_pow_le (by decide) hh))
  unfold total
  rw [Subset.antisymm sub back]
  exact (abs_add_le _ _).trans (add_le_add small le_rfl)

private lemma extend (f : ℕ → ℝ) (K : ℝ)
    (h : ∀ n : ℕ, 16 ≤ n → f n ≤ K*n*(Real.log n)^2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ c*n*(Real.log n)^2 := by
  let b (n : ℕ) := |f n / ((n:ℝ)*(Real.log n)^2)|
  let c := |K| + 1 + ∑ n ∈ range 16, b n
  have nz : 0 ≤ ∑ n ∈ range 16, b n := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro n hn
  by_cases q : 16 ≤ n
  · refine (h n q).trans ?_
    have le : K ≤ c := by unfold c; linarith [le_abs_self K]
    gcongr
  · have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hp := Real.log_pos hn'
    rw [mul_assoc c, ← div_le_iff₀ (by positivity)]
    have l : b n ≤ ∑ i ∈ range 16, b i :=
      single_le_sum (f := b) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega : n<16))
    exact (le_abs_self _).trans (l.trans (le_add_of_nonneg_left (by positivity)))

end PairBounds
open PairBounds



theorem Conjectures.TriangleLogSaving.W13 : ((
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    ∀ u : ℝ, L ≤ u →
     let pos := (I.filter fun i => u < A (2^i) N).card
     let neg := (I.filter fun i => A (2^i) N < -u).card
     Real.sqrt u * |(pos:ℝ)-(neg:ℝ)| ≤ C*L
  ) →
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    ∃ σ : ℕ → ℕ, Set.BijOn σ (↑I : Set ℕ) (↑I : Set ℕ) ∧
     (∑ i ∈ I, |A (2^i) N + A (2^(σ i)) N|) ≤ C*L^2
  )
) ∧
(
  (
    RiemannHypothesis →
    let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
    let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
    let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
    let L := Real.log N
    let I := (Finset.range N).filter fun i =>
      4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
    ∃ σ : ℕ → ℕ, Set.BijOn σ (↑I : Set ℕ) (↑I : Set ℕ) ∧
     (∑ i ∈ I, |A (2^i) N + A (2^(σ i)) N|) ≤ C*L^2
  ) →
  (
    RiemannHypothesis →
      let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)) := by
  constructor
  · intro h rh
    obtain ⟨A, hA, htail⟩ := h rh
    refine ⟨4+4*A*(A+1), by positivity, ?_⟩
    intro n hn
    obtain ⟨hl,hs⟩ := logSize n hn
    exact ReversePairs.pairing (mid n (Real.log n)) (fun i => normM n (2^i) n)
      (Real.log n) A hl hA hs (htail n hn)
  intro h rh
  obtain ⟨B, hB, hpairs⟩ := h rh
  obtain ⟨P, hP, hC⟩ := prefixBound rh
  let K := 40+8*P+B/2
  refine PairBounds.extend (fun n => |S n|) (4*P+K) ?_
  intro n hn
  obtain ⟨hl,hs⟩ := logSize n hn
  obtain ⟨σ,hσ,hpair⟩ := hpairs n hn
  have hm : |∑ i ∈ mid n (Real.log n), normM n (2^i) n| ≤ B*(Real.log n)^2 :=
    ReversePairs.cancel _ (fun i => normM n (2^i) n) _ (by positivity) σ hσ hpair
  have ht : total n ≤ K*n*(Real.log n)^2 := pack n P B hn hP (hC n hn) hm
  have q := mul_le_mul_of_nonneg_left (show 1 ≤ (Real.log n)^2 by nlinarith)
    (show 0 ≤ 4*P*(n:ℝ) by positivity)
  exact (lastScale n P hn hP (hC n hn)).trans (by linarith only [ht,q])
