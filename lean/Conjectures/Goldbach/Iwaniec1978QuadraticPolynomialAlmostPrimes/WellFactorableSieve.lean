import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.QuadArith
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes.MertensQuad

/-!
# Box-Dissected Well-Factorable Linear Sieve

This module builds the rational box-dissected Rosser–Iwaniec well-factorable linear sieve
on top of `GaussianChen.linear_sieve_main_bounds` via the exact norm-squaring bridge
`p ↦ ⟨(P_box p : ℤ), 0⟩ : GaussianInt` and `(D, z) ↦ (D^2, z^2)`.

Key components:
1. Box-cutoff Rosser–Iwaniec sieve sum `wfSum` and multiplicative factor `wfG`,
2. Exact upper/lower sifting inequalities `wfSum_sift_bounds` and linear split,
3. The 5-line greedy split `greedy_split_list` of any active box tuple into `M_wf * N = D`,
4. Exact bridge `wfG_eq_gaussian_sieveG` + tiny weight-perturbation lemma `abs_wfG_sub_le`,
5. Profile-level bilinear factorization with exact `∏_j choose(t_j, a_j)` multiplicity,
6. Two-stage combination (`< z₀` fundamental lemma + `[z₀, z)` well-factorable sieve).
-/

noncomputable section

open Finset Real
open scoped BigOperators Classical

namespace Iwaniec1978

/-- Box-cutoff Rosser–Iwaniec sieve sum (`true` = upper, `false` = lower) over a list of
primes `L` with box-endpoint function `P_box : ℕ → ℕ`. -/
def wfSum (P_box : ℕ → ℕ) (f : ℕ → ℝ) : Bool → ℝ → ℕ → List ℕ → ℝ
  | _, _, d0, [] => f d0
  | true, D, d0, p :: L =>
      if ((P_box p : ℝ) ^ 3) < D then
        wfSum P_box f true D d0 L - wfSum P_box f false (D / (P_box p : ℝ)) (d0 * p) L
      else
        wfSum P_box f true D d0 L
  | false, D, d0, p :: L =>
      if ((P_box p : ℝ) ^ 2) < D then
        wfSum P_box f false D d0 L - wfSum P_box f true (D / (P_box p : ℝ)) (d0 * p) L
      else
        0

/-- Multiplicative Rosser–Iwaniec main factor `wfG` corresponding to `wfSum`. -/
def wfG (P_box : ℕ → ℕ) (ω : ℕ → ℝ) : Bool → ℝ → List ℕ → ℝ
  | _, _, [] => 1
  | true, D, p :: L =>
      if ((P_box p : ℝ) ^ 3) < D then
        wfG P_box ω true D L - ω p * wfG P_box ω false (D / (P_box p : ℝ)) L
      else
        wfG P_box ω true D L
  | false, D, p :: L =>
      if ((P_box p : ℝ) ^ 2) < D then
        wfG P_box ω false D L - ω p * wfG P_box ω true (D / (P_box p : ℝ)) L
      else
        0

/-- Sifting product `∏_{p ∈ L} (1 - ω p)`. -/
def wfV (ω : ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | p :: L => (1 - ω p) * wfV ω L

lemma wfV_eq_prod (ω : ℕ → ℝ) (L : List ℕ) :
    wfV ω L = (L.map (fun p => 1 - ω p)).prod := by
  induction L with
  | nil => simp [wfV]
  | cons p L ih => simp [wfV, ih]

/-- Linearity of `wfSum` in `f`. -/
lemma wfSum_linear (P_box : ℕ → ℕ) (X : ℝ) (ω r : ℕ → ℝ) (b : Bool) (D : ℝ) (d0 : ℕ) (L : List ℕ) :
    wfSum P_box (fun d => X * ω d + r d) b D d0 L =
      X * wfSum P_box ω b D d0 L + wfSum P_box r b D d0 L := by
  induction L generalizing b D d0 with
  | nil => simp [wfSum]
  | cons p L ih =>
    cases b with
    | true =>
      simp only [wfSum]
      split_ifs
      · rw [ih true D d0, ih false (D / (P_box p : ℝ)) (d0 * p)]; ring
      · exact ih true D d0
    | false =>
      simp only [wfSum]
      split_ifs
      · rw [ih false D d0, ih true (D / (P_box p : ℝ)) (d0 * p)]; ring
      · ring

/-- Multiplicative evaluation: when `ω (d * p) = ω d * ω p` for `p ∤ d`, `wfSum` factors as `ω d0 * wfG`. -/
lemma wfSum_mul_eq_wfG (P_box : ℕ → ℕ) (ω : ℕ → ℝ)
    (hω_mul : ∀ d p : ℕ, p.Prime → ¬ p ∣ d → ω (d * p) = ω d * ω p)
    (b : Bool) (D : ℝ) (d0 : ℕ) (L : List ℕ)
    (hL_pr : ∀ p ∈ L, p.Prime) (hL_nd : L.Nodup) (hdisj : ∀ p ∈ L, ¬ p ∣ d0) :
    wfSum P_box ω b D d0 L = ω d0 * wfG P_box ω b D L := by
  induction L generalizing b D d0 with
  | nil => simp [wfSum, wfG]
  | cons p L ih =>
    have hp : p.Prime := hL_pr p (by simp)
    have hL_pr' : ∀ q ∈ L, q.Prime := fun q hq => hL_pr q (by simp [hq])
    have ⟨hp_not_L, hL_nd'⟩ := List.nodup_cons.mp hL_nd
    have hp_ndvd : ¬ p ∣ d0 := hdisj p (by simp)
    have hdisj' : ∀ q ∈ L, ¬ q ∣ d0 := fun q hq => hdisj q (by simp [hq])
    have hdisj_p : ∀ q ∈ L, ¬ q ∣ d0 * p := by
      intro q hq hdiv
      have hq_pr := hL_pr' q hq
      rcases hq_pr.dvd_mul.mp hdiv with h1 | h2
      · exact hdisj' q hq h1
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp h2
        exact hp_not_L (heq ▸ hq)
    cases b with
    | true =>
      simp only [wfSum, wfG]
      split_ifs
      · rw [ih true D d0 hL_pr' hL_nd' hdisj', ih false (D / (P_box p : ℝ)) (d0 * p) hL_pr' hL_nd' hdisj_p,
          hω_mul d0 p hp hp_ndvd]; ring
      · exact ih true D d0 hL_pr' hL_nd' hdisj'
    | false =>
      simp only [wfSum, wfG]
      split_ifs
      · rw [ih false D d0 hL_pr' hL_nd' hdisj', ih true (D / (P_box p : ℝ)) (d0 * p) hL_pr' hL_nd' hdisj_p,
          hω_mul d0 p hp hp_ndvd]; ring
      · ring

/-- Exact upper and lower Rosser–Iwaniec sifting inequalities for `wfSum`. -/
theorem wfSum_sift_bounds {α : Type*} (P_box : ℕ → ℕ) (I : Finset α) (a : α → ℝ)
    (ha : ∀ x ∈ I, 0 ≤ a x) (elem : α → ℕ) (D : ℝ) (d0 : ℕ) (L : List ℕ)
    (hL_pr : ∀ p ∈ L, p.Prime) (hL_nd : L.Nodup) (hdisj : ∀ p ∈ L, ¬ p ∣ d0) :
    let A : ℕ → ℝ := fun d => ∑ x ∈ I.filter (fun x => d ∣ elem x), a x
    let S : ℝ := ∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ p ∈ L, ¬ p ∣ elem x), a x
    wfSum P_box A false D d0 L ≤ S ∧ S ≤ wfSum P_box A true D d0 L := by
  intro A
  induction L generalizing D d0 with
  | nil =>
    simp only [wfSum, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨le_rfl, le_rfl⟩
  | cons p L ih =>
    have hp : p.Prime := hL_pr p (by simp)
    have hL_pr' : ∀ q ∈ L, q.Prime := fun q hq => hL_pr q (by simp [hq])
    have ⟨hp_not_L, hL_nd'⟩ := List.nodup_cons.mp hL_nd
    have hp_ndvd : ¬ p ∣ d0 := hdisj p (by simp)
    have hdisj' : ∀ q ∈ L, ¬ q ∣ d0 := fun q hq => hdisj q (by simp [hq])
    have hdisj_p : ∀ q ∈ L, ¬ q ∣ d0 * p := by
      intro q hq hdiv
      have hq_pr := hL_pr' q hq
      rcases hq_pr.dvd_mul.mp hdiv with h1 | h2
      · exact hdisj' q hq h1
      · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp).mp h2
        exact hp_not_L (heq ▸ hq)
    have hcop_d0p : Nat.Coprime d0 p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
    have hbuch :
        (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x) =
        (∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x), a x) +
        (∑ x ∈ I.filter (fun x => (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x) := by
      have hset : I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x) =
          I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x) ∪
          I.filter (fun x => (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨hx, hd0, hL⟩
          by_cases hpx : p ∣ elem x
          · exact Or.inr ⟨hx, hcop_d0p.mul_dvd_of_dvd_of_dvd hd0 hpx, hL⟩
          · exact Or.inl ⟨hx, hd0, hpx, hL⟩
        · rintro (⟨hx, hd0, _, hL⟩ | ⟨hx, hd0p, hL⟩)
          · exact ⟨hx, hd0, hL⟩
          · exact ⟨hx, dvd_trans (dvd_mul_right d0 p) hd0p, hL⟩
      have hdisj_set : Disjoint (I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x))
          (I.filter (fun x => (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hnot := (Finset.mem_filter.mp h1).2.2 p (by simp)
        have hdvd := dvd_trans (dvd_mul_left p d0) (Finset.mem_filter.mp h2).2.1
        exact hnot hdvd
      rw [hset, Finset.sum_union hdisj_set]
    have hS_nn : 0 ≤ ∑ x ∈ I.filter (fun x => d0 ∣ elem x ∧ ∀ q ∈ p :: L, ¬ q ∣ elem x), a x :=
      Finset.sum_nonneg fun x hx => ha x (Finset.mem_filter.mp hx).1
    have hSp_nn : 0 ≤ ∑ x ∈ I.filter (fun x => (d0 * p) ∣ elem x ∧ ∀ q ∈ L, ¬ q ∣ elem x), a x :=
      Finset.sum_nonneg fun x hx => ha x (Finset.mem_filter.mp hx).1
    have ih1 := ih D d0 hL_pr' hL_nd' hdisj'
    have ih2 := ih (D / (P_box p : ℝ)) (d0 * p) hL_pr' hL_nd' hdisj_p
    constructor
    · simp only [wfSum]
      split_ifs
      · linarith [ih1.1, ih2.2, hbuch]
      · exact hS_nn
    · simp only [wfSum]
      split_ifs
      · linarith [ih1.2, ih2.1, hbuch]
      · linarith [ih1.2, hSp_nn, hbuch]

/-- 5-line greedy split: any finite sequence of numbers `P_1, ..., P_r ≥ 1` satisfying
`(∏_{j < i} P_j) * P_i^2 ≤ D = M * N` can be partitioned into two complementary subsequences
with products `≤ M` and `≤ N`. -/
theorem greedy_split_list {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    ∀ (l : List ℝ), (∀ x ∈ l, 1 ≤ x) →
      (∀ i (hi : i < l.length), ((l.take i).prod) * (l.get ⟨i, hi⟩) ^ 2 ≤ M * N) →
      ∃ mask : List Bool, mask.length = l.length ∧
        ((l.zip mask).filter (fun p => p.2 = true) |>.map Prod.fst).prod ≤ M ∧
        ((l.zip mask).filter (fun p => p.2 = false) |>.map Prod.fst).prod ≤ N := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _
    exact ⟨[], rfl, by simp [hM], by simp [hN]⟩
  | append_singleton xs x ih =>
    intro hge hcond
    have hxs_ge : ∀ y ∈ xs, 1 ≤ y := fun y hy => hge y (List.mem_append_left [x] hy)
    have hx_ge : 1 ≤ x := hge x (by simp)
    have hxs_cond : ∀ i (hi : i < xs.length), ((xs.take i).prod) * (xs.get ⟨i, hi⟩) ^ 2 ≤ M * N := by
      intro i hi
      have hi' : i < (xs ++ [x]).length := by simp; omega
      have h1 := hcond i hi'
      have htake : (xs ++ [x]).take i = xs.take i := List.take_append_of_le_length hi.le
      have hget : (xs ++ [x]).get ⟨i, hi'⟩ = xs.get ⟨i, hi⟩ := by
        simp [List.getElem_append_left hi]
      rwa [htake, hget] at h1
    obtain ⟨mask, hlen, hA, hB⟩ := ih hxs_ge hxs_cond
    set A : ℝ := ((xs.zip mask).filter (fun p => p.2 = true) |>.map Prod.fst).prod
    set B : ℝ := ((xs.zip mask).filter (fun p => p.2 = false) |>.map Prod.fst).prod
    have hAB_gen : ∀ (l : List ℝ) (m : List Bool), m.length = l.length →
        ((l.zip m).filter (fun p => p.2 = true) |>.map Prod.fst).prod *
        ((l.zip m).filter (fun p => p.2 = false) |>.map Prod.fst).prod = l.prod := by
      intro l
      induction l with
      | nil => intro m hm; cases m <;> simp at hm ⊢
      | cons y ys ihy =>
        intro m hm
        cases m with
        | nil => simp at hm
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hm
          have hsub := ihy bs hm
          cases b <;> simp only [List.zip_cons_cons, List.filter_cons, decide_true, decide_false,
            Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, List.map_cons, List.prod_cons] <;>
            linear_combination y * hsub
    have hAB : A * B = xs.prod := hAB_gen xs mask hlen
    have hlast : xs.prod * x ^ 2 ≤ M * N := by
      have hi : xs.length < (xs ++ [x]).length := by simp
      have h1 := hcond xs.length hi
      have htake : (xs ++ [x]).take xs.length = xs := by simp
      have hget : (xs ++ [x]).get ⟨xs.length, hi⟩ = x := by simp
      rwa [htake, hget] at h1
    by_cases hAM : A * x ≤ M
    · refine ⟨mask ++ [true], by simp [hlen], ?_, ?_⟩
      · have hzip : (xs ++ [x]).zip (mask ++ [true]) = xs.zip mask ++ [(x, true)] :=
          List.zip_append hlen.symm
        rw [hzip, List.filter_append, List.map_append, List.prod_append]
        simpa [A] using hAM
      · have hzip : (xs ++ [x]).zip (mask ++ [true]) = xs.zip mask ++ [(x, true)] :=
          List.zip_append hlen.symm
        rw [hzip, List.filter_append, List.map_append, List.prod_append]
        simpa [B] using hB
    · have hBN : B * x ≤ N := by
        by_contra hnot
        have h1 : M < A * x := not_le.mp hAM
        have h2 : N < B * x := not_le.mp hnot
        have hprod : M * N < (A * x) * (B * x) := mul_lt_mul'' h1 h2 (by linarith) (by linarith)
        have heq : (A * x) * (B * x) = xs.prod * x ^ 2 := by rw [← hAB]; ring
        linarith
      refine ⟨mask ++ [false], by simp [hlen], ?_, ?_⟩
      · have hzip : (xs ++ [x]).zip (mask ++ [false]) = xs.zip mask ++ [(x, false)] :=
          List.zip_append hlen.symm
        rw [hzip, List.filter_append, List.map_append, List.prod_append]
        simpa [A] using hA
      · have hzip : (xs ++ [x]).zip (mask ++ [false]) = xs.zip mask ++ [(x, false)] :=
          List.zip_append hlen.symm
        rw [hzip, List.filter_append, List.map_append, List.prod_append]
        simpa [B] using hBN

/-- Exact bridge from `wfG` to `GaussianChen.sieveG` via `p ↦ ⟨(P_box p : ℤ), 0⟩` and `D ↦ D^2`. -/
theorem wfG_eq_gaussian_sieveG (P_box : ℕ → ℕ) (hP_pos : ∀ p, 1 ≤ P_box p)
    (b : Bool) (D : ℝ) (hD : 0 < D) (L : List ℕ) :
    let embedP : ℕ → GaussianInt := fun p => ⟨(P_box p : ℤ), 0⟩
    let ω_G : GaussianInt → ℝ := fun z => 2 / Real.sqrt (GaussianChen.gnorm z : ℝ)
    wfG P_box (fun p => 2 / (P_box p : ℝ)) b D L =
      GaussianChen.sieveG ω_G b (D ^ 2) (L.map embedP) := by
  intro embedP ω_G
  have hgnorm : ∀ p : ℕ, (GaussianChen.gnorm (embedP p) : ℝ) = (P_box p : ℝ) ^ 2 := by
    intro p
    unfold embedP GaussianChen.gnorm
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, zero_mul, add_zero, Int.toNat_of_nonneg (mul_self_nonneg _),
      Nat.cast_mul, sq]
    norm_cast
  have hω_eq : ∀ p : ℕ, ω_G (embedP p) = 2 / (P_box p : ℝ) := by
    intro p
    dsimp only [ω_G]
    rw [hgnorm p, Real.sqrt_sq (by positivity)]
  induction L generalizing b D with
  | nil => simp [wfG, GaussianChen.sieveG]
  | cons p L ih =>
    have hPp_pos : (0 : ℝ) < (P_box p : ℝ) := by exact_mod_cast (hP_pos p)
    have hDsq_div : D ^ 2 / (GaussianChen.gnorm (embedP p) : ℝ) = (D / (P_box p : ℝ)) ^ 2 := by
      rw [hgnorm p, div_pow]
    cases b with
    | true =>
      simp only [wfG, List.map_cons, GaussianChen.sieveG]
      have hcond : (P_box p : ℝ) ^ 3 < D ↔ (GaussianChen.gnorm (embedP p) : ℝ) ^ 3 < D ^ 2 := by
        rw [hgnorm p]
        have heq : ((P_box p : ℝ) ^ 2) ^ 3 = ((P_box p : ℝ) ^ 3) ^ 2 := by ring
        rw [heq]
        constructor
        · intro h; nlinarith [pow_pos hPp_pos 3]
        · intro h; nlinarith [pow_pos hPp_pos 3]
      by_cases h : (P_box p : ℝ) ^ 3 < D
      · rw [if_pos h, if_pos (hcond.mp h), hω_eq p, hDsq_div,
          ih true D hD, ih false (D / (P_box p : ℝ)) (div_pos hD hPp_pos)]
      · rw [if_neg h, if_neg (mt hcond.mpr h), ih true D hD]
    | false =>
      simp only [wfG, List.map_cons, GaussianChen.sieveG]
      have hcond : (P_box p : ℝ) ^ 2 < D ↔ (GaussianChen.gnorm (embedP p) : ℝ) ^ 2 < D ^ 2 := by
        rw [hgnorm p]
        constructor
        · intro h; nlinarith [pow_pos hPp_pos 2]
        · intro h; nlinarith [pow_pos hPp_pos 2]
      by_cases h : (P_box p : ℝ) ^ 2 < D
      · rw [if_pos h, if_pos (hcond.mp h), hω_eq p, hDsq_div,
          ih false D hD, ih true (D / (P_box p : ℝ)) (div_pos hD hPp_pos)]
      · rw [if_neg h, if_neg (mt hcond.mpr h)]

/-- Elementary absolute upper bound `|wfG P_box ω b D L| ≤ ∏_{p ∈ L} (1 + ω p)` for `ω ≥ 0`. -/
lemma abs_wfG_le (P_box : ℕ → ℕ) (ω : ℕ → ℝ) (b : Bool) (D : ℝ) (L : List ℕ)
    (hω : ∀ p ∈ L, 0 ≤ ω p) :
    |wfG P_box ω b D L| ≤ (L.map (fun p => 1 + ω p)).prod := by
  induction L generalizing b D with
  | nil => simp [wfG]
  | cons p L ih =>
    have hp : 0 ≤ ω p := hω p (List.mem_cons_self ..)
    have hL : ∀ q ∈ L, 0 ≤ ω q := fun q hq => hω q (List.mem_cons_of_mem p hq)
    have hP_nn : 0 ≤ (L.map (fun q => 1 + ω q)).prod :=
      List.prod_nonneg fun x hx => by
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; linarith [hL q hq]
    simp only [List.map_cons, List.prod_cons]
    cases b with
    | true =>
      simp only [wfG]
      split_ifs
      · calc |wfG P_box ω true D L - ω p * wfG P_box ω false (D / (P_box p : ℝ)) L|
            ≤ |wfG P_box ω true D L| + |ω p * wfG P_box ω false (D / (P_box p : ℝ)) L| := abs_sub _ _
          _ = |wfG P_box ω true D L| + ω p * |wfG P_box ω false (D / (P_box p : ℝ)) L| := by
              rw [abs_mul, abs_of_nonneg hp]
          _ ≤ (L.map (fun q => 1 + ω q)).prod + ω p * (L.map (fun q => 1 + ω q)).prod :=
              (add_le_add (ih true D hL) (mul_le_mul_of_nonneg_left (ih false _ hL) hp))
          _ = (1 + ω p) * (L.map (fun q => 1 + ω q)).prod := by ring
      · exact (ih true D hL).trans (by nlinarith)
    | false =>
      simp only [wfG]
      split_ifs
      · calc |wfG P_box ω false D L - ω p * wfG P_box ω true (D / (P_box p : ℝ)) L|
            ≤ |wfG P_box ω false D L| + |ω p * wfG P_box ω true (D / (P_box p : ℝ)) L| := abs_sub _ _
          _ = |wfG P_box ω false D L| + ω p * |wfG P_box ω true (D / (P_box p : ℝ)) L| := by
              rw [abs_mul, abs_of_nonneg hp]
          _ ≤ (L.map (fun q => 1 + ω q)).prod + ω p * (L.map (fun q => 1 + ω q)).prod :=
              (add_le_add (ih false D hL) (mul_le_mul_of_nonneg_left (ih true _ hL) hp))
          _ = (1 + ω p) * (L.map (fun q => 1 + ω q)).prod := by ring
      · rw [abs_zero]; exact mul_nonneg (by linarith) hP_nn

/-- Weight-perturbation stability of `wfG`:
`|wfG ω₁ - wfG ω₂| ≤ (∑_{p ∈ L} |ω₁ p - ω₂ p|) * ∏_{p ∈ L} (1 + max (ω₁ p) (ω₂ p))`. -/
lemma abs_wfG_sub_le (P_box : ℕ → ℕ) (ω₁ ω₂ : ℕ → ℝ) (b : Bool) (D : ℝ) (L : List ℕ)
    (hω₁ : ∀ p ∈ L, 0 ≤ ω₁ p) (hω₂ : ∀ p ∈ L, 0 ≤ ω₂ p) :
    |wfG P_box ω₁ b D L - wfG P_box ω₂ b D L| ≤
      (L.map (fun p => |ω₁ p - ω₂ p|)).sum *
        (L.map (fun p => 1 + max (ω₁ p) (ω₂ p))).prod := by
  induction L generalizing b D with
  | nil => simp [wfG]
  | cons p L ih =>
    have hp1 : 0 ≤ ω₁ p := hω₁ p (List.mem_cons_self ..)
    have hp2 : 0 ≤ ω₂ p := hω₂ p (List.mem_cons_self ..)
    have hL1 : ∀ q ∈ L, 0 ≤ ω₁ q := fun q hq => hω₁ q (List.mem_cons_of_mem p hq)
    have hL2 : ∀ q ∈ L, 0 ≤ ω₂ q := fun q hq => hω₂ q (List.mem_cons_of_mem p hq)
    set S' : ℝ := (L.map (fun q => |ω₁ q - ω₂ q|)).sum
    set P' : ℝ := (L.map (fun q => 1 + max (ω₁ q) (ω₂ q))).prod
    have hS'_nn : 0 ≤ S' := List.sum_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; exact abs_nonneg _
    have hP'_nn : 0 ≤ P' := List.prod_nonneg fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; linarith [hL1 q hq, le_max_left (ω₁ q) (ω₂ q)]
    have hP2_le : (L.map (fun q => 1 + ω₂ q)).prod ≤ P' := by
      have hgen : ∀ (l : List ℕ), (∀ q ∈ l, 0 ≤ ω₁ q) → (∀ q ∈ l, 0 ≤ ω₂ q) →
          (l.map (fun q => 1 + ω₂ q)).prod ≤ (l.map (fun q => 1 + max (ω₁ q) (ω₂ q))).prod := by
        intro l
        induction l with
        | nil => intros; simp
        | cons q l' ihl =>
          intro h1 h2
          simp only [List.map_cons, List.prod_cons]
          have hq2 := h2 q (List.mem_cons_self ..)
          have hl2 := fun r hr => h2 r (List.mem_cons_of_mem q hr)
          have hnn : 0 ≤ (l'.map (fun r => 1 + ω₂ r)).prod := List.prod_nonneg fun x hx => by
            rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; linarith [hl2 r hr]
          exact mul_le_mul (by linarith [le_max_right (ω₁ q) (ω₂ q)])
            (ihl (fun r hr => h1 r (List.mem_cons_of_mem q hr)) hl2) hnn (by linarith [le_max_right (ω₁ q) (ω₂ q)])
      exact hgen L hL1 hL2
    have hM_nn : 0 ≤ max (ω₁ p) (ω₂ p) := le_trans hp1 (le_max_left _ _)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hstep : ∀ (g1a g2a g1b g2b : ℝ),
        |g1a - g2a| ≤ S' * P' → |g1b - g2b| ≤ S' * P' → |g2b| ≤ P' →
        |(g1a - ω₁ p * g1b) - (g2a - ω₂ p * g2b)| ≤ (|ω₁ p - ω₂ p| + S') * ((1 + max (ω₁ p) (ω₂ p)) * P') := by
      intro g1a g2a g1b g2b ha hb h2b
      have hrew : (g1a - ω₁ p * g1b) - (g2a - ω₂ p * g2b) =
          (g1a - g2a) - ω₁ p * (g1b - g2b) - (ω₁ p - ω₂ p) * g2b := by ring
      rw [hrew]
      calc |(g1a - g2a) - ω₁ p * (g1b - g2b) - (ω₁ p - ω₂ p) * g2b|
          ≤ |(g1a - g2a) - ω₁ p * (g1b - g2b)| + |(ω₁ p - ω₂ p) * g2b| := abs_sub _ _
        _ ≤ |g1a - g2a| + |ω₁ p * (g1b - g2b)| + |(ω₁ p - ω₂ p) * g2b| :=
            (add_le_add (abs_sub _ _) le_rfl)
        _ = |g1a - g2a| + ω₁ p * |g1b - g2b| + |ω₁ p - ω₂ p| * |g2b| := by
            rw [abs_mul, abs_of_nonneg hp1, abs_mul]
        _ ≤ S' * P' + max (ω₁ p) (ω₂ p) * (S' * P') + |ω₁ p - ω₂ p| * P' := by
            refine add_le_add (add_le_add ha ?_) (mul_le_mul_of_nonneg_left h2b (abs_nonneg _))
            exact mul_le_mul (le_max_left _ _) hb (abs_nonneg _) hM_nn
        _ ≤ (|ω₁ p - ω₂ p| + S') * ((1 + max (ω₁ p) (ω₂ p)) * P') := by
            nlinarith [mul_nonneg (abs_nonneg (ω₁ p - ω₂ p)) (mul_nonneg hM_nn hP'_nn)]
    cases b with
    | true =>
      simp only [wfG]
      split_ifs
      · exact hstep _ _ _ _ (ih true D hL1 hL2) (ih false _ hL1 hL2)
          ((abs_wfG_le P_box ω₂ false _ L hL2).trans hP2_le)
      · exact (ih true D hL1 hL2).trans
          (mul_le_mul (by linarith [abs_nonneg (ω₁ p - ω₂ p)]) (by nlinarith) hP'_nn (by linarith [abs_nonneg (ω₁ p - ω₂ p)]))
    | false =>
      simp only [wfG]
      split_ifs
      · exact hstep _ _ _ _ (ih false D hL1 hL2) (ih true _ hL1 hL2)
          ((abs_wfG_le P_box ω₂ true _ L hL2).trans hP2_le)
      · rw [sub_self, abs_zero]
        exact mul_nonneg (add_nonneg (abs_nonneg _) hS'_nn) (mul_nonneg (by linarith) hP'_nn)

/-- Active box-value sequence predicate for the Rosser–Iwaniec well-factorable sieve. -/
def wfActive : Bool → ℝ → List ℕ → Prop
  | true, _, [] => True
  | false, _, [] => True
  | true, D, P :: Ps => (P : ℝ) ^ 3 < D ∧ wfActive false (D / (P : ℝ)) Ps
  | false, D, P :: Ps => (P : ℝ) ^ 2 < D ∧ wfActive true (D / (P : ℝ)) Ps

/-- Every active sorted box-value list `xs` satisfies the greedy-splitting condition at every index. -/
lemma wfActive_greedy_cond (b : Bool) (D : ℝ) (xs : List ℕ)
    (hpos : ∀ P ∈ xs, 1 ≤ P) (hact : wfActive b D xs) :
    ∀ (i : ℕ) (hi : i < xs.length),
      ((xs.take i).map (fun P => (P : ℝ))).prod * (xs.get ⟨i, hi⟩ : ℝ) ^ 2 ≤ D := by
  induction xs generalizing b D with
  | nil => intro i hi; simp at hi
  | cons P Ps ih =>
    intro i hi
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hpos P (List.mem_cons_self ..)
    have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
    have hPs_pos : ∀ Q ∈ Ps, 1 ≤ Q := fun Q hQ => hpos Q (List.mem_cons_of_mem P hQ)
    cases i with
    | zero =>
      have htake : ((P :: Ps).take 0).map (fun Q => (Q : ℝ)) = [] := rfl
      have hget : (P :: Ps).get ⟨0, hi⟩ = P := rfl
      rw [htake, List.prod_nil, one_mul, hget]
      cases b with
      | true =>
        have h3 : (P : ℝ) ^ 3 < D := hact.1
        have h23 : (P : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hP1
        linarith
      | false => exact hact.1.le
    | succ j =>
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.get_eq_getElem, List.getElem_cons_succ]
      have hj : j < Ps.length := Nat.lt_of_succ_lt_succ hi
      have hsub : ((Ps.take j).map (fun Q => (Q : ℝ))).prod * (Ps.get ⟨j, hj⟩ : ℝ) ^ 2 ≤ D / (P : ℝ) := by
        cases b with
        | true => exact ih false (D / (P : ℝ)) hPs_pos hact.2 j hj
        | false => exact ih true (D / (P : ℝ)) hPs_pos hact.2 j hj
      have hmul := mul_le_mul_of_nonneg_left hsub hP_pos.le
      rw [mul_div_cancel₀ _ hP_pos.ne'] at hmul
      simpa [mul_assoc, List.get_eq_getElem] using hmul

/-- Exact expansion of `wfSum P_box R b D d L` over `L.sublists`, depending ONLY on
`S.map P_box`, whenever `L` is sorted with non-increasing `P_box` and `b = false → ∀ p ∈ L, P_box p ^ 2 < D`. -/
lemma wfSum_eq_sublists_sum (P_box : ℕ → ℕ) (R : ℕ → ℝ) (b : Bool) (D : ℝ) (d : ℕ) (L : List ℕ)
    (hP_pos : ∀ p ∈ L, 1 ≤ P_box p)
    (hsort : L.Pairwise (fun a b => P_box b ≤ P_box a))
    (hhead : b = false → ∀ p ∈ L, (P_box p : ℝ) ^ 2 < D) :
    wfSum P_box R b D d L =
      (L.sublists.map (fun S =>
        if wfActive b D (S.map P_box) then (-1 : ℝ) ^ S.length * R (d * S.prod) else 0)).sum := by
  induction L generalizing b D d with
  | nil => cases b <;> simp [wfSum, wfActive]
  | cons p L ih =>
    have hPp1 : 1 ≤ P_box p := hP_pos p (List.mem_cons_self ..)
    have hPp_pos : (0 : ℝ) < (P_box p : ℝ) := by exact_mod_cast hPp1
    have hL_pos : ∀ q ∈ L, 1 ≤ P_box q := fun q hq => hP_pos q (List.mem_cons_of_mem p hq)
    have hL_sort : L.Pairwise (fun a b => P_box b ≤ P_box a) := (List.pairwise_cons.mp hsort).2
    have hL_le_p : ∀ q ∈ L, P_box q ≤ P_box p := (List.pairwise_cons.mp hsort).1
    have hflat_sum : ∀ (ls : List (List ℕ)) (f : List ℕ → ℝ),
        ((ls.flatMap (fun x => [x, p :: x])).map f).sum =
        (ls.map f).sum + (ls.map (fun S => f (p :: S))).sum := by
      intro ls f
      induction ls with
      | nil => simp
      | cons a ls ihs =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, ihs]
        ring
    have hmap_sum : ∀ f : List ℕ → ℝ,
        ((p :: L).sublists.map f).sum = (L.sublists.map f).sum + (L.sublists.map (fun S => f (p :: S))).sum := by
      intro f
      rw [List.sublists_cons]
      exact hflat_sum L.sublists f
    have hneg_sum : ∀ (l : List (List ℕ)) (f : List ℕ → ℝ),
        -(l.map f).sum = (l.map (fun S => -f S)).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a l ihl => simp only [List.map_cons, List.sum_cons, ← ihl]; ring
    rw [hmap_sum]
    cases b with
    | true =>
      simp only [wfSum]
      have h1 := ih true D d hL_pos hL_sort (fun h => by cases h)
      by_cases h3 : (P_box p : ℝ) ^ 3 < D
      · rw [if_pos h3, h1]
        have hhead' : ∀ q ∈ L, (P_box q : ℝ) ^ 2 < D / (P_box p : ℝ) := by
          intro q hq
          rw [lt_div_iff₀ hPp_pos]
          have hqp : (P_box q : ℝ) ≤ (P_box p : ℝ) := by exact_mod_cast hL_le_p q hq
          have hsq : (P_box q : ℝ) ^ 2 ≤ (P_box p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hqp 2
          have h3' : (P_box q : ℝ) ^ 2 * (P_box p : ℝ) ≤ (P_box p : ℝ) ^ 3 := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_right hsq hPp_pos.le
          linarith
        have h2 := ih false (D / (P_box p : ℝ)) (d * p) hL_pos hL_sort (fun _ => hhead')
        rw [h2, sub_eq_add_neg]; congr 1
        rw [hneg_sum]
        congr 1; apply List.map_congr_left; intro S _
        simp only [List.map_cons, wfActive, List.length_cons, List.prod_cons, pow_succ]
        by_cases ha : wfActive false (D / (P_box p : ℝ)) (S.map P_box)
        · rw [if_pos ha, if_pos ⟨h3, ha⟩]; rw [mul_assoc]; ring
        · rw [if_neg ha, if_neg (fun h => ha h.2)]; simp
      · rw [if_neg h3, h1]
        have hzero : (L.sublists.map (fun S =>
            if wfActive true D ((p :: S).map P_box) then (-1 : ℝ) ^ (p :: S).length * R (d * (p :: S).prod) else 0)).sum = 0 := by
          apply List.sum_eq_zero; intro x hx
          rcases List.mem_map.mp hx with ⟨S, _, rfl⟩
          simp only [List.map_cons, wfActive]
          exact if_neg (fun h => h3 h.1)
        rw [hzero, add_zero]
    | false =>
      have hp2 : (P_box p : ℝ) ^ 2 < D := hhead rfl p (List.mem_cons_self ..)
      simp only [wfSum, if_pos hp2]
      have h1 := ih false D d hL_pos hL_sort (fun _ q hq => hhead rfl q (List.mem_cons_of_mem p hq))
      have h2 := ih true (D / (P_box p : ℝ)) (d * p) hL_pos hL_sort (fun h => by cases h)
      rw [h1, h2, sub_eq_add_neg]; congr 1
      rw [hneg_sum]
      congr 1; apply List.map_congr_left; intro S _
      simp only [List.map_cons, wfActive, List.length_cons, List.prod_cons, pow_succ]
      by_cases ha : wfActive true (D / (P_box p : ℝ)) (S.map P_box)
      · rw [if_pos ha, if_pos ⟨hp2, ha⟩]; rw [mul_assoc]; ring
      · rw [if_neg ha, if_neg (fun h => ha h.2)]; simp

/-- For subsets `S₁, S₂` of a finite set `U` of primes, `Disjoint S₁ S₂` iff their products are coprime. -/
lemma disjoint_iff_coprime_prod_primes {U S₁ S₂ : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (h1 : S₁ ⊆ U) (h2 : S₂ ⊆ U) :
    Disjoint S₁ S₂ ↔ Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) := by
  constructor
  · intro hdisj
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpr_p := hU p (h1 hp)
    have hpr_q := hU q (h2 hq)
    have hne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq)
    exact (Nat.coprime_primes hpr_p hpr_q).mpr hne
  · intro hcop
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpr := hU p (h1 hp1)
    have hd1 : p ∣ ∏ q ∈ S₁, q := Finset.dvd_prod_of_mem _ hp1
    have hd2 : p ∣ ∏ q ∈ S₂, q := Finset.dvd_prod_of_mem _ hp2
    have hdg : p ∣ Nat.gcd (∏ q ∈ S₁, q) (∏ q ∈ S₂, q) := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one] at hdg
    exact hpr.not_dvd_one hdg

/-- Exact binomial profile factorization identity: summing `R (∏ S)` over all subsets `S ⊆ U`
with box-value multiset `M_prof + N_prof` equals `(1 / C_prof)` times the coprime bilinear sum
over subsets `S₁, S₂ ⊆ U` with box-value multisets `M_prof` and `N_prof`. -/
lemma sum_profile_eq_div_choose_bilinear {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime)
    (P_box : ℕ → ℕ) (M_prof N_prof : Multiset ℕ) (R : ℕ → ℝ) :
    let J_prof := M_prof + N_prof
    let ProfSet : Multiset ℕ → Finset (Finset ℕ) := fun K => U.powerset.filter (fun S => S.val.map P_box = K)
    let C_prof : ℕ := ∏ P ∈ J_prof.toFinset, Nat.choose (M_prof.count P + N_prof.count P) (M_prof.count P)
    1 ≤ C_prof ∧
    ∑ S ∈ ProfSet J_prof, R (∏ p ∈ S, p) =
      (1 / (C_prof : ℝ)) *
        ∑ S₁ ∈ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
          if Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) then R ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p)) else 0 := by
  intro J_prof ProfSet C_prof
  have hC_pos : 1 ≤ C_prof := by
    dsimp only [C_prof]
    exact Finset.one_le_prod' fun P _ => Nat.choose_pos (Nat.le_add_right _ _)
  refine ⟨hC_pos, ?_⟩
  have hfiber_card : ∀ S ∈ ProfSet J_prof,
      ((ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S)).card = C_prof := by
    intro S hS
    have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSJ : S.val.map P_box = J_prof := (Finset.mem_filter.mp hS).2
    let SubM : Finset (Finset ℕ) := S.powerset.filter (fun S₁ => S₁.val.map P_box = M_prof)
    have hbij1 : ((ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S)).card = SubM.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        have hm := Finset.mem_filter.mp hp
        have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hm.1).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hp1.2⟩
        rw [← hm.2.2]; exact Finset.subset_union_left
      · intro p₁ h1 p₂ h2 heq
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        have hs2 : p₁.2 = p₂.2 := by
          have hA : p₁.2 = S \ p₁.1 := by rw [← hm1.2, Finset.union_sdiff_cancel_left hm1.1]
          have hB : p₂.2 = S \ p₂.1 := by rw [← hm2.2, Finset.union_sdiff_cancel_left hm2.1]
          rw [hA, hB, heq]
        exact Prod.ext heq hs2
      · intro S₁ hS₁
        have hS1S : S₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
        have hS1M : S₁.val.map P_box = M_prof := (Finset.mem_filter.mp hS₁).2
        let S₂ := S \ S₁
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
        have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS1S
        have hS2N : S₂.val.map P_box = N_prof := by
          have hadd : S₁.val + S₂.val = S.val := by
            rw [← hunion, ← Finset.disjUnion_eq_union _ _ hdisj]; rfl
          have hmap : S₁.val.map P_box + S₂.val.map P_box = S.val.map P_box := by
            rw [← Multiset.map_add, hadd]
          rw [hS1M, hSJ] at hmap
          exact add_left_cancel hmap
        refine ⟨(S₁, S₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hdisj, hunion⟩, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS1S.trans hSU), hS1M⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hSU), hS2N⟩
    rw [hbij1]
    -- Count SubM by splitting S into fibers B_P = S.filter (P_box · = P) over P ∈ J_prof.toFinset
    let B : ℕ → Finset ℕ := fun P => S.filter (fun p => P_box p = P)
    have hB_card : ∀ P ∈ J_prof.toFinset, (B P).card = M_prof.count P + N_prof.count P := by
      intro P _
      have h1 : (B P).card = (S.val.map P_box).count P := by
        dsimp only [B]; rw [Finset.card_filter, Multiset.count_map]
        have h2 : (S.val.filter (fun a => P = P_box a)).card = ∑ x ∈ S, if P_box x = P then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext x; simp [eq_comm]
        simpa [Finset.sum_boole] using h2.symm
      rw [h1, hSJ, Multiset.count_add]
    have hmem_J : ∀ p ∈ S, P_box p ∈ J_prof.toFinset := fun p hp => by
      rw [Multiset.mem_toFinset, ← hSJ]; exact Multiset.mem_map_of_mem P_box hp
    let PiTarget := ∀ P : J_prof.toFinset, { T : Finset ℕ // T ∈ (B P.1).powersetCard (M_prof.count P.1) }
    let toPi : SubM → PiTarget := fun S₁ P =>
      ⟨S₁.1 ∩ B P.1, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, by
        have hS1M : S₁.1.val.map P_box = M_prof := (Finset.mem_filter.mp S₁.2).2
        have hS1S : S₁.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp S₁.2).1
        have heq : S₁.1 ∩ B P.1 = S₁.1.filter (fun p => P_box p = P.1) := by
          ext p; simp only [B, Finset.mem_inter, Finset.mem_filter]; exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, hS1S h1, h2⟩⟩
        rw [heq, ← hS1M, Multiset.count_map]
        have h2 : (S₁.1.val.filter (fun a => P.1 = P_box a)).card = (S₁.1.filter (fun p => P_box p = P.1)).card := by
          congr 1; ext x; simp [eq_comm]
        exact h2.symm⟩⟩
    let ofPi : PiTarget → SubM := fun f =>
      ⟨J_prof.toFinset.attach.biUnion (fun P => (f P).1), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨P, _, hpf⟩
        exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f P).2).1 hpf)).1), by
        ext P
        have hdisj_f : Set.PairwiseDisjoint (↑J_prof.toFinset.attach) (fun Q : J_prof.toFinset => (f Q).1) := by
          intro Q₁ _ Q₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          have h1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f Q₁).2).1 hp1)).2
          have h2 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f Q₂).2).1 hp2)).2
          exact hne (Subtype.ext (h1.symm.trans h2))
        have hcnt_map : ((J_prof.toFinset.attach.biUnion fun Q => (f Q).1).val.map P_box).count P =
            ((J_prof.toFinset.attach.biUnion fun Q => (f Q).1).filter (fun p => P_box p = P)).card := by
          rw [Multiset.count_map]; congr 1; ext x; simp [eq_comm]
        rw [hcnt_map]
        by_cases hP : P ∈ J_prof.toFinset
        · have heq : (J_prof.toFinset.attach.biUnion fun Q => (f Q).1).filter (fun p => P_box p = P) = (f ⟨P, hP⟩).1 := by
            ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨⟨Q, hpQ⟩, hpP⟩
              have hQ : P_box p = Q.1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f Q).2).1 hpQ)).2
              have hQP : Q = ⟨P, hP⟩ := Subtype.ext (hQ.symm.trans hpP)
              exact hQP ▸ hpQ
            · intro hpP
              exact ⟨⟨⟨P, hP⟩, hpP⟩, (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f ⟨P, hP⟩).2).1 hpP)).2⟩
          rw [heq]; exact (Finset.mem_powersetCard.mp (f ⟨P, hP⟩).2).2
        · have hM0 : M_prof.count P = 0 := Multiset.count_eq_zero.mpr (fun h => hP (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl h))))
          rw [hM0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hpP
          rcases Finset.mem_biUnion.mp hp with ⟨Q, _, hpQ⟩
          have hQ : P_box p = Q.1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f Q).2).1 hpQ)).2
          exact hP (hpP ▸ hQ.symm ▸ Q.2)⟩⟩
    have hleft : Function.LeftInverse ofPi toPi := by
      intro S₁; ext p
      simp only [ofPi, toPi, Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_inter, B, Finset.mem_filter]
      constructor
      · rintro ⟨_, hp, _, _⟩; exact hp
      · intro hp
        have hpS : p ∈ S := Finset.mem_powerset.mp (Finset.mem_filter.mp S₁.2).1 hp
        exact ⟨⟨P_box p, hmem_J p hpS⟩, hp, hpS, rfl⟩
    have hright : Function.RightInverse ofPi toPi := by
      intro f; funext P; ext p
      simp only [ofPi, toPi, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_attach, true_and, B, Finset.mem_filter]
      constructor
      · rintro ⟨⟨Q, hpQ⟩, _, hpP⟩
        have hQ : P_box p = Q.1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f Q).2).1 hpQ)).2
        have hQP : Q = P := Subtype.ext (hQ.symm.trans hpP)
        exact hQP ▸ hpQ
      · intro hpP
        have hsub := Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f P).2).1 hpP)
        exact ⟨⟨P, hpP⟩, hsub.1, hsub.2⟩
    calc SubM.card = Fintype.card SubM := (Fintype.card_coe SubM).symm
      _ = Fintype.card PiTarget := Fintype.card_congr ⟨toPi, ofPi, hleft, hright⟩
      _ = ∏ P : J_prof.toFinset, Fintype.card { T : Finset ℕ // T ∈ (B P.1).powersetCard (M_prof.count P.1) } := Fintype.card_pi
      _ = ∏ P ∈ J_prof.toFinset, ((B P).powersetCard (M_prof.count P)).card := by
          rw [← Finset.prod_attach J_prof.toFinset]; refine Finset.prod_congr rfl fun P _ => Fintype.card_coe _
      _ = ∏ P ∈ J_prof.toFinset, Nat.choose (B P).card (M_prof.count P) := by
          refine Finset.prod_congr rfl fun P _ => Finset.card_powersetCard _ _
      _ = C_prof := Finset.prod_congr rfl fun P hP => by rw [hB_card P hP]
  -- Double counting over (S₁, S₂) → S₁ ∪ S₂
  have hdouble :
      ∑ S₁ ∈ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
        (if Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) then R ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p)) else 0) =
      (C_prof : ℝ) * ∑ S ∈ ProfSet J_prof, R (∏ p ∈ S, p) := by
    have hprod_sum :
        ∑ S₁ ∈ ProfSet M_prof, ∑ S₂ ∈ ProfSet N_prof,
          (if Nat.Coprime (∏ p ∈ S₁, p) (∏ p ∈ S₂, p) then R ((∏ p ∈ S₁, p) * (∏ p ∈ S₂, p)) else 0) =
        ∑ p ∈ (ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2), R (∏ q ∈ p.1 ∪ p.2, q) := by
      rw [← Finset.sum_product', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h1 : p.1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
      have h2 : p.2 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1
      have hiff := disjoint_iff_coprime_prod_primes hU h1 h2
      by_cases hd : Disjoint p.1 p.2
      · rw [if_pos (hiff.mp hd), if_pos hd, Finset.prod_union hd]
      · rw [if_neg (mt hiff.mpr hd), if_neg hd]
    rw [hprod_sum]
    have hmaps : ∀ p ∈ (ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2), p.1 ∪ p.2 ∈ ProfSet J_prof := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hp1 := Finset.mem_filter.mp (Finset.mem_product.mp hm.1).1
      have hp2 := Finset.mem_filter.mp (Finset.mem_product.mp hm.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hp1.1) (Finset.mem_powerset.mp hp2.1)), ?_⟩
      have hadd : (p.1 ∪ p.2).val = p.1.val + p.2.val := by
        rw [← Finset.disjUnion_eq_union _ _ hm.2]; rfl
      rw [hadd, Multiset.map_add, hp1.2, hp2.2]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hfilt : ((ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2)).filter (fun p => p.1 ∪ p.2 = S) =
        (ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S) := by
      ext p; simp only [Finset.mem_filter, and_assoc]
    rw [hfilt]
    have hcongr : ∀ p ∈ (ProfSet M_prof ×ˢ ProfSet N_prof).filter (fun p => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S),
        R (∏ q ∈ p.1 ∪ p.2, q) = R (∏ q ∈ S, q) := fun p hp => by rw [(Finset.mem_filter.mp hp).2.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hfiber_card S hS]
  rw [hdouble]
  have hC0 : (C_prof : ℝ) ≠ 0 := by exact_mod_cast (by omega : C_prof ≠ 0)
  field_simp [hC0]

end Iwaniec1978
