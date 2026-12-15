import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C011Law

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Erase.CRT
/-! # Independent residues of a complete period

The explicit map from a complete interval to the product of residue spaces
lets us use the ordinary counting measure on both sides.
-/

noncomputable section
open Finset
namespace Chowla.Erase

/-- Product of the primes in the given set. -/
def modulus (S : Finset ℕ) := ∏ p ∈ S, p

variable {S : Finset ℕ}

lemma modulus_pos (hp : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero))

lemma dvd_modulus {p : ℕ} (h : p ∈ S) : p ∣ modulus S :=
  Finset.dvd_prod_of_mem (fun n => n) h

/-- The residue vector, indexed by membership in the prime set. -/
def residues (hp : ∀ p ∈ S, Nat.Prime p) (x : Fin (modulus S)) (p : S) : Fin p.val :=
  ⟨x.val % p.val, Nat.mod_lt _ (hp _ p.property).pos⟩

theorem residues_bijective (hp : ∀ p ∈ S, Nat.Prime p) :
    Function.Bijective (residues hp) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro y
    let a : ℕ → ℕ := fun p => if h : p ∈ S then (y ⟨p,h⟩).val else 0
    have hn : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).ne_zero
    have hc : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne
    let z := Nat.chineseRemainderOfFinset a id S hn hc
    refine ⟨⟨z.val, Nat.chineseRemainderOfFinset_lt_prod a id hn hc⟩, ?_⟩
    funext p
    apply Fin.ext
    have he : z.val % p.val = a p.val % p.val := z.property p.val p.property
    change z.val % p.val = (y p).val
    rw [he]
    simp only [a, dite_eq_left p.property, Nat.mod_eq_of_lt (y p).isLt]
  · rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact (prod_coe_sort S (fun n => n)).symm

/-- The complete-period sum of a product factors exactly. -/
theorem sum_prod_residues {R : Type*} [CommSemiring R]
    (hp : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ → R) :
    (∑ z ∈ range (modulus S), ∏ p ∈ S, f p (z % p)) =
      ∏ p ∈ S, ∑ r ∈ range p, f p r := by
  let g (p : S) (r : Fin p.val) := f p.val r.val
  calc
    _ = ∑ z : Fin (modulus S), ∏ p ∈ S, f p (z.val % p) :=
      (Fin.sum_univ_eq_sum_range (fun z => ∏ p ∈ S, f p (z % p)) _).symm
    _ = ∑ y : ((p : S) → Fin p.val), ∏ p : S, g p (y p) := by
      refine Fintype.sum_bijective _ (residues_bijective hp) _ _ ?_
      exact fun z => (prod_coe_sort S (fun p => f p (z.val % p))).symm
    _ = ∏ p : S, ∑ r : Fin p.val, g p r := (Fintype.prod_sum g).symm
    _ = ∏ p : S, ∑ r ∈ range p.val, f p.val r :=
      prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (f p.val) p.val
    _ = _ := prod_coe_sort S (fun p => ∑ r ∈ range p, f p r)

end Chowla.Erase
end

-- Chowla.Erase.Concentration
/-! # A finite maximal inequality on a product of prime residue spaces

We use exponential moments at a small real parameter. Independence follows
from the explicit residue bijection. The only cost for choosing an array
after seeing all the residues is logarithmic in the dictionary size.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
namespace Chowla.Erase

variable {S : Finset ℕ} {t : ℝ}

lemma exp_le_quadratic (ht : |t| ≤ 1 / 3) {x : ℝ} (hx : |x| ≤ 3) :
    exp (t * x) ≤ 1 + t * x + 9 * t ^ 2 := by
  have h : |t * x| ≤ 3 * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg t)
  have hs : |t * x| ^ 2 ≤ (3 * |t|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h _
  rw [sq_abs, mul_pow (3 : ℝ), sq_abs] at hs
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |t * x| ≤ 1 by linarith))).2
  linarith

lemma sum_exp_centered {p : ℕ} {f : ℕ → ℝ} (ht : |t| ≤ 1 / 3)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ 3) :
    ∑ r ∈ range p, exp (t * f r) ≤ p * exp (9 * t ^ 2) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t * f r + 9 * t ^ 2) :=
      sum_le_sum fun r hr => exp_le_quadratic ht (hb r hr)
    _ = p * (9 * t ^ 2 + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

/-- The real moment estimate for independent, centered, bounded tests. -/
lemma sum_exp_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (9 * t ^ 2) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => sum_exp_centered ht (h0 p h) fun r _ => hb p h r)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, modulus, Nat.cast_prod]

/-- A two-sided exponential moment. -/
def twoSided (t x : ℝ) := exp (t*x) + exp (-t*x)

lemma twoSided_nonneg (t x : ℝ) : 0 ≤ twoSided t x :=
  (add_nonneg) (Real.exp_pos _).le (Real.exp_pos _).le

lemma exp_abs_le (t x : ℝ) : exp (t * |x|) ≤ twoSided t x := by
  unfold twoSided
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma exp_half_norm_le (ht : 0 ≤ t) (w : ℂ) :
    exp (t / 2 * ‖w‖) ≤ twoSided t w.re + twoSided t w.im := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rcases le_total |w.re| |w.im| with h|h
  · apply le_trans _ (le_add_of_nonneg_left (twoSided_nonneg t w.re))
    apply le_trans _ (exp_abs_le t w.im)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · apply le_trans _ (le_add_of_nonneg_right (twoSided_nonneg t w.im))
    apply le_trans _ (exp_abs_le t w.re)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht

lemma sum_twoSided_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := sum_exp_le hp (show |-t| ≤ 1 / 3 by rwa [abs_neg]) f hr h0 hb
  rw [neg_sq] at hn
  linarith only [hn, sum_exp_le hp ht f hr h0 hb]

lemma sum_exp_norm_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t / 2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  have hta : |t| ≤ 1 / 3 := by rwa [abs_of_nonneg ht]
  have hre := sum_twoSided_le hp hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
  have him := sum_twoSided_le hp hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Maximum over the test dictionary. -/
def maximum (x : D → ℂ) := univ.sup' univ_nonempty (fun d => ‖x d‖)

lemma norm_le_maximum (x : D → ℂ) (d : D) : ‖x d‖ ≤ maximum x :=
  Finset.le_sup' (fun i => ‖x i‖) (mem_univ d)

lemma maximum_nonneg (x : D → ℂ) : 0 ≤ maximum x := by
  obtain ⟨d⟩ := ‹Nonempty D›
  exact (norm_nonneg _).trans (norm_le_maximum x d)

lemma exp_maximum_le (t : ℝ) (x : D → ℂ) :
    exp (t * maximum x) ≤ ∑ d, exp (t * ‖x d‖) := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  rw [maximum, he]
  exact single_le_sum (f := fun i => exp (t * ‖x i‖)) (fun _ _ => (Real.exp_pos _).le) hd

lemma maximum_div_nat (x : D → ℂ) (m : ℕ) :
    maximum (fun d => x d / (m : ℂ)) = maximum x / m := by
  obtain ⟨d, _, hd⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  have hd' : maximum x = ‖x d‖ := hd
  obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d / (m : ℂ)‖)
  apply le_antisymm
  · rw [maximum, he, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_maximum x e) (Nat.cast_nonneg _)
  · have hh := norm_le_maximum (fun i => x i / (m : ℂ)) d
    rw [norm_div, Complex.norm_natCast] at hh
    rwa [hd']

lemma sum_le_of_exp_sum_le {n : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : ∑ z ∈ range n, exp (f z) ≤ n * exp a) :
    ∑ z ∈ range n, f z ≤ n * a := by
  have he : (∑ z ∈ range n, (f z - a + 1)) ≤ n := by
    calc
      _ ≤ ∑ z ∈ range n, exp (f z - a) := sum_le_sum fun z _ => Real.add_one_le_exp _
      _ = (∑ z ∈ range n, exp (f z)) / exp a := by simp only [Real.exp_sub, sum_div]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr h
  rw [sum_add_distrib, sum_sub_distrib] at he
  simp only [sum_const, card_range, nsmul_eq_mul] at he
  linarith

/-- An explicit bound at fixed prime set and dictionary size. -/
def price (m d : ℕ) (t : ℝ) := 18 * t + 2 * (log (4 * (d : ℝ)) / m) / t

/-- Complete-period maximal inequality with arbitrary centered single-prime terms. -/
theorem max_bound (hp : ∀ p ∈ S, Nat.Prime p) (hs : S.Nonempty)
    (ht : 0 < t) (ht' : t ≤ 1 / 3)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S),
      maximum (fun d => (∑ p ∈ S, f d p z) / (S.card : ℂ))) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE :
      (∑ z ∈ range (modulus S), exp (t / 2 * maximum (X z))) ≤
        (modulus S : ℝ) * exp (log (4 * Fintype.card D) + S.card * (9 * t ^ 2)) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t / 2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      sum_exp_norm_le hp ht.le ht' (f d) (hr d) (h0 d) (hb d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (fun d => X z d / (S.card : ℂ))) /
    (modulus S : ℝ) ≤ _
  simp_rw [maximum_div_nat]
  rw [← sum_div, price]
  field_simp
  linarith only [h]

end Chowla.Erase
end
end

-- Chowla.Erase.Prime
/-! # Removing a divisibility condition

For each possible array evaluate the discrepancy between the weighted
and unweighted prime averages, sliding over the positions of one word.
The complete-period estimate is uniform over all entries of the dictionary.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Erase

/-- Prime divisor weight at the integer `z`. -/
def mark (p z : ℕ) : ℝ := if p ∣ z then (p : ℝ) else 0

lemma mark_nonneg (p z : ℕ) : 0 ≤ mark p z := by
  unfold mark
  split <;> positivity

lemma mark_mod (p z v : ℕ) : mark p (z % p + v) = mark p (z + v) := by
  simp only [mark, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- Exactly one residue is hit. -/
lemma sum_mark {p : ℕ} (hp : 0 < p) (v : ℕ) :
    ∑ z ∈ range p, mark p (z + v) = p := by
  let r := (p - v % p) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hd : p ∣ r + v := by
    rw [Nat.dvd_iff_mod_eq_zero, show r = (p - v % p) % p from rfl,
      Nat.mod_add_mod, ← Nat.add_mod_mod (p - v % p) v p,
      Nat.sub_add_cancel (Nat.mod_lt v hp).le, Nat.mod_self]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · simp [mark, hd]
  · intro z hz hne
    have hnd : ¬ p ∣ z + v := by
      intro hh
      have he : z + v ≡ r + v [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact hne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) he).eq_of_lt_of_lt
        (mem_range.mp hz) hr)
    simp [mark, hnd]

lemma sum_mark_comm {p : ℕ} (hp : 0 < p) (z : ℕ) :
    ∑ v ∈ range p, mark p (z + v) = p := by
  simpa only [Nat.add_comm z] using sum_mark hp z

/-- The contribution of one prime and a single row. -/
def row (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ v ∈ range P, ((mark p (z + v) : ℂ) - 1) * a v) / (P : ℂ)

lemma row_mod (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) :
    row P p a (z % p) = row P p a z := by simp only [row, mark_mod]

lemma row_sum (P : ℕ) {p : ℕ} (hp : 0 < p) (a : ℕ → ℂ) :
    ∑ z ∈ range p, row P p a z = 0 := by
  unfold row
  rw [← sum_div, sum_comm]
  suffices h : ∀ v : ℕ, (∑ z ∈ range p, ((mark p (z + v) : ℂ) - 1) * a v) = 0 by
    simp only [h, sum_const_zero, zero_div]
  intro v
  rw [← sum_mul, sum_sub_distrib, ← Complex.ofReal_sum, sum_mark hp]
  simp

lemma norm_row_le {P p : ℕ} (hP : 0 < P) (hl : P ≤ p) (hu : p ≤ 2 * P)
    {a : ℕ → ℂ} (ha : ∀ v ∈ range P, ‖a v‖ ≤ 1) (z : ℕ) :
    ‖row P p a z‖ ≤ 3 := by
  have hp : 0 < p := hP.trans_le hl
  have hpos : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [row, norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  have hh : (∑ v ∈ range P, mark p (z + v)) ≤ (p : ℝ) := by
    rw [← sum_mark_comm hp z]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => mark_nonneg _ _
  calc
    _ ≤ ∑ v ∈ range P, ‖((mark p (z+v) : ℂ) - 1) * a v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ v ∈ range P, (mark p (z+v) + 1) := by
      refine sum_le_sum fun v hv => ?_
      rw [norm_mul]
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (ha v hv))
      apply le_trans (norm_sub_le _ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mark_nonneg _ _), norm_one]
    _ ≤ _ := by
      have hu' : (p : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hu
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith

variable {D : Type*} [Fintype D] [Nonempty D] {S : Finset ℕ} {P : ℕ}

/-- A deterministic dictionary, with rows indexed by primes and columns by positions. -/
def Bounded (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : Prop :=
  ∀ d p, p ∈ S → ∀ v ∈ range P, ‖A d p v‖ ≤ 1

/-- The difference of the two normalized pairings. -/
def discrepancy (P : ℕ) (S : Finset ℕ) (A : ℕ → ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ p ∈ S, row P p (A p) z) / (S.card : ℂ)

/-- The largest absolute discrepancy after `z` has been revealed. -/
def worst (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) (z : ℕ) : ℝ :=
  maximum fun d => discrepancy P S (A d) z

lemma norm_discrepancy_le (A : D → ℕ → ℕ → ℂ) (d : D) (z : ℕ) :
    ‖discrepancy P S (A d) z‖ ≤ worst P S A z :=
  norm_le_maximum (fun i => discrepancy P S (A i) z) d

lemma worst_nonneg (A : D → ℕ → ℕ → ℂ) (z : ℕ) :
    0 ≤ worst P S A z := maximum_nonneg _

/-- The exact complete-period form of the prime deletion bound. -/
theorem period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), worst P S A z) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  max_bound hp hs ht ht' (fun d p => row P p (A d p))
    (fun d p _ z => row_mod P p (A d p) z)
    (fun d p h => row_sum P (hp p h).pos (A d p))
    (fun d p h => norm_row_le hP (hb p h).1 (hb p h).2 (hA d p h))

lemma discrepancy_eq_sub (A : ℕ → ℕ → ℂ) (z : ℕ) :
    discrepancy P S A z =
      (∑ p ∈ S, (∑ v ∈ range P, (mark p (z+v) : ℂ) * A p v) / (P : ℂ)) /
        (S.card : ℂ) -
      (∑ p ∈ S, (∑ v ∈ range P, A p v) / (P : ℂ)) / (S.card : ℂ) := by
  simp only [discrepancy, row, sub_mul, one_mul, sum_sub_distrib, sub_div]

lemma discrepancy_periodic (A : ℕ → ℕ → ℂ) :
    Function.Periodic (discrepancy P S A) (modulus S) := by
  intro z
  unfold discrepancy
  refine congrArg (fun w : ℂ => w / (S.card : ℂ)) (sum_congr rfl fun p hp => ?_)
  rw [← row_mod P p (A p) (z + modulus S), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_modulus hp), Nat.add_zero, Nat.mod_mod, row_mod]

lemma worst_periodic (A : D → ℕ → ℕ → ℂ) :
    Function.Periodic (worst P S A) (modulus S) := by
  intro z
  exact congrArg maximum (funext fun d => discrepancy_periodic (P := P) (S := S) (A d) z)

/-- Exact bound for a test selected separately at each residue. -/
theorem adaptive_period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), ‖discrepancy P S (A (which z)) z‖) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  (div_le_div_of_nonneg_right (sum_le_sum (fun z _ => norm_discrepancy_le A (which z) z))
    (Nat.cast_nonneg _)).trans (period_bound hP hp hs hb hA ht ht')

end Chowla.Erase
end
end

-- Chowla.Erase.Ordinary
/-! # Ordinary means of maximal prime discrepancies

Use exact periodicity of the maximum, even when the chosen dictionary entry
is allowed to change with the starting position. The complete period is held
fixed as the ordinary cutoff goes to infinity.
-/

noncomputable section
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {Q : ℕ} {f : ℕ → ℝ}

/-- One complete period, beginning at zero. -/
def periodMean (Q : ℕ) (f : ℕ → ℝ) : ℝ := (∑ z ∈ range Q, f z) / (Q : ℝ)

lemma period_sum_shift (h : Function.Periodic f Q) :
    ∑ z ∈ range Q, f (z+1) = ∑ z ∈ range Q, f z := by
  have he := sum_range_succ' f Q
  rw [sum_range_succ, show f Q = f 0 by simpa using h 0] at he
  exact (add_right_cancel he).symm

/-- The discrepancy of an initial segment from its expected sum is itself periodic. -/
lemma centered_periodic (hQ : 0 < Q) (h : Function.Periodic f Q) :
    Function.Periodic
      (fun N : ℕ => (∑ z ∈ range N, f (z+1)) - N * periodMean Q f) Q := by
  intro N
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hf : ∀ i, f (Q + i + 1) = f (i + 1) := fun i =>
    (congrArg f (show Q + i + 1 = i + 1 + Q by omega)).trans (h (i+1))
  dsimp only
  rw [Nat.add_comm N Q, sum_range_add, period_sum_shift h, Nat.cast_add, periodMean]
  simp_rw [hf]
  field_simp
  ring

lemma prefix_error (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n)
    {N : ℕ} (hN : 0 < N) :
    |mean N f - periodMean Q f| ≤ (∑ z ∈ range Q, f z) / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := N % Q
  have hr : r ≤ Q := (Nat.mod_lt N hQ).le
  have he :
      mean N f - periodMean Q f =
        ((∑ z ∈ range r, f (z+1)) - r * periodMean Q f) / (N : ℝ) := by
    have he' := (centered_periodic hQ h).map_mod_nat N
    unfold mean
    rw [he']
    field_simp
  rw [he, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have hmean : 0 ≤ periodMean Q f :=
    div_nonneg (sum_nonneg fun _ _ => hf _) hq.le
  have hsum : (∑ z ∈ range r, f (z+1)) ≤ ∑ z ∈ range Q, f z := by
    rw [← period_sum_shift h]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => hf _
  have hrm : (r : ℝ) * periodMean Q f ≤ ∑ z ∈ range Q, f z := by
    refine (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ Q by exact_mod_cast hr) hmean).trans ?_
    rw [periodMean, mul_div_cancel₀ _ hq.ne']
  have h₁ := sum_nonneg (s := range r) (fun i _ => hf (i+1))
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hmean
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_periodic_mean (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n) :
    Tendsto (fun N => mean N f) atTop (𝓝 (periodMean Q f)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (∑ z ∈ range Q, f z)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with N hN hE
  rw [Real.dist_eq]
  exact (prefix_error hQ h hf hN).trans_lt hE

variable {D : Type*} [Fintype D] [Nonempty D] {P : ℕ} {S : Finset ℕ}

/-- Limiting error over a full period. -/
def cost (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : ℝ :=
  periodMean (modulus S) (worst P S A)

lemma cost_nonneg (A : D → ℕ → ℕ → ℂ) : 0 ≤ cost P S A :=
  div_nonneg (sum_nonneg fun z _ => worst_nonneg A z) (Nat.cast_nonneg _)

/-- Holding the prime set and dictionary fixed, the maximum averaged over
`n = 1, …, X` converges to its complete-period value. -/
theorem tendsto_worst (hp : ∀ p ∈ S, Nat.Prime p) (A : D → ℕ → ℕ → ℂ) :
    Tendsto (fun X => mean X (worst P S A)) atTop (𝓝 (cost P S A)) :=
  tendsto_periodic_mean (modulus_pos hp) (worst_periodic A) (worst_nonneg A)

/-- A finite cutoff bound for the maximum over all tests. -/
theorem ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (worst P S A) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  have hh := (le_abs_self _).trans
    (prefix_error (modulus_pos hp) (worst_periodic (P := P) A) (worst_nonneg A) hX)
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  calc
    _ ≤ (1 + (modulus S : ℝ) / X) * periodMean (modulus S) (worst P S A) := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, show (modulus S : ℝ) *
        periodMean (modulus S) (worst P S A) = ∑ z ∈ range (modulus S), worst P S A z by
          rw [periodMean, mul_div_cancel₀ _ hq.ne']]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (period_bound hP hp hs hb hA ht ht') (by positivity)

/-- A finite cutoff bound for arbitrary, possibly nonperiodic choices. -/
theorem adaptive_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (A (which n)) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  apply le_trans _ (ordinary_bound hP hp hs hb hA ht ht' hX)
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => norm_discrepancy_le A (which (i+1)) (i+1)) (Nat.cast_nonneg _)

end Chowla.Erase
end
end

-- Chowla.Erase.Limit
/-! # Limits for prime deletion

The period estimate becomes small when the log of the number of arrays
is little-o of the number of primes. No growth assumption on the product
of the primes relative to the band index is needed in the iterated limit.
-/

noncomputable section
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {ι : Type*} {l : Filter ι}
variable {P : ι → ℕ} {S : ι → Finset ℕ}
variable {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

/-- A fixed parameter can be used at every sufficiently late band. -/
lemma price_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/3 ∧
      ∀ᶠ i in l, price (S i).card (Fintype.card (D i)) t < ε := by
  have h4 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hm
  have hR : Tendsto
      (fun i => Real.log (4 * Fintype.card (D i)) / (S i).card) l (𝓝 0) := by
    refine (show Tendsto (fun i => Real.log 4 / (S i).card +
      Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0) from
        by simpa using h4.add hd).congr' ?_
    filter_upwards with i
    have hD : 0 < (Fintype.card (D i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.log_mul (by norm_num) hD.ne', add_div]
  let t := min (ε / 40) (1/3)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t, ht, min_le_right _ _, ?_⟩
  have hT : Tendsto (fun i => price (S i).card (Fintype.card (D i)) t) l
      (𝓝 (18 * t)) := by
    simpa only [price, mul_zero, zero_div, add_zero] using
      (tendsto_const_nhds (x := 18 * t)).add ((hR.const_mul 2).div_const t)
  exact hT.eventually (gt_mem_nhds (by linarith [show t ≤ ε/40 from min_le_left _ _]))

/-- Main complete-period limit for a growing dictionary, uniform in its entries. -/
theorem cost_tendsto (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {A : ∀ i, D i → ℕ → ℕ → ℂ} (hA : ∀ᶠ i in l, Bounded (P i) (S i) (A i)) :
    Tendsto (fun i => cost (P i) (S i) (A i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd he
  filter_upwards [hP, hp, hb, hA, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hAi hui hmi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg _)]
  exact (period_bound hPi hpi (card_pos.mp hmi) hbi hAi ht ht').trans_lt hui

/-- First let the ordinary cutoff tend to infinity, then let the band grow.
The dictionary itself can be chosen after both parameters have been fixed. -/
theorem ordinary_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop,
      ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
        mean X (worst (P i) (S i) A) < ε := by
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd hε
  filter_upwards [hP, hp, hb, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hui hmi
  let c := price (S i).card (Fintype.card (D i)) t
  have hT : Tendsto (fun X : ℕ => (1 + (modulus (S i) : ℝ) / X) * c) atTop (𝓝 c) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (modulus (S i) : ℝ))).mul_const c
  filter_upwards [eventually_gt_atTop 0, hT.eventually (gt_mem_nhds hui)] with X hX hU
  exact fun _ hA => (ordinary_bound hPi hpi (card_pos.mp hmi) hbi hA ht ht' hX).trans_lt hU

end Chowla.Erase
end
end

-- Chowla.Erase.Approximation
/-! # Approximate dictionaries

The test need only lie within a specified sup norm distance of an entry.
Only the primes of the given band and the positions of the word are used.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Erase

variable {P : ℕ} {S : Finset ℕ}

/-- Worst-case deterministic bound for one array. -/
lemma norm_discrepancy_three (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : ℕ → ℕ → ℂ} (hA : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v‖ ≤ 1) (z : ℕ) :
    ‖discrepancy P S A z‖ ≤ 3 := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [discrepancy, norm_div, Complex.norm_natCast, div_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun p hp => norm_row_le hP
    (hb p hp).1 (hb p hp).2 (hA p hp) z) ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma discrepancy_diff_div (A B : ℕ → ℕ → ℂ) (c : ℂ) (z : ℕ) :
    discrepancy P S (fun p v => (A p v - B p v) / c) z =
      (discrepancy P S A z - discrepancy P S B z) / c := by
  have hr (p : ℕ) :
      row P p (fun v => (A p v - B p v) / c) z = (row P p (A p) z - row P p (B p) z) / c := by
    simp only [row, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib]
    rw [div_right_comm, sub_div]
  simp only [discrepancy, hr, ← sum_div, sum_sub_distrib]
  rw [div_right_comm, sub_div]

lemma norm_discrepancy_sub_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v - B p v‖ ≤ δ) (z : ℕ) :
    ‖discrepancy P S A z - discrepancy P S B z‖ ≤ 3 * δ := by
  have h' : ∀ p ∈ S, ∀ v ∈ range P, ‖(A p v - B p v) / (δ : ℂ)‖ ≤ 1 := by
    intro p hp v hv
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
    exact h p hp v hv
  have hh := norm_discrepancy_three hP hs hb
    (A := fun p v => (A p v - B p v) / (δ : ℂ)) h' z
  rwa [discrepancy_diff_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ, div_le_iff₀ hδ] at hh

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Supremum norm approximation on the relevant entries. -/
def Approximates (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ)
    (B : ℕ → ℕ → ℂ) (δ : ℝ) : Prop :=
  ∃ d, ∀ p ∈ S, ∀ v ∈ range P, ‖B p v - A d p v‖ ≤ δ

/-- Pointwise estimate independent of how the test and its approximant were chosen. -/
theorem norm_le_worst_add (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : Approximates P S A B δ) (z : ℕ) :
    ‖discrepancy P S B z‖ ≤ worst P S A z + 3 * δ := by
  obtain ⟨d,hd⟩ := h
  have hh := norm_discrepancy_sub_le hP hs hb hδ (A := B) (B := A d) hd z
  have hw := norm_discrepancy_le (P := P) (S := S) A d z
  exact le_trans (norm_le_norm_sub_add _ (discrepancy P S (A d) z)) (by linarith only [hh,hw])

theorem approx_mean_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤ mean X (worst P S A) + 3 * δ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ ≤ (∑ i ∈ range X, (worst P S A (i+1) + 3 * δ)) / (X : ℝ) :=
      div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => norm_le_worst_add hP hs hb hδ (h (i+1)) (i+1)) hx.le
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hx.ne']
      rfl

/-- Ordinary estimate with both the finite-cutoff and approximation costs. -/
theorem approx_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3)
    {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t + 3 * δ :=
  (approx_mean_le hP hs hb hδ h hX).trans
    (add_le_add_left (ordinary_bound hP hp hs hb hA ht ht' hX) _)

/-- This form allows the family of dictionaries to be chosen at the fixed
precision ε/6 before sending the band and cutoff parameters to infinity. -/
theorem approx_ordinary_small {ι : Type*} {l : Filter ι} {P : ι → ℕ} {S : ι → Finset ℕ}
    {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (nhds 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop, ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
      ∀ B : ℕ → ℕ → ℕ → ℂ, (∀ n, Approximates (P i) (S i) A (B n) (ε/6)) →
        mean X (fun n => ‖discrepancy (P i) (S i) (B n) n‖) < ε := by
  have he := ordinary_small hm hd hP hp hb (half_pos hε)
  filter_upwards [he, hP, hb, hm.eventually (eventually_gt_atTop 0)] with i hi hPi hbi hmi
  filter_upwards [hi, eventually_gt_atTop 0] with X hU hX
  intro A hA B hB
  have hh := approx_mean_le hPi (card_pos.mp hmi) hbi
    (show 0 < ε/6 by positivity) hB hX
  linarith only [hh,hU A hA]

end Chowla.Erase
end
end

-- Chowla.Law.Band
/-! # Prime bands and sliding words -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators

def primes (P : ℕ) : Finset ℕ := (Ico P (2*P)).filter Nat.Prime

theorem mem_primes {p P : ℕ} : p ∈ primes P ↔ (P ≤ p ∧ p < 2*P) ∧ p.Prime := by
  simp [primes]

theorem bdd_expect {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) : Bdd fun X n => 𝔼 a ∈ s, F a X n := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  exact (bdd_sum s F h).mul (bdd_const _)

theorem I_expect (u : Cut) (b : ℕ) {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) :
    I u b (fun X n => 𝔼 a ∈ s, F a X n) = 𝔼 a ∈ s, I u b (F a) := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  rw [I_mul_const _ _ (bdd_sum s F h), I_sum u b s F h]

def markMean (P : ℕ) : Obs :=
  fun _ n => 𝔼 p ∈ primes P, Erase.mark p n

def recoveryCost (u : Cut) (P : ℕ) (f C : Obs) : ℝ :=
  𝔼 p ∈ primes P, I u 2 (fun X n => |f X n - C X (p*n)|)

def Slides (P : ℕ) (C : Obs) (D : Finset (Fin P → ℝ)) : Prop :=
  ∀ X n, (fun i : Fin P => C X (n+i.val)) ∈ D

def word (P : ℕ) (C : Obs) (X n : ℕ) (i : Fin P) : ℝ :=
  C X (n+i.val)

def step (s : Finset ℕ) (C : Obs) (p v : ℕ) : Obs :=
  fun X n => ∏ h ∈ s, C X (n+v+p*h)

def factor (P p : ℕ) : Obs := fun X n => if n ≤ p*X then (P:ℝ) / p else 0

def unmarked (P : ℕ) (s : Finset ℕ) (C : Obs) : Obs :=
  fun X n => 𝔼 p ∈ primes P, 𝔼 v ∈ range P, factor P p X n * step s C p v X n

def marked (P : ℕ) (s : Finset ℕ) (C : Obs) : Obs :=
  fun X n => 𝔼 p ∈ primes P, 𝔼 v ∈ range P,
    Erase.mark p (n+v) * (factor P p X n * step s C p v X n)

variable {P p : ℕ} {C : Obs}

theorem UnitBound.step (hC : UnitBound C) (s : Finset ℕ) (p v : ℕ) :
    UnitBound (Law.step s C p v) := by
  intro X n
  simp only [Law.step, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hC _ _)

theorem unit_factor (hp : p ∈ primes P) : UnitBound (factor P p) := by
  obtain ⟨⟨h,_⟩, h'⟩ := mem_primes.mp hp
  intro X n
  unfold factor
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)
  simp

theorem UnitBound.mul {f g : Obs} (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound fun X n => f X n * g X n := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

theorem bdd_mark (p v : ℕ) : Bdd (fun _ n => Erase.mark p (n+v)) := by
  refine ⟨p, fun X n => ?_⟩
  simp only [Erase.mark]
  split <;> simp

theorem reads_markMean (P : ℕ) : Reads ∅ (markMean P) := by
  unfold markMean
  simp only [expect_eq_sum_div_card]
  have h : Reads ∅ (fun _ n => ∑ p ∈ primes P, Erase.mark p n) := by
    apply Reads.sum (primes P) (F := fun p _ n => Erase.mark p n)
    intro p hp
    exact (Reads.const _).restrictDvd (mem_primes.mp hp).2.pos
  exact h.map (· / ((primes P).card : ℝ))

theorem markMean_nonneg (P X n : ℕ) : 0 ≤ markMean P X n :=
  expect_nonneg fun _ _ => Erase.mark_nonneg _ _

theorem markMean_bound (P X n : ℕ) : |markMean P X n| ≤ 2 * (P:ℝ) := by
  rw [abs_of_nonneg (markMean_nonneg P X n)]
  by_cases h : (primes P).Nonempty
  · refine (expect_le_expect (s := primes P) (f := fun p => Erase.mark p n)
      (g := fun _ => 2 * (P:ℝ)) ?_).trans_eq (expect_const h _)
    intro p hp
    have hp' := (mem_primes.mp hp).1.2.le
    unfold Erase.mark
    split
    · exact_mod_cast hp'
    positivity
  simp [markMean, not_nonempty_iff_eq_empty.mp h]

theorem bdd_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    Bdd (unmarked P s C) :=
  bdd_expect _ _ fun p hp => bdd_expect _ _ fun v _ =>
    ((unit_factor hp).mul (hC.step s p v)).bdd

theorem bdd_marked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    Bdd (marked P s C) :=
  bdd_expect _ _ fun p hp => bdd_expect _ _ fun v _ =>
    (bdd_mark p v).mul ((unit_factor hp).mul (hC.step s p v)).bdd

end Chowla.Law
end
end

-- Chowla.Law.RecoverMean
/-! # Recovery of a signed prediction on the upper scale

For each prime in the band, extend the nonnegative integral up to twice
that prime and pass to the quotient grid. Covariance of the prediction
then leaves the recovery error on the lower scale. Translation invariance
gives the same estimate for a sliding average.
-/

noncomputable section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Law

variable {u : Cut} {P p : ℕ} {f C : Obs} {t : ℝ}

private theorem Fit.recover_quotient (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u 2 (fun X n => |C X (p*n) + f X (p*n)|) ≤
      I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t := by
  obtain ⟨⟨_, hu⟩, hp'⟩ := mem_primes.mp hp
  have hF := hf.bound.bdd.comp (p * ·)
  have hG := (bdd_const (L p)).mul hf.bound.bdd
  have hC' := hC.bdd.comp (p * ·)
  have he : I u 2 (fun X n => |f X (p*n) - L p * f X n|) ≤ 3*t := by
    have hsq := I_dist_sq_le u 2 hF hG
    have hcov := hf.covariance (b := 2) hp'.pos (by omega)
    rw [Nat.cast_ofNat] at hsq
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hsq, hcov, sq_nonneg t]
  have ha := (hf.bound.bdd.sub hC').abs
  have hb := (hF.sub hG).abs
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← I_add u 2 ha hb]
  apply I_mono u 2 (hC'.add hF).abs (ha.add hb)
  intro X n
  rw [L_prime hp', neg_one_mul, sub_neg_eq_add, abs_sub_comm]
  calc
    _ = |(C X (p*n) - f X n) + (f X (p*n) + f X n)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _

/-- Bounding the mark mass by twice the band origin gives a uniform
coefficient for the lower-scale recovery and covariance errors. -/
theorem Fit.recover_prime (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hC : UnitBound C) (hp : p ∈ primes P) :
    I u (2*P) (fun X n => Erase.mark p n * |C X n + f X n|) ≤
      (2*P : ℝ) * (I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t) := by
  obtain ⟨⟨hl, hu⟩, hp'⟩ := mem_primes.mp hp
  have hA := (hC.bdd.add hf.bound.bdd).abs
  have hB : Bdd (fun _ n => Erase.mark p n) := bdd_mark p 0
  refine (I_prefix u (show 2*P ≤ p*2 by omega) (hB.mul hA)
    (fun X n => mul_nonneg (Erase.mark_nonneg _ _) (abs_nonneg _))).trans ?_
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [I_dilate u 2 (fun X n => (p : ℝ) * |C X n + f X n|) hp'.pos,
    I_const_mul u 2 _ (hA.comp (p * ·))]
  exact mul_le_mul (by exact_mod_cast hu.le) (hf.recover_quotient ht hC hp)
    (I_nonneg u 2 (hA.comp (p * ·)) (fun _ _ => abs_nonneg _)) (by positivity)

/-- Weighted upper-scale recovery, including the empty prime band. -/
theorem Fit.recoverMean (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => markMean P X n * |C X n + f X n|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  let A (p : ℕ) : Obs := fun X n => Erase.mark p n * |C X n + f X n|
  have hA : ∀ p ∈ primes P, Bdd (A p) :=
    fun p _ => (bdd_mark p 0).mul (hC.bdd.add hf.bound.bdd).abs
  simp only [markMean, expect_mul]
  rw [I_expect u (2*P) (primes P) A hA]
  calc
    _ ≤ 𝔼 p ∈ primes P, (2*P : ℝ) * (I u 2 (fun X n => |f X n - C X (p*n)|) + 3*t) :=
      expect_le_expect (fun p hp => hf.recover_prime ht hC hp)
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (mul_pos zero_lt_two (Nat.cast_pos.mpr hP)).le
      refine add_le_add le_rfl ?_
      by_cases h : (primes P).Nonempty
      · rw [expect_const h]
      simp only [not_nonempty_iff_eq_empty.mp h, expect_empty]
      positivity

private theorem I_average_shift_eq {α : Type*} (u : Cut) (b : ℕ) {g : Obs}
    (hg : Bdd g) (s : Finset α) (hs : s.Nonempty) (v : α → ℕ) :
    I u b (fun X n => 𝔼 i ∈ s, g X (n + v i)) = I u b g := by
  rw [I_expect u b s (fun i X n => g X (n + v i)) (fun i _ => hg.comp (· + v i))]
  simp only [I_shift u b hg, expect_const hs]

/-- Sliding the marked error over a word of length P costs nothing. -/
theorem Fit.recoverMean_shift (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => 𝔼 v ∈ range P,
      markMean P X (n+v) * |C X (n+v) + f X (n+v)|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (range P) ⟨0, mem_range.mpr hP⟩ (fun i => i)]
  exact hf.recoverMean ht hP hC

/-- The same sliding estimate with finite word coordinates. -/
theorem Fit.recoverMean_fin (hf : Fit u (4*P) f (t^2)) (ht : 0 < t)
    (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (fun X n => 𝔼 v : Fin P,
      markMean P X (n+v.val) * |C X (n+v.val) + f X (n+v.val)|) ≤
      (2*P : ℝ) * (recoveryCost u P f C + 3*t) := by
  have h := (reads_markMean P).bdd.mul (hC.bdd.add hf.bound.bdd).abs
  rw [I_average_shift_eq u _ h (univ : Finset (Fin P)) ⟨⟨0,hP⟩, mem_univ _⟩ Fin.val]
  exact hf.recoverMean ht hP hC

end Chowla.Law
end
end

-- Chowla.Law.Progression
/-! # Dilation to a common prime progression -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators
variable {u : Cut} {P p : ℕ} {f C : Obs}

/-- Telescoping on the unit cube. -/
theorem prod_dist_le {α : Type*} (s : Finset α) (x y : α → ℝ)
    (hx : ∀ a, |x a| ≤ 1) (hy : ∀ a, |y a| ≤ 1) :
    |(∏ a ∈ s, x a) - (∏ a ∈ s, y a)| ≤ ∑ a ∈ s, |x a - y a| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    apply (abs_sub_le _ (y a * ∏ i ∈ s, x i) _).trans
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul (y a), abs_prod]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun i _ => hx i)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy a)).trans ih)

/-- Each letter costs the same mean error, even though the dilating prime
is shared by all the letters. -/
theorem product_cost (u : Cut) (s : Finset ℕ) (p : ℕ) (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n+h)) -
      I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h)))| ≤
        s.card * I u 2 (fun X n => |f X n - C X (p*n)|) := by
  let F : Obs := fun X n => |f X n - C X (p*n)|
  have hF : Bdd F := (hf.bdd.sub (hC.bdd.comp (p*·))).abs
  have hd : UnitBound (fun X n => C X (p*n)) := fun X _ => hC X _
  have h₁ := (hf.prod_shifts s).bdd
  have h₂ := (hd.prod_shifts s).bdd
  rw [← I_sub _ _ h₁ h₂]
  apply (abs_I_le _ _ (h₁.sub h₂)).trans
  let G := fun (h : ℕ) (X n : ℕ) => F X (n+h)
  have hG : ∀ h ∈ s, Bdd (G h) := fun h _ => hF.comp (· + h)
  apply (I_mono _ _ (h₁.sub h₂).abs (bdd_sum s G hG)
    (fun X n => prod_dist_le s _ _ (fun i => hf X (n+i)) (fun i => hC X (p*(n+i))))).trans
  rw [I_sum u 1 s G hG, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i _
  rw [show G i = (fun X n => F X (n+i)) from rfl, I_shift _ _ hF i]
  exact I_prefix _ (by decide : 1 ≤ 2) hF fun _ _ => abs_nonneg _

theorem marked_letter (u : Cut) (s : Finset ℕ) (hp : p ∈ primes P)
    (hC : UnitBound C) (v : ℕ) :
    I u (2*P) (fun X n => Erase.mark p (n+v) * (factor P p X n * step s C p v X n)) =
      (P:ℝ) * I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h))) := by
  obtain ⟨⟨_, hp'⟩, hp₀⟩ := mem_primes.mp hp
  let F : Obs := fun X n => (if p ∣ n then (P:ℝ) else 0) * ∏ h ∈ s, C X (n+p*h)
  have hF : Bdd F := by
    have h₁ := (Reads.const (J := ∅) (P:ℝ)).restrictDvd hp₀.pos
    simpa only [Law.step, add_zero] using h₁.bdd.mul (hC.step s p 0).bdd
  calc
    _ = I u (2*P) (fun X n => if n ≤ p*X then F X (n+v) else 0) := by
      apply I_congr
      intro X n _ _
      have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp₀.ne_zero
      dsimp only [step, factor, Erase.mark, F]
      by_cases ha : n ≤ p*X <;> by_cases hb : p ∣ n+v <;> simp [ha, hb, ← mul_assoc, mul_div_cancel₀ _ hp0]
    _ = I u p (fun X n => F X (n+v)) := I_restrict u hp'.le _
    _ = I u p F := I_shift _ _ hF _
    _ = I u (p*1) (fun X n => if p ∣ n then (P:ℝ) * ∏ h ∈ s, C X (n+p*h) else 0) := by
      simp only [F, mul_one, ite_mul, zero_mul]
    _ = I u 1 (fun X n => (P:ℝ) * ∏ h ∈ s, C X (p*n+p*h)) :=
      I_dilate _ _ (fun X n => (P:ℝ) * ∏ h ∈ s, C X (n+p*h)) hp₀.pos
    _ = _ := by
      have hd : UnitBound (fun X n => C X (p*n)) := fun X _ => hC X _
      rw [← I_const_mul _ _ _ (hd.prod_shifts s).bdd]
      simp only [Nat.mul_add]

theorem marked_identity (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hC : UnitBound C) :
    I u (2*P) (marked P s C) =
      (P:ℝ) * 𝔼 p ∈ primes P, I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h))) := by
  let T (p v : ℕ) : Obs := fun X n =>
    Erase.mark p (n+v) * (factor P p X n * step s C p v X n)
  have hb : ∀ p ∈ primes P, ∀ v ∈ range P, Bdd (T p v) := fun p hp v _ =>
    (bdd_mark _ _).mul ((unit_factor hp).mul (hC.step s p v)).bdd
  unfold marked
  rw [I_expect _ _ _ (fun p X n => 𝔼 v ∈ range P, T p v X n)
    (fun p hp => bdd_expect _ _ (hb p hp)), mul_expect]
  apply expect_congr rfl
  intro p hp
  rw [I_expect _ _ _ _ (hb p hp)]
  simp only [T, marked_letter u s hp hC, expect_const (nonempty_range_iff.mpr hP.ne')]

theorem product_recovery (u : Cut) (s : Finset ℕ) (hP : 0 < P) (hne : (primes P).Nonempty)
    (hf : UnitBound f) (hC : UnitBound C) :
    |I u 1 (fun X n => ∏ h ∈ s, f X (n+h)) -
      I u (2*P) (marked P s C) / (P:ℝ)| ≤ s.card * recoveryCost u P f C := by
  rw [marked_identity u s hP hC, mul_div_cancel_left₀ _ (by positivity : (P:ℝ) ≠ 0)]
  let F := I u 1 (fun X n => ∏ h ∈ s, f X (n+h))
  let G (p : ℕ) := I u 1 (fun X n => ∏ h ∈ s, C X (p*(n+h)))
  have eq : F - (𝔼 p ∈ primes P, G p) = 𝔼 p ∈ primes P, (F - G p) := by
    rw [expect_sub_distrib, expect_const hne]
  rw [eq, recoveryCost, mul_expect]
  exact (abs_expect_le _ _).trans (expect_le_expect fun p _ => product_cost u s p hf hC)

end Chowla.Law
end
end

-- Chowla.Erase.Law
/-! # Prime deletion in an ordinary cutoff law

The entire dictionary may depend on the cutoff. At a given position the
selector may read all the residues before choosing the dictionary entry.
The cost comes from the cardinality bound and from the time mass.
-/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Chowla.Law

/-- The normalized discrepancy on a single real array. -/
def primeGap (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 p ∈ primes P, 𝔼 v ∈ range P, (Erase.mark p (n+v) - 1) * A p v

lemma primeGap_abs (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    |primeGap P A n| =
      ‖Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n‖ := by
  have he : (primeGap P A n : ℂ) =
      Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n := by
    simp only [primeGap, expect_eq_sum_div_card, Erase.discrepancy, Erase.row,
      card_range, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [← he, Complex.norm_real, Real.norm_eq_abs]

variable {P : ℕ} {D : Type*} {t : ℝ}

lemma primeGap_bound (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : ℕ → ℕ → ℝ} (hA : ∀ p ∈ primes P, ∀ v ∈ range P, |A p v| ≤ 1) (n : ℕ) :
    |primeGap P A n| ≤ 3 := by
  rw [primeGap_abs]
  apply Erase.norm_discrepancy_three hP hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
  intro p hp v hv
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hA p hp v hv

lemma bdd_primeGap (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : D → ℕ → ℕ → ℝ} (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) : Bdd (fun X n => primeGap P (A (pick X n)) n) :=
  ⟨3, fun X n => primeGap_bound hP hs (hA (pick X n)) n⟩

/-- Real prime deletion, uniform in a cutoff-dependent dictionary. -/
theorem I_abs_primeGap_family (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : ℕ → D → ℕ → ℕ → ℝ}
    (hA : ∀ X d, ∀ p ∈ primes P, ∀ v ∈ range P, |A X d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |primeGap P (A X (pick X n)) n|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t := by
  let : Nonempty D := ⟨pick 0 0⟩
  let f : Obs := fun X n => |primeGap P (A X (pick X n)) n|
  have hf : Bdd f := by
    refine ⟨3, fun X n => ?_⟩
    rw [abs_abs]
    exact primeGap_bound hP hs (hA _ _) n
  change I u b f ≤ _
  by_cases hb : b = 0
  · subst b
    rw [I_congr u 0 (g := fun _ _ => 0) (fun X n hn hx => by omega), I_zero]
    simp
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  let S := primes P
  let q := Erase.modulus S
  let c := Erase.price S.card (Fintype.card D) t
  have hmul : Tendsto (fun X => b*X) (u.U : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hb') tendsto_id).mono_left u.large
  have hq := (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).comp hmul
  have hT : Tendsto (fun X => (b : ℝ) * ((1 + (q : ℝ) / ((b*X : ℕ) : ℝ)) * c))
      (u.U : Filter ℕ) (𝓝 ((b : ℝ) * c)) := by
    simpa only [Function.comp_apply, add_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul_const c).const_mul (b : ℝ)
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) hT
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  let G (d : D) (p v : ℕ) : ℂ := A X d p v
  have hg : Erase.Bounded P S G := by
    intro d p hp v hv
    simp only [G, Complex.norm_real, Real.norm_eq_abs]
    exact hA X d p hp v hv
  have he : raw b f X = b * mean (b*X)
      (fun n => ‖Erase.discrepancy P S (G (pick X n)) n‖) := by
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb'
    simp only [raw, f, primeGap_abs, S, G, mean, Nat.cast_mul]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Erase.adaptive_ordinary_bound hP
    (fun p hp => (mem_primes.mp hp).2) hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
    hg (pick X) ht ht' (Nat.mul_pos hb' hX)) (Nat.cast_nonneg _)

/-- Real prime deletion for any selector, including selectors observing the full sample. -/
theorem I_abs_primeGap (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : D → ℕ → ℕ → ℝ}
    (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |𝔼 p ∈ primes P, 𝔼 v ∈ range P,
      (Erase.mark p (n+v) - 1) * A (pick X n) p v|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t :=
  I_abs_primeGap_family u b hP hs (A := fun _ => A) (fun _ => hA) pick ht ht'

end Chowla.Law
end
end

-- Chowla.Erase.Words
/-! # Removing the prime mark on products of sliding words

For a fixed shift set, all required positions lie in a bounded number
of consecutive blocks. The time cutoff for each prime is recovered from
a single integer threshold. Clipping makes unused dictionary entries harmless.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {s : Finset ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}

/-- Clipping has no effect on an actual unit-bounded observation. -/
lemma clip_eq_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [clip, min_eq_right hi, max_eq_right lo]

namespace SlideCode

lemma cutoff_exists (P X n : ℕ) : ∃ k, n ≤ k * X ∨ 2 * P ≤ k :=
  ⟨2*P, Or.inr le_rfl⟩

/-- Ceiling of the time, truncated at the upper end of the prime band.
The definition also applies for a zero cutoff. -/
def cutoff (P X n : ℕ) : Fin (2*P+2) :=
  ⟨Nat.find (cutoff_exists P X n), by
    have h := Nat.find_min' (cutoff_exists P X n)
      (show n ≤ 2 * P * X ∨ 2 * P ≤ 2 * P from Or.inr le_rfl)
    omega⟩

lemma cutoff_le {p : ℕ} (hp : p ∈ primes P) (X n : ℕ) :
    (cutoff P X n).val ≤ p ↔ n ≤ p * X := by
  change Nat.find (cutoff_exists P X n) ≤ p ↔ _
  constructor
  · intro h
    rcases Nat.find_spec (cutoff_exists P X n) with he | he
    · exact he.trans (Nat.mul_le_mul_right X h)
    · exact ((mem_primes.mp hp).1.2.not_ge (he.trans h)).elim
  · exact fun h => Nat.find_min' (cutoff_exists P X n) (Or.inl h)

/-- Blocks needed for all positions `v+p*h`. -/
abbrev Blocks (s : Finset ℕ) := Fin (2*s.sup id + 1)

abbrev Code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :=
  Fin (2*P+2) × (Blocks s → ↥D)

lemma card_code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :
    Fintype.card (Code s D) = (2*P+2) * D.card^(2*s.sup id + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

def choose (s : Finset ℕ) (hD : Slides P C D) (X n : ℕ) : Code s D :=
  (cutoff P X n, fun k => ⟨word P C X (n + k.val * P), hD X (n + k.val * P)⟩)

def letter (hP : 0 < P) (d : Code s D) (j : ℕ) : ℝ :=
  if h : j / P < 2 * s.sup id + 1 then
    clip ((d.2 ⟨j / P,h⟩).val ⟨j % P, Nat.mod_lt j hP⟩)
  else 0

lemma abs_letter (hP : 0 < P) (d : Code s D) (j : ℕ) :
    |letter hP d j| ≤ 1 := by
  unfold letter
  split
  · exact abs_clip _
  simp

lemma position_lt (hP : 0 < P) {p v h : ℕ} (hp : p ∈ primes P)
    (hv : v ∈ range P) (hh : h ∈ s) :
    (v + p*h) / P < 2 * s.sup id + 1 := by
  refine (Nat.div_lt_iff_lt_mul hP).mpr ?_
  have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le
    (show h ≤ s.sup id from le_sup (f := id) hh)
  have hv' := mem_range.mp hv
  rw [show (2 * s.sup id + 1)*P = P + 2*P*s.sup id by ring]
  omega

lemma letter_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n j : ℕ) (hj : j / P < 2 * s.sup id + 1) :
    letter hP (choose s hD X n) j = C X (n+j) := by
  unfold letter
  rw [dite_eq_left hj]
  change clip (C X (n + (j / P) * P + j % P)) = _
  rw [clip_eq_of_abs_le_one (hC _ _), Nat.add_assoc, Nat.mul_comm,
    Nat.add_comm (P * (j/P)), Nat.mod_add_div]

/-- Every prime reads the same blocks and the same time threshold. -/
def array (hP : 0 < P) (d : Code s D) (p v : ℕ) : ℝ :=
  (if d.1.val ≤ p then (P:ℝ) / p else 0) *
    ∏ h ∈ s, letter hP d (v+p*h)

lemma abs_array (hP : 0 < P) (d : Code s D) (p : ℕ) (hp : p ∈ primes P)
    (v : ℕ) (_hv : v ∈ range P) :
    |array hP d p v| ≤ 1 := by
  rw [array, abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_letter _ _ _))).trans ?_
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (mem_primes.mp hp).1.1) (Nat.cast_nonneg _)
  simp

lemma array_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) {p v : ℕ} (hp : p ∈ primes P) (hv : v ∈ range P) :
    array hP (choose s hD X n) p v = factor P p X n * step s C p v X n := by
  have ht : (choose s hD X n).1.val ≤ p ↔ n ≤ p*X := cutoff_le hp X n
  rw [array, if_congr ht rfl rfl, factor, step]
  apply congrArg (fun w : ℝ => (if n ≤ p * X then (P:ℝ) / p else 0) * w)
  refine prod_congr rfl fun h hh => ?_
  rw [letter_choose hP hC hD _ _ _ (position_lt hP hp hv hh), Nat.add_assoc]

lemma primeGap_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) :
    primeGap P (array hP (choose s hD X n)) n =
      marked P s C X n - unmarked P s C X n := by
  rw [primeGap, marked, unmarked, ← expect_sub_distrib]
  refine expect_congr rfl fun p hp => ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun v hv => ?_
  rw [array_choose hP hC hD X n hp hv, sub_mul, one_mul]

end SlideCode

/-- The unmarking estimate for a fixed finite pattern of sites. -/
theorem I_marked_sub_unmarked (u : Cut) (s : Finset ℕ) (hP : 0 < P)
    (hs : (primes P).Nonempty) (hC : UnitBound C) (hD : Slides P C D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    |I u (2*P) (marked P s C) - I u (2*P) (unmarked P s C)| ≤
      (2 * P : ℝ) * Erase.price (primes P).card
        ((2*P+2) * D.card^(2*s.sup id + 1)) t := by
  have h := I_abs_primeGap u (2*P) hP hs
    (A := SlideCode.array (s := s) (D := D) hP)
    (SlideCode.abs_array hP) (SlideCode.choose s hD) ht ht'
  change I u (2*P) (fun X n => |primeGap P
    (SlideCode.array hP (SlideCode.choose s hD X n)) n|) ≤ _ at h
  simp only [SlideCode.primeGap_choose hP hC hD, SlideCode.card_code,
    Nat.cast_mul, Nat.cast_ofNat] at h
  have h₁ := bdd_marked P s hC
  have h₂ := bdd_unmarked P s hC
  rw [← I_sub _ _ h₁ h₂]
  exact (abs_I_le u (2*P) (h₁.sub h₂)).trans h

end Chowla.Law
end
end

-- Chowla.Erase.Budget
/-! # Entropy budgets for prime deletion

The time threshold and the boundedly many concatenated words both fit
within the original tolerance when each word list has sufficiently small
logarithmic size compared with the number of primes.
-/

noncomputable section
noncomputable section
open Filter Finset
namespace Chowla.Law

private lemma price_bound {m d : ℕ} {t : ℝ} (ht : 0 < t) (hm : 0 < (m : ℝ))
    (h : Real.log (4 * (d : ℝ)) ≤ 2 * t^2 * m) :
    Erase.price m d t ≤ 22 * t := by
  have hdiv := (div_le_iff₀ hm).mpr h
  calc
    _ ≤ 18 * t + 2 * (2 * t^2) / t :=
      (add_le_add) le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv (by norm_num)) ht.le)
    _ = 22 * t := by field_simp; ring

private lemma eventually_cutoff_price {t : ℝ} (ht : 0 < t) :
    ∀ᶠ P : ℕ in atTop, ∀ m : ℕ, (P : ℝ) ≤ 8 * Real.log P * m →
      0 < (m : ℝ) ∧ Real.log (4 * ((2*P+2 : ℕ) : ℝ)) ≤ t^2 * m := by
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 2)).def
    (show 0 < t^2 / 16 by positivity)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hlog, hnat.eventually (eventually_ge_atTop (16 : ℝ))]
    with P hL hP
  intro m hm
  have hpos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  change ‖Real.log (P : ℝ) ^ 2‖ ≤ t^2 / 16 * ‖(P : ℝ)‖ at hL
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hL
  have hh : 2 * Real.log (P : ℝ) ≤ t^2 * m := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hL, mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  constructor
  · by_contra! hn
    linarith only [hh, hpos, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hn]
  · have hs : 4 * ((2 * P + 2 : ℕ) : ℝ) ≤ (P : ℝ)^2 := by
      push_cast
      nlinarith
    have hu := Real.log_le_log (by positivity) hs
    rw [Real.log_pow, Nat.cast_ofNat] at hu
    exact hu.trans hh

/-- Simultaneous price control for one word and the full product of shifted words. -/
theorem eventually_prices (s : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η t : ℝ, 0 < η ∧ 0 < t ∧ t ≤ 1/3 ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ 8 * Real.log P * (primes P).card → ∀ d : ℕ, 0 < d →
      Real.log d ≤ η*(primes P).card →
        Erase.price (primes P).card d t ≤ ε ∧
        Erase.price (primes P).card ((2*P+2) * d^(2*s.sup id + 1)) t ≤ ε := by
  let t := min (ε / 22) (1/3)
  let k := 2 * s.sup id + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have he : 22 * t ≤ ε := by linarith only [show t ≤ ε/22 from min_le_left _ _]
  refine ⟨t^2 / k, t, by positivity, ht, min_le_right _ _, ?_⟩
  filter_upwards [eventually_cutoff_price ht] with P hP
  intro hp d hd hsize
  obtain ⟨hm,hc⟩ := hP _ hp
  have hkd : (k : ℝ) * Real.log d ≤ t^2 * (primes P).card := by
    refine (mul_le_mul_of_nonneg_left hsize hk'.le).trans ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hk'.ne']
  have hu : Real.log (4 * (((2 * P + 2) * d^k : ℕ) : ℝ)) ≤
      2 * t^2 * (primes P).card := by
    rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith only [hc, hkd]
  have hsmall : d ≤ (2 * P + 2) * d^k := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ d by omega) (show 1 ≤ k by omega)
  have hl : Real.log (4 * (d : ℝ)) ≤ Real.log (4 * (((2*P+2) * d^k : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsmall) (by norm_num))
  exact ⟨(price_bound ht hm (hl.trans hu)).trans he, (price_bound ht hm hu).trans he⟩

end Chowla.Law
end
end

-- Chowla.Law.Jensen
/-! # Weighted finite Jensen transfer

The maximizing wave for a predicted word gives real supporting coefficients.
The difference-set hypothesis makes each coefficient available for testing
the prediction at its own site. Summing the resulting residual tests pays
once per site, independently of the number of candidate waves.
-/

noncomputable section

open Finset
noncomputable section
namespace Chowla.Law

variable {D : Type*} [Fintype D] [Nonempty D] {H : ℕ}
variable {u : Cut} {b : ℕ} {V f g : Obs} {C t : ℝ}

/-- A weighted word on the sites from zero through `H-1`. -/
def waveWord (V f : Obs) (X n : ℕ) (i : Fin H) : ℝ :=
  V X (n + i.val) * f X (n + i.val)

/-- The largest absolute weighted wave sum, without dividing by the length. -/
def waveMax (W : D → Fin H → ℂ) (V f : Obs) : Obs := fun X n =>
  ‖waveSum (W (waveIndex W (waveWord V f X n))) (waveWord V f X n)‖

theorem waveMax_nonneg (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    0 ≤ waveMax W V f X n :=
  norm_nonneg _

theorem norm_waveSum_le_waveMax (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (d : D) :
    ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ waveMax W V f X n :=
  norm_le_waveIndex W (waveWord V f X n) d

theorem waveMax_le_iff (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) (A : ℝ) :
    waveMax W V f X n ≤ A ↔
    ∀ d, ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ ≤ A :=
  ⟨fun h d => (norm_waveSum_le_waveMax W V f X n d).trans h,
    fun h => h (waveIndex W (waveWord V f X n))⟩

/-- Real supporting coefficients with the weight included. -/
def waveTest (W : D → Fin H → ℂ) (V f : Obs) (i : Fin H) : Obs := fun X n =>
  V X (n + i.val) * selectedWave W (waveWord V f X n) i

theorem abs_waveTest_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (i : Fin H) (X n : ℕ) :
    |waveTest W V f i X n| ≤ |V X (n + i.val)| := by
  rw [waveTest, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W (waveWord V f X n) i).trans (hW _ i))

private theorem waveTest_sum (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    ∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n =
    ∑ i : Fin H, waveWord V g X n i * selectedWave W (waveWord V f X n) i := by
  refine sum_congr rfl fun i _ => ?_
  rw [waveTest, mul_left_comm, ← mul_assoc]
  rfl

theorem waveMax_eq_sum (W : D → Fin H → ℂ) (V f : Obs) (X n : ℕ) :
    waveMax W V f X n = ∑ i : Fin H, f X (n + i.val) * waveTest W V f i X n := by
  rw [waveTest_sum, sum_mul_selectedWave_self]
  rfl

theorem abs_sum_waveTest_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    |∑ i : Fin H, g X (n + i.val) * waveTest W V f i X n| ≤ waveMax W V g X n := by
  rw [waveTest_sum]
  exact (abs_sum_mul_selectedWave_le W (waveWord V f X n) (waveWord V g X n)).trans
    (norm_waveSum_le_waveMax W V g X n _)

/-- A pointwise supporting inequality, with the optimizer chosen using `f` alone. -/
theorem waveMax_sub_le (W : D → Fin H → ℂ) (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, (f X (n + i.val) - g X (n + i.val)) * waveTest W V f i X n := by
  simp only [sub_mul, sum_sub_distrib]
  rw [waveMax_eq_sum W V f]
  exact sub_le_sub_left ((le_abs_self _).trans (abs_sum_waveTest_le W V f g X n)) _

theorem Bdd.waveTest (hV : Bdd V) (W : D → Fin H → ℂ) (f : Obs) (i : Fin H) :
    Bdd (waveTest W V f i) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun d => ‖W d i‖)).bddAbove
  exact (hV.comp (· + i.val)).mul (g := fun X n => selectedWave W (waveWord V f X n) i)
    ⟨C, fun X n => (abs_selectedWave_le W (waveWord V f X n) i).trans (hC ⟨_, rfl⟩)⟩

theorem Bdd.waveMax (hV : Bdd V) (hf : Bdd f) (W : D → Fin H → ℂ) :
    Bdd (waveMax W V f) := by
  rw [show Law.waveMax W V f =
    (fun X n => ∑ i : Fin H, f X (n + i.val) * Law.waveTest W V f i X n) from
      funext fun X => funext (waveMax_eq_sum W V f X)]
  exact bdd_sum univ (fun i X n => f X (n + i.val) * Law.waveTest W V f i X n)
    (fun i _ => (hf.comp (· + i.val)).mul (hV.waveTest W f i))

theorem waveMax_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f : Obs) (X n : ℕ) :
    waveMax W V f X n ≤ ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val)| := by
  rw [waveMax_eq_sum]
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

private theorem waveMax_sub_le_sum (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    waveMax W V f X n - waveMax W V g X n ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine (waveMax_sub_le W V f g X n).trans (sum_le_sum fun i _ => (le_abs_self _).trans ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_waveTest_le W hW V f i X n) (abs_nonneg _)

/-- Weighted ℓ¹ stability for finite wave maxima. -/
theorem abs_waveMax_sub_le (W : D → Fin H → ℂ) (hW : ∀ d i, ‖W d i‖ ≤ 1)
    (V f g : Obs) (X n : ℕ) :
    |waveMax W V f X n - waveMax W V g X n| ≤
      ∑ i : Fin H, |V X (n + i.val)| * |f X (n + i.val) - g X (n + i.val)| := by
  refine abs_le.mpr ⟨?_, waveMax_sub_le_sum W hW V f g X n⟩
  rw [neg_le, neg_sub]
  simpa only [abs_sub_comm (g X _) (f X _)] using waveMax_sub_le_sum W hW V g f X n

/-- Flipping every sign of a word preserves its maximum. -/
theorem waveMax_neg (W : D → Fin H → ℂ) (V f : Obs) :
    waveMax W V (fun X n => -f X n) = waveMax W V f := by
  funext X n
  have h (d : D) :
      ‖waveSum (W d) (fun i => V X (n + i.val) * -f X (n + i.val))‖ =
      ‖waveSum (W d) (fun i => V X (n + i.val) * f X (n + i.val))‖ := by
    simp only [waveSum, mul_neg, Complex.ofReal_neg, neg_mul, sum_neg_distrib, norm_neg]
  apply le_antisymm
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [h]
    exact norm_waveSum_le_waveMax W V f X n d
  · refine (waveMax_le_iff _ _ _ _ _ _).mpr fun d => ?_
    rw [← h]
    exact norm_waveSum_le_waveMax W V (fun X n => -f X n) X n d

/-- Stationarity reduces the integrated stability cost to one site. -/
theorem abs_I_waveMax_sub_le (u : Cut) (b : ℕ) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Bdd V) (hf : Bdd f) (hg : Bdd g) :
    |I u b (waveMax W V f) - I u b (waveMax W V g)| ≤
      H * I u b (fun X n => |V X n| * |f X n - g X n|) := by
  let A : Obs := fun X n => |V X n| * |f X n - g X n|
  let T : Fin H → Obs := fun i X n => A X (n + i.val)
  have hA : Bdd A := hV.abs.mul (hf.sub hg).abs
  have hT : ∀ i ∈ univ, Bdd (T i) := fun i _ => hA.comp (· + i.val)
  have hdiff := (hV.waveMax hf W).sub (hV.waveMax hg W)
  rw [← I_sub u b (hV.waveMax hf W) (hV.waveMax hg W)]
  refine (abs_I_le u b hdiff).trans ((I_mono u b hdiff.abs (bdd_sum univ T hT)
    (abs_waveMax_sub_le W hW V f g)).trans ?_)
  rw [I_sum u b univ T hT]
  simp only [T, I_shift u b hA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

/-- If the prediction omits all differences of sites, its supporting
coefficient at site `i` omits the sign queried at `i`. -/
theorem exterior_waveTest (W : D → Fin H → ℂ) (hV : Reads ∅ V)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f)
    (i : Fin H) : Exterior {↑i.val} (waveTest W V f i) := by
  have hshift (j : Fin H) : Exterior {(i.val : ℚ)} (fun X n => V X (n + j.val)) := by
    have hbase : Reads ∅ (fun X n => V X (n + j.val)) := by simpa using hV.shift j.val
    exact hbase.base
  have hword : ∀ j : Fin H, Exterior {↑i.val} (fun X n => waveWord V f X n j) :=
    fun j => (hshift j).mul (hE.shift_of_differences i.val (mem_range.mpr i.isLt)
      j.val (mem_range.mpr j.isLt))
  exact (hshift i).mul (Exterior.selected_wave_real hword W i)

/-- Transfer a weighted maximum to the signs. The residual cost is independent
of the number of waves. No positivity assumption on the weight is required. -/
theorem Fit.wave_jensen (hf : Fit u b f (t^2)) (ht : 0 < t) (W : D → Fin H → ℂ)
    (hW : ∀ d i, ‖W d i‖ ≤ 1) (hV : Reads ∅ V) (hC : ∀ X n, |V X n| ≤ C)
    (hE : Exterior (((range H) ×ˢ (range H)).image (fun p => (p.1 : ℚ) - p.2)) f) :
    I u b (waveMax W V f) ≤ I u b (waveMax W V (fun _ n => L n)) +
      H * (t^2 * (b * C^2) + t^2) / (2*t) := by
  let R : Fin H → Obs := fun i X n =>
    (f X (n + i.val) - L (n + i.val)) * waveTest W V f i X n
  have hR : ∀ i ∈ univ, Bdd (R i) := fun i _ =>
    ((hf.bound.bdd.comp (· + i.val)).sub (bdd_L.comp (· + i.val))).mul (hV.bdd.waveTest W f i)
  have htest (i : Fin H) : I u b (R i) ≤ (t^2 * (b * C^2) + t^2) / (2*t) := by
    have h := hf.test i.val (exterior_waveTest W hV hE i)
      (fun X n => (abs_waveTest_le W hW V f i X n).trans (hC X _)) ht
    have he : (fun X n => (L (n + i.val) - f X (n + i.val)) * waveTest W V f i X n) =
        (fun X n => (-1) * R i X n) := by
      funext X n
      simp only [R, neg_one_mul, ← neg_mul, neg_sub]
    rw [he, I_const_mul u b _ (hR i (mem_univ i)), neg_one_mul, abs_neg] at h
    exact (le_abs_self _).trans h
  rw [add_comm, ← sub_le_iff_le_add, ← I_sub u b (hV.bdd.waveMax hf.bound.bdd W)
    (hV.bdd.waveMax bdd_L W)]
  refine (I_mono u b ((hV.bdd.waveMax hf.bound.bdd W).sub (hV.bdd.waveMax bdd_L W))
    (bdd_sum univ R hR) (waveMax_sub_le W V f (fun _ n => L n))).trans ?_
  rw [I_sum u b univ R hR]
  refine (sum_le_card_nsmul univ (fun i => I u b (R i))
    ((t^2 * (b * C^2) + t^2) / (2*t)) (fun i _ => htest i)).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]

end Chowla.Law
end
end

-- Chowla.Law.Reduction
/-! # Two estimates for the ordinary law -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

open scoped BigOperators

/-- A common prediction on prime progressions with a small sliding dictionary.
All costs are evaluated after taking the ordinary limit. -/
def Recovery (u : Cut) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ P : ℕ, N ≤ P ∧
    ∃ (C : Obs) (D : Finset (Fin P → ℝ)) (g : Obs),
      UnitBound C ∧ Slides P C D ∧
      Real.log D.card ≤ η * (primes P).card ∧
      Fit u 2 g (η^2) ∧ recoveryCost u P g C ≤ η

/-- At a fixed tolerance the prime progression average is detected by
a family of waves with small marked Liouville pairing. -/
def Detection (u : Cut) (s : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i j, ‖W i j‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P^2 ∧
          ∀ X n, |unmarked P s C X n| ≤ ε + K/P * waveMax W (fun _ _ => 1) C X n

variable {u : Cut} {s : Finset ℕ} {P : ℕ} {f g C : Obs} {t η : ℝ}

theorem recovery_triangle (u : Cut) (P : ℕ)
    (hf : UnitBound f) (hg : UnitBound g) (hC : UnitBound C) :
    recoveryCost u P f C ≤ I u 2 (fun X n => |f X n - g X n|) + recoveryCost u P g C := by
  unfold recoveryCost
  by_cases hp : (primes P).Nonempty
  · rw [← expect_const hp (I _ _ _), ← expect_add_distrib]
    apply expect_le_expect
    intro p hp
    have h := hC.bdd.comp (p*·)
    rw [← I_add _ _ (hf.bdd.sub hg.bdd).abs (hg.bdd.sub h).abs]
    exact I_mono _ _ (hf.bdd.sub h).abs ((hf.bdd.sub hg.bdd).abs.add (hg.bdd.sub h).abs)
      fun X n => abs_sub_le _ _ _
  simp only [not_nonempty_iff_eq_empty.mp hp, expect_empty, add_zero]
  exact I_nonneg _ _ (hf.bdd.sub hg.bdd).abs fun X n => abs_nonneg _

def diffs (s : Finset ℕ) : Finset ℚ :=
  (s ×ˢ s).image (fun a => (a.1:ℚ) - a.2)

theorem refine_prediction (s : Finset ℕ) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hg : Fit u 2 g (η^2)) (hC : UnitBound C)
    (hc : recoveryCost u P g C ≤ η) :
    ∃ f : Obs, Fit u (4*P) f (t^2) ∧ Exterior (diffs s) f ∧
        Exterior (diffs (range P)) f ∧ recoveryCost u P f C ≤ 4*η := by
  obtain ⟨f,hf,hE⟩ := exists_fit_away u (4*P) (diffs s ∪ diffs (range P)) (pow_pos ht 2)
  refine ⟨f,hf,hE.mono subset_union_left,hE.mono subset_union_right,?_⟩
  have h := ((hf.restrict (show 2 ≤ 4*P by omega)).weaken
    (pow_le_pow_left₀ ht.le htη 2)).dist_le hg
    (by linarith : 0 ≤ 3*η) (by push_cast; nlinarith [sq_nonneg η])
  linarith only [recovery_triangle u P hf.bound hg.bound hC,h,hc]

theorem test_cost_le (P : ℕ) (hP : 0 < P) (ht : 0 < t)
    (h : t * (8*(P:ℝ)^3+1) ≤ η) :
    (P:ℝ) * (t^2 * ((↑(2*P:ℕ):ℝ) * (2 * (P:ℝ))^2) + t^2) / (2*t) ≤
    η * P^2 := by
  push_cast
  calc
    _ = ((P:ℝ) / 2) * (t * (8*(P:ℝ)^3+1)) := by field_simp; ring
    _ ≤ ((P:ℝ) / 2) * η := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ _ := by
      have hη := (show 0 < t * (8*(P:ℝ)^3+1) by positivity).trans_le h
      have hP' : (1:ℝ) ≤ P := by exact_mod_cast hP
      rw [mul_comm η]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hη.le

theorem Fit.wave_prediction {D : Type*} [Fintype D] [Nonempty D]
    (hf : Fit u (4*P) f (t^2)) (hP : 0 < P) (ht : 0 < t)
    (htη : t ≤ η) (hb : t * (8*(P:ℝ)^3+1) ≤ η)
    (hE : Exterior (diffs (range P)) f)
    (hC : UnitBound C) (hc : recoveryCost u P f C ≤ 4*η)
    (W : D → Fin P → ℂ) (hW : ∀ i j, ‖W i j‖ ≤ 1)
    (hw : I u (2*P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P^2) :
    I u (2*P) (waveMax W (markMean P) C) ≤ 16*η*P^2 := by
  have hj := (hf.restrict (show 2*P ≤ 4*P by omega)).wave_jensen ht W hW
    (reads_markMean P) (markMean_bound P) hE
  have h₀ : I u (2*P) (waveMax W (markMean P) f) ≤ 2*η*P^2 := by
    linarith only [hj, hw, test_cost_le P hP ht hb]
  have hn : Bdd (fun X n => -f X n) := by
    simpa only [neg_one_mul] using (bdd_const (-1)).mul hf.bound.bdd
  have hdiff := abs_I_waveMax_sub_le u (2*P) W hW (reads_markMean P).bdd hC.bdd hn
  simp only [waveMax_neg, abs_of_nonneg (markMean_nonneg P _ _), sub_neg_eq_add] at hdiff
  have h₁ := mul_le_mul_of_nonneg_left (hf.recoverMean ht hP hC) (Nat.cast_nonneg P : (0:ℝ) ≤ P)
  have h₂ := mul_le_mul_of_nonneg_left
    (show recoveryCost u P f C + 3*t ≤ 7*η by linarith only [hc, htη])
    (show 0 ≤ 2*(P:ℝ)^2 by positivity)
  linarith only [h₀, (le_abs_self _).trans hdiff, h₁, h₂]

end Chowla.Law
end
end
