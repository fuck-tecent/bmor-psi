import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C006Sieve
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C012Entropy
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C013Erase

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Entropy.ComplexAverage
/-! # Complex averages and the normalized block pairing -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Entropy.Row

section Average

variable {I J : Type*} [Fintype I] [Fintype J]
  {w u v : I → ℝ} {f g : I → ℂ} {A : ℝ}

/-- A finite complex integral with real weights. -/
def cav (w : I → ℝ) (f : I → ℂ) : ℂ := ∑ i, (w i : ℂ) * f i

lemma cav_congr (h : ∀ i, f i = g i) : cav w f = cav w g := congrArg (cav w) (funext h)

lemma cav_const (hw : ∑ i, w i = 1) (c : ℂ) : cav w (fun _ => c) = c := by
  rw [cav, ← sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one, one_mul]

lemma cav_ofReal (w f : I → ℝ) : cav w (fun i => (f i : ℂ)) = (avg w f : ℂ) := by
  simp only [avg, cav, Complex.ofReal_sum, Complex.ofReal_mul]

lemma cav_add (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i + g i) = cav w f + cav w g := by
  simp only [cav, mul_add, sum_add_distrib]

lemma cav_sub (w : I → ℝ) (f g : I → ℂ) : cav w (fun i => f i - g i) = cav w f - cav w g := by
  simp only [cav, mul_sub, sum_sub_distrib]

lemma cav_mul (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => f i * c) = cav w f * c := by
  simp only [cav, sum_mul, mul_assoc]

lemma mul_cav (w : I → ℝ) (f : I → ℂ) (c : ℂ) : cav w (fun i => c * f i) = c * cav w f := by
  unfold cav
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma conj_cav (w : I → ℝ) (f : I → ℂ) : conj (cav w f) = cav w (fun i => conj (f i)) := by
  simp only [cav, map_sum, map_mul, Complex.conj_ofReal]

lemma cav_swap (w : I → ℝ) (p : J → ℝ) (F : I → J → ℂ) :
    cav w (fun i => cav p (F i)) = cav p (fun j => cav w (fun i => F i j)) := by
  simp only [cav, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma cav_productLaw (w : I → ℝ) (p : J → ℝ) (F : I × J → ℂ) :
    cav (productLaw w p) F = cav w (fun i => cav p (fun j => F (i,j))) := by
  unfold cav
  rw [Fintype.sum_prod_type]
  simp only [productLaw, Complex.ofReal_mul, mul_assoc, mul_sum]

lemma cav_prob [DecidableEq J] {R : Type*} [DecidableEq R] {G : I → R} {A : I → J}
    {F : I → J → ℂ} (hw : ∀ i, 0 ≤ w i) (hF : ∀ i j, G i = G j → F i = F j) :
    cav w (fun i => cav (prob w G A i) (F i)) = cav w (fun i => F i (A i)) := by
  apply Complex.ext
  · simpa only [avg, cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).re) hw
        (fun i j h => by rw [hF i j h]))
  · simpa only [avg, cav, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using
      (avg_prob (G := G) (A := A) (F := fun i j => (F i j).im) hw
        (fun i j h => by rw [hF i j h]))

lemma norm_cav_le_avg (hw : ∀ i, 0 ≤ w i) (f : I → ℂ) :
    ‖cav w f‖ ≤ avg w (fun i => ‖f i‖) := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]

lemma norm_cav_le (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav w f‖ ≤ A := (norm_cav_le_avg hw f).trans (avg_le hw hw1 hf)

lemma norm_cav_change (u v : I → ℝ) (f : I → ℂ) :
    ‖cav u f - cav v f‖ ≤ ∑ i, |u i - v i| * ‖f i‖ := by
  unfold cav
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun i _ => by
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

lemma norm_cav_change_le (u v : I → ℝ) (hf : ∀ i, ‖f i‖ ≤ A) :
    ‖cav u f - cav v f‖ ≤ A * ∑ i, |u i - v i| := by
  refine (norm_cav_change u v f).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)

lemma norm_cav_change_weighted (u v : I → ℝ) {K : I → ℝ} (hf : ∀ i, ‖f i‖ ≤ A * K i) :
    ‖cav u f - cav v f‖ ≤ A * weightedDiff K u v := by
  refine (norm_cav_change u v f).trans ?_
  rw [weightedDiff, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, mul_comm (A * _)]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

end Average

section Block

variable {N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Uniform normalized complex pairing, linear in the first word. -/
def pair (f g : Fin N → ℂ) : ℂ := cav (uniformLaw _) fun x => f x * conj (g x)

/-- Squared normalized block norm. -/
def energy (f : Fin N → ℂ) : ℝ := avg (uniformLaw _) fun x => ‖f x‖ ^ 2

lemma pair_self (f : Fin N → ℂ) : pair f f = (energy f : ℂ) := by
  unfold pair energy
  rw [← cav_ofReal]
  exact cav_congr fun x => by rw [Complex.mul_conj', Complex.ofReal_pow]

lemma pair_sub (f g h : Fin N → ℂ) : pair (f - g) h = pair f h - pair g h := by
  simp only [pair, Pi.sub_apply, sub_mul, cav_sub]

lemma pair_cav_left (w : I → ℝ) (F : I → Fin N → ℂ) (g : Fin N → ℂ) :
    pair (fun x => cav w (fun i => F i x)) g = cav w (fun i => pair (F i) g) := by
  unfold pair
  simp_rw [← cav_mul]
  rw [cav_swap]

lemma pair_cav_right (f : Fin N → ℂ) (w : I → ℝ) (G : I → Fin N → ℂ) :
    pair f (fun x => cav w (fun i => G i x)) = cav w (fun i => pair f (G i)) := by
  unfold pair
  simp_rw [conj_cav, ← mul_cav]
  rw [cav_swap]

lemma pair_productLaw (w : I → ℝ) (p : J → ℝ) (F : I → Fin N → ℂ) (G : J → Fin N → ℂ) :
    cav (productLaw w p) (fun z => pair (F z.1) (G z.2)) =
      pair (fun x => cav w (fun i => F i x)) (fun x => cav p (fun j => G j x)) := by
  rw [cav_productLaw, pair_cav_left]
  exact cav_congr fun i => (pair_cav_right (F i) p G).symm

lemma norm_pair_le (f g : Fin N → ℂ) :
    ‖pair f g‖ ≤ avg (uniformLaw _) (fun x => ‖f x‖ * ‖g x‖) := by
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans_eq ?_
  exact avg_congr fun i => by rw [norm_mul, Complex.norm_conj]

lemma norm_pair_le_mul (hN : 0 < N) {f g : Fin N → ℂ} {A B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ B) : ‖pair f g‖ ≤ A * B := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine (norm_pair_le _ _).trans (avg_le uniformLaw_nonneg (sum_uniformLaw _) fun x => ?_)
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

end Block
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.RowTest
/-! # Pairing row mixtures against a test chosen after conditioning -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Mixture formed from the observed messages. -/
def observed (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => V i (F.Y i x) n

/-- Conditional auxiliary mean of one row. -/
def meanRow (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (i : I) (x : Ω) (n : Fin N) : ℂ :=
  cav (F.aux G i x) fun y => V i y n

/-- Mixture of the auxiliary means. -/
def predicted (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => F.meanRow G V i x n

omit [Fintype I] [DecidableEq I] in
lemma aux_eq_of_eq (F : Model Ω I M B) {x y : Ω} (h : G x = G y) (i : I) :
    F.aux G i x = F.aux G i y := by
  unfold aux law
  rw [prob_eq_of_eq (p := F.p) (A := F.Y i) h]

namespace Hyp

section Finite

variable [Fintype S] [DecidableEq S]

lemma test_identity (h : F.Hyp) (G : Ω → R) (Z : Ω → S) (i : I) (f : M i × S → ℂ) :
    cav F.p (fun x => f (F.Y i x, Z x) - cav (F.aux G i x) (fun y => f (y, Z x))) =
      cav F.p (fun x => cav (prob F.p G (joint (F.Y i) Z) x) f -
        cav (productLaw (F.aux G i x) (prob F.p G Z x)) f) := by
  let g := fun x z => cav (F.aux G i x) (fun y => f (y,z))
  have hg : ∀ x y, G x = G y → g x = g y := by
    intro x y hxy
    unfold g
    rw [F.aux_eq_of_eq hxy]
  rw [cav_sub, cav_sub, cav_prob (F := fun _ => f) h.hp (fun _ _ _ => rfl)]
  apply congrArg (fun c => cav F.p (fun x => f (F.Y i x, Z x)) - c)
  refine (cav_prob (A := Z) h.hp hg).symm.trans ?_
  exact cav_congr fun x => by
    rw [cav_productLaw, cav_swap]

/-- Comparison of a row and a bounded test, integrated over all rows. -/
lemma test_change (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D)
    (f : ∀ i, M i × S → ℂ) (hE : 0 ≤ E) (hf : ∀ i z, ‖f i z‖ ≤ E) :
    ‖cav F.w (fun i => cav F.p (fun x => f i (F.Y i x, Z x) -
      cav (F.aux G i x) (fun y => f i (y, Z x))))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.testCost_le hG hZ) hE)
  rw [testCost, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  rw [h.test_identity, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  exact norm_cav_change_le _ _ (hf i)

end Finite

/-- Only the observed values of a test word enter its entropy. Its ambient
complex alphabet may be infinite. -/
theorem block_test (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) {Z : Ω → Fin N → ℂ} (hZ : ent F.p G Z ≤ F.D)
    (hE : 0 ≤ E) (hV : ∀ i y x, ‖pair (V i y) (Z x)‖ ≤ E) :
    ‖cav F.p (fun x => pair (F.observed V x - F.predicted G V x) (Z x))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  let Z' := Set.rangeFactorization Z
  have hZ' : ent F.p G Z' ≤ F.D := by
    rw [ent_congr_letter (A := Z') (B := Z) (fun x y => by simp [Z'])]
    exact hZ
  let f := fun i (z : M i × Set.range Z) => pair (V i z.1) z.2.val
  have hf : ∀ i z, ‖f i z‖ ≤ E := by
    intro i z
    obtain ⟨x, hx⟩ := z.2.property
    unfold f
    rw [← hx]
    exact hV i z.1 x
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.test_change hG hZ' f hE hf)
  rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [pair_sub, cav_sub]
  congr 1
  · exact pair_cav_left F.w (fun i => V i (F.Y i x)) (Z x)
  · exact (pair_cav_left F.w (fun i => F.meanRow G V i x) (Z x)).trans
      (cav_congr fun i => pair_cav_left (F.aux G i x) (V i) (Z x))

end Hyp
end Chowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.RowEnergy
/-! # Recovering the energy of the conditional mean from distinct rows -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Pair test supported on distinct indices. -/
def distinctPair (V : ∀ i, M i → Fin N → ℂ) (i j : I) (z : M i × M j) : ℂ :=
  if i = j then 0 else pair (V i z.1) (V j z.2)

/-- The actual off-diagonal sum of the expected pairings. -/
def offDiag (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    distinctPair V i j (F.Y i x, F.Y j x)

/-- The corresponding off-diagonal sum in the auxiliary experiment. -/
def auxOffDiag (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x)

omit [Fintype I] in
lemma independent_pair (F : Model Ω I M B) (G : Ω → R)
    (V : ∀ i, M i → Fin N → ℂ) (i j : I) (x : Ω) :
    cav (F.independent G i j x) (distinctPair V i j) =
      if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x) := by
  by_cases hij : i = j
  · simp [distinctPair, hij, cav]
  unfold distinctPair
  simp only [ite_eq_right hij]
  exact pair_productLaw (F.aux G i x) (F.aux G j x) (V i) (V j)

omit [DecidableEq I] in
lemma full_energy (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) :
    (avg F.p (fun x => energy (F.predicted G V x)) : ℂ) =
      cav F.w (fun j => cav F.w (fun i => cav F.p (fun x =>
        pair (F.meanRow G V i x) (F.meanRow G V j x)))) := by
  rw [← cav_ofReal]
  simp_rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [← pair_self]
  refine (pair_cav_right (F.predicted G V x) F.w (fun j => F.meanRow G V j x)).trans ?_
  exact cav_congr fun j => pair_cav_left F.w (fun i => F.meanRow G V i x) (F.meanRow G V j x)

namespace Hyp

lemma pair_change (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z) :
    ‖F.offDiag V - F.auxOffDiag G V‖ ≤ E * (pairFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pairCost_le hG) hE)
  rw [offDiag, auxOffDiag, pairCost, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  have hact :
      cav F.p (fun x => distinctPair V i j (F.Y i x, F.Y j x)) =
      cav F.p (fun x => cav (F.actual G i j x) (distinctPair V i j)) :=
    (cav_prob (G := G) (A := joint (F.Y i) (F.Y j)) (F := fun _ => distinctPair V i j)
      h.hp (fun _ _ _ => rfl)).symm
  rw [hact, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  rw [← independent_pair F G V i j x]
  exact norm_cav_change_weighted _ _ (hV i j)

lemma diagonal_gap (h : F.Hyp) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.auxOffDiag G V‖ ≤
      (F.C / F.m) * E := by
  rw [full_energy, auxOffDiag, ← cav_sub]
  refine norm_cav_le h.hw h.hw1 fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg h.hw _).trans ?_
  refine le_trans (b := avg F.w (fun i => if i = j then E else 0)) ?_ ?_
  · refine avg_mono h.hw fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, cav_const h.hp1, sub_zero]
      exact norm_cav_le h.hp h.hp1 (hV j)
    · simp [hij]
  · simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (h.hwC j) hE

/-- Comparison of block energy with actual distinct-row pairings, including
the cost of restoring the diagonal of the conditional means. -/
theorem block_energy (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z)
    (hd : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.offDiag V‖ ≤
      E * ((pairFactor F.C + F.C) * Real.sqrt F.ε) := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hi : F.m⁻¹ ≤ Real.sqrt F.ε := (inv_le_rowError h.hm h.hA h.hD h.hχ).trans hε
  have h₁ := h.pair_change hG V hE hV
  rw [norm_sub_rev] at h₁
  rw [← sub_add_sub_cancel _ (F.auxOffDiag G V) (F.offDiag V)]
  refine (norm_add_le _ _).trans ((add_le_add (h.diagonal_gap G V hE hd) h₁).trans ?_)
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi h.hC) hE]

end Hyp
end Chowla.Entropy.Row.Model
end
end

-- Chowla.Entropy.RowResponse
/-! # Prime-row responses and conditional words -/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Response

variable {M M' : Type*} {N q r : ℕ} {K T : ℝ}
  {b : M → Fin q} {a : M → ℕ → ℂ} {b' : M' → Fin r} {a' : M' → ℕ → ℂ}

/-- Row contribution, including the divisibility multiplier. -/
def response (b : M → Fin q) (a : M → ℕ → ℂ) (y : M) (x : Fin N) : ℂ :=
  (spike (b y) x : ℂ) * a y (x.val / q)

lemma norm_response_le (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) (x : Fin N) :
    ‖response b a y x‖ ≤ spike (b y) x * K := by
  rw [response, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (ha _ _) (spike_nonneg ..)

lemma response_test_le (hN : 0 < N) (hq : q ≤ 2 * N) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) {Z : Fin N → ℂ} (hZ : ∀ x, ‖Z x‖ ≤ T) :
    ‖pair (response b a y) Z‖ ≤ 3 * (K * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw _) (fun x : Fin N => spike (b y) x * (K * T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul (norm_response_le ha y x) (hZ x) (norm_nonneg _)
      (mul_nonneg (spike_nonneg ..) hK)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hq _) (mul_nonneg hK hT)

lemma response_pair_le (ha : ∀ y k, ‖a y k‖ ≤ K) (ha' : ∀ y k, ‖a' y k‖ ≤ K)
    (y : M) (z : M') :
    ‖pair (N := N) (response b a y) (response b' a' z)‖ ≤ K ^ 2 * overlap N (b y) (b' z) := by
  refine (norm_pair_le _ _).trans ?_
  rw [overlap, ← mul_avg]
  refine avg_mono uniformLaw_nonneg fun x => ?_
  have h := norm_response_le (b := b) ha y x
  refine (mul_le_mul h (norm_response_le (b := b') ha' z x)
    (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq ?_
  ring

end Response

section Kernel

variable {M : Type*} [Fintype M] [DecidableEq M]
  {N q : ℕ} {K : ℝ} {u : M → ℝ} {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}

lemma aux_spike (hq : 0 < q) (hd : ∀ t, b (d t) = t) (u : M → ℝ) (x : Fin N) :
    avg (replaceLaw u b d (uniformLaw _)) (fun y => spike (b y) x) = 1 := by
  rw [avg_replaceLaw hd _ _ (fun t => spike t x)]
  exact uniform_spike hq x

lemma aux_response_le (hq : 0 < q) (hd : ∀ t, b (d t) = t)
    (hu : ∀ y, 0 ≤ u y) (ha : ∀ y k, ‖a y k‖ ≤ K) (x : Fin N) :
    ‖cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x)‖ ≤ K := by
  have h := replaceLaw_nonneg (b := b) (d := d) hu uniformLaw_nonneg
  refine ((norm_cav_le_avg h _).trans (avg_mono h (fun y => norm_response_le ha y x))).trans_eq ?_
  rw [avg_mul, aux_spike hq hd, one_mul]

/-- Conditional mean on the requested residue, with the zero word on a
null residue. Here `u` is the conditional distribution of the message. -/
lemma aux_response_eq (hq : 0 < q) (u : M → ℝ)
    (ha₀ : ∀ t k, a (d t) k = 0) (x : Fin N) :
    cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x) =
      cav u (fun y => if (b y).val = x.val % q then a y (x.val / q) else 0) /
        (atom u b ⟨x.val % q, Nat.mod_lt _ hq⟩ : ℂ) := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  change _ = _ / (atom u b t : ℂ)
  rw [div_eq_mul_inv, ← cav_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (b y).val = x.val % q
  · have ht : b y = t := Fin.ext hy
    dsimp only
    rw [response, spike, ite_eq_left hy.symm, ite_eq_left hy]
    unfold replaceLaw fiberDensity
    rw [ht]
    by_cases hm : atom u b t = 0
    · by_cases hy' : y = d t
      · simp [hm, hy', ha₀]
      simp [hm, hy']
    rw [ite_eq_right hm, uniformLaw, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv]
    have hq'' : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'
    field_simp
  · simp [response, spike, hy, Ne.symm hy]

end Kernel

section Conditional

variable {Ω R M : Type*} [Fintype Ω] [DecidableEq R] {N q : ℕ}

/-- Weights for the fibre of the common label intersected with a residue event. -/
def conditionalWeights (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (x : Ω) (n : Fin N) (y : Ω) :
    ℝ := if G y = G x ∧ (b y).val = n.val % q then p y else 0

/-- Conditional word on the requested residue. Division by zero gives zero. -/
def conditionalWord (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (a : Ω → ℕ → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav (conditionalWeights p G b x n) (fun y => a y (n.val / q)) /
    ((∑ y, conditionalWeights p G b x n y : ℝ) : ℂ)

variable [Fintype M] [DecidableEq M]

lemma cav_prob_eq_div (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (f : M → ℂ) :
    cav (prob p G Y x) f =
      cav (fun y => if G y = G x then p y else 0) (fun y => f (Y y)) / (mass p G x : ℂ) := by
  simp only [cav, prob, cond, fiber, sum_filter, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : G y = G x
  · simp [hy, mul_ite, apply_ite Complex.ofReal, ite_mul]
    ring
  simp [hy]

/-- The computed conditional row is the auxiliary mean on every fibre,
including null fibres and null residue events. -/
lemma aux_response_conditional {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (G : Ω → R) (Y : Ω → M) {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}
    (hq : 0 < q) (ha₀ : ∀ t k, a (d t) k = 0) (x : Ω) (n : Fin N) :
    cav (replaceLaw (prob p G Y x) b d (uniformLaw _)) (fun y => response b a y n) =
      conditionalWord p G (b ∘ Y) (a ∘ Y) x n := by
  let w := conditionalWeights p G (b ∘ Y) x n
  let t : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
  have hden : prob p G (b ∘ Y) x t = (∑ y, w y) / mass p G x := by
    unfold prob cond
    congr 1
    rw [fiber, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> simp [hy, w, conditionalWeights, Fin.ext_iff, t]
  have hnum : cav (fun y => if G y = G x then p y else 0)
      (fun y => if (b (Y y)).val = n.val % q then a (Y y) (n.val / q) else 0) =
      cav w (fun y => a (Y y) (n.val / q)) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
      simp [hy, ht, w, conditionalWeights]
  rw [aux_response_eq hq _ ha₀, atom_prob, hden, cav_prob_eq_div, hnum, Complex.ofReal_div]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with hx | hx
  · have hw : ∑ y, w y = 0 := by
      refine le_antisymm (le_trans ?_ hx.ge) (sum_nonneg fun y _ => ite_nonneg (hp y) le_rfl)
      rw [mass, fiber, sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
        simp [w, conditionalWeights, hy, ht, hp y]
    change _ = cav w (fun y => a (Y y) (n.val / q)) / ((∑ y, w y : ℝ) : ℂ)
    simp [hw]
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rfl

end Conditional
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.RowFamily
/-! # Finite prime-row experiments

The sample space carries arbitrary real nonnegative probabilities. The
residue moduli can be any pairwise coprime integers at most twice the scale.
Word entries use natural number indices. A finite word can be extended by
zero outside its indexing interval. Only indices of the form `n / q i`
for `n < N` are read in the block calculations.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy.Row

/-- Prime rows on a block, with weight, entropy and word bounds. -/
structure Family (Ω I : Type*) where
  N : ℕ
  P : ℕ
  q : I → ℕ
  p : Ω → ℝ
  w : I → ℝ
  b : ∀ i, Ω → Fin (q i)
  a : I → Ω → ℕ → ℂ
  K : ℝ
  D : ℝ
  W : ℝ
  χ : ℝ

namespace Family

variable {Ω I R : Type*} (F : Family Ω I)

/-- The single-row word in the actual experiment. -/
def row (i : I) (x : Ω) (n : Fin F.N) : ℂ := response (F.b i) (F.a i) x n

/-- The observed alphabet plus a zero-word message for each residue. -/
abbrev Msg (i : I) := Set.range (joint (F.b i) (F.a i)) ⊕ Fin (F.q i)

/-- Encoding of the residue and the entire word. -/
def message (i : I) (x : Ω) : F.Msg i :=
  Sum.inl (Set.rangeFactorization (joint (F.b i) (F.a i)) x)

/-- Read the residue, including for the fallback word. -/
def read (i : I) : F.Msg i → Fin (F.q i) := Sum.elim (fun z => z.val.1) id

/-- Read the word, with zeros on the extra messages. -/
def word (i : I) : F.Msg i → ℕ → ℂ := Sum.elim (fun z => z.val.2) (fun _ _ => 0)

/-- Row including the divisibility multiplier, as a function of the message. -/
def value (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (F.word i)

/-- Divisibility multiplier, as a function of the message. -/
def mark (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (fun _ _ => 1)

variable [Fintype I]

/-- Error parameter with the number of rows and the actual overlap cap. -/
def ε : ℝ := rowError (Fintype.card I) (overlapCap F.N F.P) F.D F.χ

/-- Mixture of rows. -/
def B (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.row i x n

/-- Mixture of normalized divisibility indicators, viewed as a complex word. -/
def ν (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => (spike (F.b i x) n : ℂ)

variable [Fintype Ω] [DecidableEq R]

/-- Row evaluated by conditional expectation, zero on null events. -/
def CRow (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) : ℂ :=
  conditionalWord F.p G (F.b i) (F.a i) x n

/-- Mixture of the conditional rows. -/
def C (G : Ω → R) (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.CRow G i x n

variable [DecidableEq I]

/-- Off-diagonal term in the row-pair identity. -/
def off : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.row i x) (F.row j x)

/-- The finite-message model of this experiment. -/
def model : Model Ω I F.Msg (fun i => Fin (F.q i)) where
  p := F.p
  w := F.w
  Y := F.message
  b := F.read
  d := fun _ => Sum.inr
  L := rowOverlap F.N F.q
  m := Fintype.card I
  A := overlapCap F.N F.P
  D := F.D
  χ := F.χ
  C := F.W

/-- Input assumptions. Only the upper half of the residue density bound is used. -/
structure Hyp : Prop where
  geo : Geometry F.N F.P F.q
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwW : ∀ i, F.w i ≤ F.W / Fintype.card I
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hW : 0 ≤ F.W
  hK : 0 ≤ F.K
  he : F.ε ≤ 1
  ha : ∀ i x k, ‖F.a i x k‖ ≤ F.K
  hY : ∀ i, entropy F.p (joint (F.b i) (F.a i)) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.b i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, Fin (F.q i))

omit [Fintype Ω] in
lemma observed_values : F.model.observed F.value = F.B := rfl

omit [Fintype Ω] in
lemma observed_marks : F.model.observed F.mark = F.ν := by
  funext x n
  refine cav_congr fun i => ?_
  change response (F.read i) (fun _ _ => 1) (F.message i x) n = (spike (F.b i x) n : ℂ)
  rw [response, mul_one]
  rfl

lemma offDiag_eq : F.model.offDiag F.value = F.off := rfl

variable {F}

namespace Hyp

lemma model_hyp (h : F.Hyp) : F.model.Hyp := by
  have hI : Nonempty I := by
    by_contra! h₀
    have h₁ := h.hw1
    simp [sum_of_isEmpty] at h₁
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨h.hp, h.hp1, h.hw, h.hw1, h.hwW, hm, one_le_overlapCap .., h.hD, h.hχ,
    h.hW, h.he, ?_, h.hc, (fun _ _ => rfl), rowOverlap_diag F.N F.q, rowOverlap_symm F.N F.q,
    rowOverlap_nonneg F.N F.q, h.geo.bound, h.geo.mean⟩
  intro i
  refine le_trans (le_of_eq ?_) (h.hY i)
  apply entropy_congr
  intro x y
  change F.message i x = F.message i y ↔ _
  simp [message]

lemma word_bound (h : F.Hyp) (i : I) (y : F.Msg i) (k : ℕ) : ‖F.word i y k‖ ≤ F.K := by
  cases y with
  | inl z =>
    obtain ⟨x, hx⟩ := z.property
    change ‖z.val.2 k‖ ≤ _
    rw [← hx]
    exact h.ha i x k
  | inr _ => simpa [word] using h.hK

lemma conditional_values (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    F.model.meanRow G F.value i x = F.CRow G i x := by
  funext n
  exact aux_response_conditional h.hp G (F.message i) (b := F.read i) (d := Sum.inr)
    (a := F.word i) (h.geo.hq i) (fun _ _ => rfl) x n

lemma predicted_values (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.value = F.C G := by
  funext x n
  exact cav_congr fun i => congrFun (h.conditional_values G i x) n

lemma conditional_bound (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) :
    ‖F.CRow G i x n‖ ≤ F.K := by
  rw [← h.conditional_values]
  exact aux_response_le (h.geo.hq i) (b := F.read i) (d := Sum.inr)
    (fun _ => rfl) (prob_nonneg (A := F.message i) (G := G) h.hp x) (h.word_bound i) n

lemma predicted_marks (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.mark = fun _ _ => 1 := by
  funext x n
  refine (cav_congr (g := fun _ => 1) fun i => ?_).trans (cav_const h.hw1 _)
  change cav (replaceLaw (prob F.p G (F.message i) x) (F.read i) Sum.inr (uniformLaw _))
    (fun y => response (F.read i) (fun _ _ => 1) y n) = 1
  simp only [response, mul_one, cav_ofReal]
  rw [aux_spike (h.geo.hq i) (fun _ => rfl), Complex.ofReal_one]

lemma distinct_bound (h : F.Hyp) (i j : I) (z : F.Msg i × F.Msg j) :
    ‖Model.distinctPair F.value i j z‖ ≤ F.K ^ 2 * F.model.K i j z := by
  change ‖if i = j then (0 : ℂ) else pair (F.value i z.1) (F.value j z.2)‖ ≤
    F.K ^ 2 * rowOverlap F.N F.q i j (F.read i z.1) (F.read j z.2)
  by_cases hij : i = j
  · simp [rowOverlap, hij]
  simp only [rowOverlap, ite_eq_right hij]
  exact response_pair_le (b := F.read i) (b' := F.read j) (h.word_bound i)
    (h.word_bound j) z.1 z.2

end Hyp
end Family
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.PrimeRows
/-! # Conditioning a family of prime rows (Appendix A.4)

`Family.Hyp.exists_conditioned` gives the three simultaneous estimates of
the row lemma for a common finite partition. The error in the off-diagonal
comparison is bounded by a constant times the square root of the error
parameter. `Family.Conditioned.energy_quarter` gives the stated fourth-root
bound as a consequence. All constants are explicit.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy

section Observations

variable {Ω R S : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  {p : Ω → ℝ} {G : Ω → R} {Z : Ω → S}

/-- The range of an observation on the finite sample space is finite, even
when the ambient alphabet is infinite. -/
lemma ent_le_entropy_of_finite_sample (hp : ∀ x, 0 ≤ p x) : ent p G Z ≤ entropy p Z := by
  have he : ∀ x y, Z x = Z y ↔ Set.rangeFactorization Z x = Set.rangeFactorization Z y :=
    fun x y => by simp
  rw [ent_congr_letter he, entropy_congr he]
  exact ent_le_entropy hp

lemma ent_zero_of_determined (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x y, G x = G y → Z x = Z y) : ent p G Z = 0 := by
  rw [ent_eq_sum_log_mass hp]
  exact sum_eq_zero fun x _ => by
    rw [mass_congr (G := joint G Z) (G' := G) (fun i j => by
      rw [joint_eq_iff]
      exact ⟨And.left, fun hg => ⟨hg, h i j hg⟩⟩) x]
    simp

end Observations

namespace Row.Family

variable {Ω I R : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  {F : Family Ω I} {G : Ω → R}

omit [DecidableEq I] in
lemma C_eq_of_eq (F : Family Ω I) {x y : Ω} (hxy : G x = G y) : F.C G x = F.C G y := by
  funext n
  simp only [C, CRow, conditionalWord, conditionalWeights, cav, hxy]

/-- The three row estimates, all for the same conditioning label. The
conditional word is the explicit fibre average `conditionalWord`. -/
structure Conditioned (F : Family Ω I) (G : Ω → R) : Prop where
  row_bound : ∀ i x n, ‖F.CRow G i x n‖ ≤ F.K
  energy_bound :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt F.ε)
  test : ∀ (Z : Ω → Fin F.N → ℂ) (T : ℝ), 0 ≤ T → (∀ x n, ‖Z x n‖ ≤ T) →
    ent F.p G Z ≤ F.D →
    ‖cav F.p (fun x => pair (F.B x - F.C G x) (Z x))‖ ≤
      3 * (F.K * T) * (testFactor F.W * Real.sqrt F.ε)
  mark : ∀ (Z : Ω → Fin F.N → ℂ) (T : ℝ), 0 ≤ T → (∀ x n, ‖Z x n‖ ≤ T) →
    ent F.p G Z ≤ F.D →
    ‖cav F.p (fun x => pair (F.ν x - 1) (Z x))‖ ≤
      3 * T * (testFactor F.W * Real.sqrt F.ε)

namespace Hyp

lemma energy_bound (h : F.Hyp) (hG : F.model.Min G) :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt F.ε) := by
  rw [← h.predicted_values, ← F.offDiag_eq]
  refine h.model_hyp.block_energy hG F.value (sq_nonneg F.K) h.distinct_bound ?_
  intro i x
  rw [h.conditional_values, sq]
  exact norm_pair_le_mul h.geo.hN (h.conditional_bound G i x) (h.conditional_bound G i x)

lemma test_bound (h : F.Hyp) (hG : F.model.Min G)
    (Z : Ω → Fin F.N → ℂ) (T : ℝ) (hT : 0 ≤ T) (hZ : ∀ x n, ‖Z x n‖ ≤ T)
    (he : ent F.p G Z ≤ F.D) :
    ‖cav F.p (fun x => pair (F.B x - F.C G x) (Z x))‖ ≤
      3 * (F.K * T) * (testFactor F.W * Real.sqrt F.ε) := by
  rw [← h.predicted_values, ← F.observed_values]
  refine h.model_hyp.block_test hG F.value he
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg h.hK hT)) ?_
  exact fun i y x => response_test_le (b := F.read i) h.geo.hN (h.geo.small i)
    h.hK hT (h.word_bound i) y (hZ x)

lemma mark_bound (h : F.Hyp) (hG : F.model.Min G)
    (Z : Ω → Fin F.N → ℂ) (T : ℝ) (hT : 0 ≤ T) (hZ : ∀ x n, ‖Z x n‖ ≤ T)
    (he : ent F.p G Z ≤ F.D) :
    ‖cav F.p (fun x => pair (F.ν x - 1) (Z x))‖ ≤
      3 * T * (testFactor F.W * Real.sqrt F.ε) := by
  have hb : ∀ i y x, ‖pair (F.mark i y) (Z x)‖ ≤ 3 * T := by
    intro i y x
    simpa only [one_mul, mark] using response_test_le (b := F.read i) (a := fun _ _ => 1)
      h.geo.hN (h.geo.small i) zero_le_one hT (fun _ _ => by simp) y (hZ x)
  have ht := h.model_hyp.block_test hG F.mark he (mul_nonneg (by norm_num) hT) hb
  rw [F.observed_marks, h.predicted_marks] at ht
  exact ht

/-- The estimates hold for every minimizer, with no dependence on a test. -/
theorem conditioned_of_min (h : F.Hyp) (hG : F.model.Min G) : F.Conditioned G :=
  ⟨h.conditional_bound G, h.energy_bound hG, h.test_bound hG, h.mark_bound hG⟩

/-- Appendix A.4, with an explicit square-root error in all three bounds. -/
theorem exists_conditioned (h : F.Hyp) : ∃ G : Ω → Label Ω, F.Conditioned G := by
  obtain ⟨G, hG⟩ := exists_minLabel F.model.p F.model.Y F.model.w
    (rowPenalty F.model.m F.model.A)
  exact ⟨G, h.conditioned_of_min hG⟩

end Hyp

/-- The fourth-root formulation in the statement of the row lemma. -/
lemma Conditioned.energy_quarter (hG : F.Conditioned G) (h : F.Hyp) :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt (Real.sqrt F.ε)) := by
  have hW := h.hW
  have hs : Real.sqrt F.ε ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h.he
  have hr : Real.sqrt F.ε ≤ Real.sqrt (Real.sqrt F.ε) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.sqrt_nonneg F.ε])
  refine hG.energy_bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr ?_) (sq_nonneg _))
  unfold pairFactor
  positivity

omit [Fintype I] [DecidableEq I] in
lemma CRow_eq_of_eq (F : Family Ω I) {x y : Ω} (hxy : G x = G y) (i : I) :
    F.CRow G i x = F.CRow G i y := by
  funext n
  simp only [CRow, conditionalWord, conditionalWeights, cav, hxy]

lemma Hyp.entropy_of_label_test (h : F.Hyp) {Z : Ω → Fin F.N → ℂ}
    (hz : ∀ x y, G x = G y → Z x = Z y) : ent F.p G Z ≤ F.D := by
  rw [ent_zero_of_determined h.hp hz]
  exact zero_le_one.trans h.hD

lemma Hyp.entropy_of_bounded_test (h : F.Hyp) {Z : Ω → Fin F.N → ℂ}
    (hz : entropy F.p Z ≤ F.D) : ent F.p G Z ≤ F.D :=
  (ent_le_entropy_of_finite_sample h.hp).trans hz

end Row.Family
end Chowla.Entropy
end
end

-- Chowla.Entropy.Incidence
/-! # The actual divisor row incidences

A tuple of prime choices gives one step. Its weight reads the old weight,
the divisibility mark of the step, and the product of the extra marks.
-/

noncomputable section
noncomputable section
open Finset Chowla.Erase
namespace Chowla.Entropy

/-- Normalized exclusion of a prime. -/
def exclusion (p z : ℕ) : ℝ := if p ∣ z then 0 else (1 - (p : ℝ)⁻¹)⁻¹

theorem exclusion_nonneg {p : ℕ} (hp : p.Prime) (z : ℕ) : 0 ≤ exclusion p z := by
  unfold exclusion
  split
  · exact le_rfl
  · have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le))

theorem mark_le (p z : ℕ) : mark p z ≤ p := by
  unfold mark
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem mark_mul_of_coprime {p q : ℕ} (hpq : p.Coprime q) (z : ℕ) :
    mark (p*q) z = mark p z * mark q z := by
  by_cases hp : p ∣ z
  · by_cases hq : q ∣ z
    · simp [mark, hp, hq, hpq.mul_dvd_of_dvd_of_dvd hp hq]
    · have h : ¬ p*q ∣ z := fun h => hq (dvd_of_mul_left_dvd h)
      simp [mark, h, hq]
  · have h : ¬ p*q ∣ z := fun h => hp (dvd_of_mul_right_dvd h)
    simp [mark, h, hp]

theorem mark_prod_of_coprime {ι : Type*} {p : ι → ℕ}
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) (z : ℕ) (S : Finset ι) :
    mark (∏ i ∈ S, p i) z = ∏ i ∈ S, mark (p i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, mark_mul_of_coprime, ih]
    exact Nat.Coprime.prod_right fun j hj => hp (fun he => hi (he ▸ hj))

section Bin

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Extra mark in a prime bin. -/
def extra (r : T → ℕ) (z : ℕ) (t : T) : ℝ :=
  extraMark (fun s => mark (r s) z) (fun s => exclusion (r s) z) t

/-- The weight contributed by one complete bin. -/
def binWeight (r : T → ℕ) (z : ℕ) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ t, mark (r t) z * extra r z t

theorem extra_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) (t : T) :
    0 ≤ extra r z t :=
  extraMark_nonneg (fun s => mark_nonneg (r s) z) (fun s => exclusion_nonneg (hp s) z) t

theorem binWeight_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) :
    0 ≤ binWeight r z :=
  mul_nonneg (by positivity) (sum_nonneg fun t _ => mul_nonneg
    (mark_nonneg _ _) (extra_nonneg hp z t))

end Bin

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {B : Type*} {N : ℕ}
  (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)

/-- Product of the selected primes. -/
def step (r : ∀ i, T i → ℕ) (d : ∀ i, T i) : ℕ := ∏ i, r i (d i)

/-- Incidence of a step at a position of the new word. -/
def incidence (b : B) (v : Fin N) (d : ∀ i, T i) : ℝ :=
  (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
    mark (step r d) (z b + v) * ∏ i, extra (r i) (z b + v) (d i)

variable (hp : ∀ i t, (r i t).Prime)
  (hsep : ∀ i j t u, r i t = r j u → i = j)

include hp hsep in
omit [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem mark_step (d : ∀ i, T i) (y : ℕ) :
    mark (step r d) y = ∏ i, mark (r i (d i)) y := by
  refine mark_prod_of_coprime (fun i j hij => ?_) y univ
  exact (Nat.coprime_primes (hp i (d i)) (hp j (d j))).mpr
    (fun he => hij (hsep _ _ _ _ he))

include hp hsep in
theorem incidence_factor (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d =
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
      ∏ i, (mark (r i (d i)) (z b + v) * extra (r i) (z b + v) (d i)) := by
  rw [incidence, mark_step r hp hsep, prod_mul_distrib, ← mul_assoc]

include hp in
theorem incidence_nonneg (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    0 ≤ incidence r z a b v d :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (ha b v))
    (mark_nonneg _ _)) (prod_nonneg fun i _ => extra_nonneg (hp i) _ _)

include hp hsep in
theorem incidence_post (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    post (incidence r z a b v) d ≤ ((2 : ℝ)^Fintype.card ι)⁻¹ :=
  paired_posterior (K := fun i t => mark (r i t) (z b + v))
    (E := fun i t => exclusion (r i t) (z b + v))
    (mul_nonneg (by positivity) (ha b v)) (fun _ _ => mark_nonneg _ _)
    (fun i t => exclusion_nonneg (hp i t) _) (incidence_factor r z a hp hsep b v) d

include hp hsep in
theorem incidence_mass (b : B) (v : Fin N) :
    rowMass (incidence r z a b v) =
      (a b v * ∏ i, binWeight (r i) (z b + v)) / N := by
  simp only [rowMass, incidence_factor r z a hp hsep, ← mul_sum, Fintype.prod_sum,
    binWeight, prod_mul_distrib, Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]
  ring

include hp in
theorem incidence_cap {B₀ : ℝ} {R : ι → ℝ}
    (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d ≤
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ * step r d / N * B₀ * ∏ i, R i := by
  have hB := (ha b v).trans (hA b v)
  have hE := prod_le_prod₀ (s := univ)
    (fun i _ => extra_nonneg (hp i) (z b + v) (d i))
    (fun i _ => hR i (d i) (z b + v))
  unfold incidence
  apply le_trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (hA b v) (by positivity))
      (mark_le (step r d) (z b + v)) (mark_nonneg _ _) (by positivity))
    hE (prod_nonneg fun i _ => extra_nonneg (hp i) _ _) (by positivity))
  exact le_of_eq (by ring)

include hp hsep in
theorem incidence_sparse {H : ℕ} (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsize : ∀ d, N ≤ step r d * H) : SingleIntersections (incidence r z a) := by
  let start (b : B) (d : ∀ i, T i) := step r d - z b % step r d
  refine singleIntersections_of_steps (step r) start hsize
    (prime_slot_separation r hp hH hinj hsep) (fun b v d hw => ?_)
  have hd : step r d ∣ z b + (v : ℕ) := by
    by_contra hn
    exact hw (by simp [incidence, mark, hn])
  have hstep : 0 < step r d := prod_pos fun i _ => (hp i _).pos
  have hs : step r d ∣ z b + start b d := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod (z b) (step r d) (start b d)]
    simp only [start, Nat.add_sub_of_le (Nat.mod_lt (z b) hstep).le, Nat.mod_self]
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (z b))
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hs).symm)

end Rows
end Chowla.Entropy
end
end

-- Chowla.Entropy.Haar
/-! # Residue averages over a complete period -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

/-- The value depends only on the residue class modulo q. -/
def Depends (q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, x ≡ y [MOD q] → f x = f y

variable {ι : Type*} {m n : ℕ} {f g : ℕ → ℝ}

theorem Depends.of_dvd (h : Depends m f) (hd : m ∣ n) : Depends n f :=
  fun x y he => h x y (he.of_dvd hd)

theorem Depends.const (q : ℕ) (c : ℝ) : Depends q (fun _ => c) :=
  fun _ _ _ => rfl

theorem Depends.mul (h : Depends m f) (h' : Depends m g) :
    Depends m (fun z => f z * g z) := by
  intro x y he
  exact congrArg₂ (· * ·) (h x y he) (h' x y he)

theorem Depends.map (h : Depends m f) (F : ℝ → ℝ) :
    Depends m (fun z => F (f z)) := fun x y he => congrArg F (h x y he)

theorem Depends.shift (h : Depends m f) (v : ℕ) : Depends m (fun z => f (z + v)) :=
  fun _ _ he => h _ _ (he.add_right v)

theorem Depends.prod (S : Finset ι) {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, Depends (q i) (F i)) : Depends (∏ i ∈ S, q i) (fun z => ∏ i ∈ S, F i z) :=
  fun x y he => prod_congr rfl fun i hi => h i hi x y (he.of_dvd (dvd_prod_of_mem _ hi))

theorem Depends.mark (q : ℕ) : Depends q (Erase.mark q) := by
  intro x y he
  simp only [Erase.mark, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

theorem Depends.exclusion (q : ℕ) : Depends q (Entropy.exclusion q) := by
  intro x y he
  simp only [Entropy.exclusion, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

/-- Uniform residue average at a positive period. -/
def mean (M : ℕ) [NeZero M] (F : ℕ → ℝ) : ℝ := 𝔼 z : ZMod M, F z.val

variable (M : ℕ) [NeZero M]

@[simp] theorem mean_const (c : ℝ) : mean M (fun _ => c) = c :=
  Fintype.expect_const _

theorem mean_add (f g : ℕ → ℝ) :
    mean M (fun z => f z + g z) = mean M f + mean M g := expect_add_distrib _ _ _

theorem mean_sub (f g : ℕ → ℝ) :
    mean M (fun z => f z - g z) = mean M f - mean M g := expect_sub_distrib _ _ _

theorem mean_mul_const (f : ℕ → ℝ) (c : ℝ) :
    mean M (fun z => f z * c) = mean M f * c := (expect_mul _ _ _).symm

theorem mean_const_mul (c : ℝ) (f : ℕ → ℝ) :
    mean M (fun z => c * f z) = c * mean M f := (mul_expect _ _ _).symm

theorem mean_sum (S : Finset ι) (F : ι → ℕ → ℝ) :
    mean M (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, mean M (F i) :=
  expect_sum_comm _ _ _

theorem mean_mono (h : ∀ z, f z ≤ g z) : mean M f ≤ mean M g :=
  expect_le_expect (fun z _ => h z.val)

theorem mean_nonneg (h : ∀ z, 0 ≤ f z) : 0 ≤ mean M f :=
  (mean_const M 0).symm.le.trans (mean_mono M h)

theorem mean_shift (h : Depends M f) (v : ℕ) :
    mean M (fun z => f (z + v)) = mean M f := by
  apply Fintype.expect_equiv (Equiv.addRight (v : ZMod M))
  intro z
  refine h _ _ ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  simp

theorem mean_mark {p : ℕ} (hd : p ∣ M) : mean M (mark p) = 1 := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  let : NeZero p := ⟨hp.ne'⟩
  let L := (ZMod.castHom hd (ZMod p)).toAddMonoidHom
  have hm (z : ZMod M) : mark p z.val = (if L z = 0 then (1 : ℝ) else 0) * p := by
    have he : p ∣ z.val ↔ L z = 0 := by
      rw [← ZMod.natCast_eq_zero_iff]
      change ((z.val : ZMod p) = 0) ↔ (ZMod.castHom hd (ZMod p) z = 0)
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    simp only [mark, he, ite_mul, one_mul, zero_mul]
  simp only [mean, hm, ← expect_mul, Sieve.expect_hom_value L (ZMod.castHom_surjective hd)
    (0 : ZMod p), ZMod.card]
  exact inv_mul_cancel₀ (by positivity)

theorem mean_exclusion {p : ℕ} (hp : p.Prime) (hd : p ∣ M) :
    mean M (exclusion p) = 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by positivity
  have hm : exclusion p = fun z =>
      (1 - mark p z * (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    funext z
    by_cases h : p ∣ z <;> simp [exclusion, mark, h, hpos.ne']
  rw [hm, mean_mul_const, mean_sub, mean_const, mean_mul_const, mean_mark M hd, one_mul]
  exact mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')).ne'

private theorem cast_agree {p : ℕ} (hd : p ∣ M) {x y : ZMod M}
    (he : ZMod.castHom hd (ZMod p) x = ZMod.castHom hd (ZMod p) y) :
    x.val ≡ y.val [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using he

/-- Use the CRT idempotent to translate just one block of residues. -/
theorem mean_mul (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hf : Depends m f) (hg : Depends n g) :
    mean M (fun z => f z * g z) = mean M f * mean M g := by
  obtain ⟨d, h1, h0⟩ := Nat.chineseRemainder hc 1 0
  have h1' : (d : ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  have h0' : (d : ZMod n) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h0
  have hf' (x y : ZMod M) : f (x + d • y).val = f (x + y).val := by
    apply hf
    apply cast_agree M hm
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h1', one_mul]
  have hg' (x y : ZMod M) : g (x + d • y).val = g x.val := by
    apply hg
    apply cast_agree M hn
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h0', zero_mul, add_zero]
  have h (y : ZMod M) :
      (𝔼 x, f (x+y).val * g x.val) = 𝔼 x : ZMod M, f x.val * g x.val := by
    simpa only [hf', hg'] using
      Sieve.expect_translate (fun x : ZMod M => f x.val * g x.val) (d • y)
  unfold mean
  calc
    _ = 𝔼 y : ZMod M, 𝔼 x, f (x+y).val * g x.val := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x : ZMod M, 𝔼 y, f (x+y).val * g x.val := expect_comm _ _ _
    _ = _ := by
      have ht (x : ZMod M) : (𝔼 y, f (x+y).val) = 𝔼 y : ZMod M, f y.val :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

omit [NeZero M] in
theorem prod_dvd {q : ι → ℕ} (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (S : Finset ι) : (∏ i ∈ S, q i) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd i) ih

theorem mean_prod {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (hf : ∀ i, Depends (q i) (F i)) (S : Finset ι) :
    mean M (fun z => ∏ i ∈ S, F i z) = ∏ i ∈ S, mean M (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    simp only [prod_insert hi]
    rw [mean_mul M (hd i) (prod_dvd M hc hd S) hcop (hf i)
      (Depends.prod S (fun j _ => hf j)), ih]

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.Caps
/-! # Explicit bounds on the extra marks and bin weight

For primes at most 2x, reciprocal sum at most one half and bin size
m at least two, the extra marks are bounded by 8x/m. This bound also
controls the second moment of the bin average of the extra marks.
-/

noncomputable section
noncomputable section
open Finset Chowla.Erase
namespace Chowla.Entropy

variable {T : Type*}

private theorem one_sub_le_prod {a : T → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ 1) (S : Finset T) :
    1 - ∑ t ∈ S, a t ≤ ∏ t ∈ S, (1 - a t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [sum_insert ht, prod_insert ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb t)))
    linarith [mul_nonneg (ha t) (sum_nonneg (s := S) fun j _ => ha j)]

/-- A uniform upper bound on the exclusion factor at any subset. -/
theorem exclusion_prod_le [Fintype T] {r : T → ℕ}
    (hp : ∀ t, (r t).Prime) (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2)
    (z : ℕ) (S : Finset T) :
    ∏ t ∈ S, exclusion (r t) z ≤ 2 := by
  have hp' (t : T) : (r t : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (hp t).one_lt.le)
  have hs := (sum_le_sum_of_subset_of_nonneg (s := S) (t := univ)
    (f := fun t => (r t : ℝ)⁻¹) (subset_univ S) (fun _ _ _ => by positivity)).trans hsum
  have hprod : 1/2 ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹) :=
    le_trans (by linarith : 1/2 ≤ 1 - ∑ t ∈ S, (r t : ℝ)⁻¹)
      (one_sub_le_prod (fun t => by positivity) hp' S)
  calc
    _ ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹)⁻¹ := by
      refine prod_le_prod₀ (fun t _ => exclusion_nonneg (hp t) z) fun t _ => ?_
      unfold exclusion
      split
      · exact inv_nonneg.mpr (sub_nonneg.mpr (hp' t))
      · exact le_rfl
    _ ≤ 2 := by
      rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hprod)]
      linarith

variable [Fintype T] [DecidableEq T] {r : T → ℕ}

/-- A nonzero extra mark singles out a unique other prime divisor. -/
theorem extra_support {z : ℕ} {t : T} (h : extra r z t ≠ 0) :
    ∃ s, s ≠ t ∧ r s ∣ z ∧ ∀ u, u ≠ t → r u ∣ z → u = s := by
  unfold extra extraMark at h
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hd : r s ∣ z := by
    by_contra hn
    exact hne (by simp [mark, hn])
  refine ⟨s, (mem_erase.mp hs).1, hd, fun u hut hu => ?_⟩
  by_contra hus
  have hmem := mem_erase.mpr ⟨hus, mem_erase.mpr ⟨hut, mem_univ u⟩⟩
  exact (right_ne_zero_of_mul hne) (prod_eq_zero hmem (by simp [exclusion, hu]))

/-- Uniform cap for a bin with sufficiently small reciprocal sum. -/
theorem extra_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2) (z : ℕ) (t : T) :
    extra r z t ≤ 8*x / Fintype.card T := by
  by_cases h : extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨s, hst, _, huniq⟩ := extra_support h
  have hcard : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hm
  have hpos : 0 < (Fintype.card T : ℝ) - 1 := by linarith
  have hpos' : 0 < (Fintype.card T : ℝ) := by linarith
  unfold extra extraMark
  rw [sum_eq_single_of_mem s (mem_erase.mpr ⟨hst, mem_univ _⟩)]
  · have he := exclusion_prod_le hp hsum z ((univ.erase t).erase s)
    have hprod := prod_nonneg (s := (univ.erase t).erase s) (fun j _ => exclusion_nonneg (hp j) z)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((mark_le _ _).trans (hr s)) he hprod (by positivity))
      (inv_nonneg.mpr hpos.le)) ?_
    field_simp
    nlinarith
  intro u hu hus
  have hd : ¬ r u ∣ z := fun hd => hus (huniq u (mem_erase.mp hu).1 hd)
  simp [mark, hd]

/-- The bin average of the two-mark product has at most two nonzero terms. -/
theorem binWeight_le_of_cap {x R : ℝ}
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hp : ∀ t, (r t).Prime)
    (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hcap : ∀ t z, extra r z t ≤ R) (z : ℕ) :
    binWeight r z ≤ (Fintype.card T : ℝ)⁻¹ * (2 * (2*x*R)) := by
  unfold binWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∑ t, mark (r t) z * extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨s, hst, _, huniq⟩ := extra_support (right_ne_zero_of_mul ht)
  have hle (u : T) : mark (r u) z * extra r z u ≤ 2*x*R :=
    mul_le_mul ((mark_le _ _).trans (hr u)) (hcap u z) (extra_nonneg hp z u) (by positivity)
  rw [← sum_subset (subset_univ ({s,t} : Finset T)) ?_, sum_pair hst, two_mul]
  · exact add_le_add (hle s) (hle t)
  intro u _ hu
  have hd : ¬ r u ∣ z := by
    intro hd
    have hut : u ≠ t := fun he => hu (by simp [he])
    exact hu (by simp [huniq u hut hd])
  simp [mark, hd]

theorem binWeight_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2) (z : ℕ) :
    binWeight r z ≤ (8*x / Fintype.card T)^2 := by
  refine le_trans (binWeight_le_of_cap hx (by positivity) hp hr
    (fun t y => extra_le hx hm hp hr hsum y t) z) ?_
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (x * (Fintype.card T : ℝ)⁻¹)]

end Chowla.Entropy
end
end

-- Chowla.Entropy.Period
/-! # Transfer of complete-period expectations to the ordinary law -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Entropy.Haar

theorem Depends.bdd {M : ℕ} [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    Bdd fun _ n => f n := by
  refine ⟨∑ z : ZMod M, |f z.val|, fun _ n => ?_⟩
  have h : f n = f (n : ZMod M).val := hf _ _ (by simp [Nat.ModEq, ZMod.val_natCast])
  dsimp only
  rw [h]
  exact single_le_sum (f := fun z : ZMod M => |f z.val|) (fun _ _ => abs_nonneg _)
    (mem_univ (n : ZMod M))

/-- Shift invariance averages the original function over a complete period. -/
theorem I_eq_mean (u : Cut) (k M : ℕ) [NeZero M] {f : ℕ → ℝ} (hf : Depends M f) :
    I u k (fun _ n => f n) = k * mean M f := by
  have he (n : ℕ) : (𝔼 z : ZMod M, f (n + z.val)) = mean M f := by
    simpa only [mean, Nat.add_comm n] using (mean_shift M hf n)
  calc
    _ = 𝔼 z : ZMod M, I u k (fun _ n => f (n+z.val)) := by
      simp only [I_shift u k hf.bdd, Fintype.expect_const]
    _ = I u k (fun _ n => 𝔼 z : ZMod M, f (n+z.val)) :=
      (I_expect u k univ (fun z : ZMod M => fun _ n => f (n+z.val))
        (fun z _ => (hf.shift z.val).bdd)).symm
    _ = _ := by simp only [he, I_const]

theorem mean_of_dvd {m M : ℕ} [NeZero m] [NeZero M] {f : ℕ → ℝ}
    (hd : m ∣ M) (hf : Depends m f) : mean M f = mean m f := by
  let L := (ZMod.castHom hd (ZMod m)).toAddMonoidHom
  have he (z : ZMod M) : f z.val = f (L z).val := by
    apply hf
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    change (z.val : ZMod m) = ZMod.castHom hd (ZMod m) z
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
  unfold mean
  rw [← Sieve.expect_hom L (ZMod.castHom_surjective hd) (fun z => f z.val)]
  exact expect_congr rfl fun z _ => he z

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.Bins
/-! # Prime bins and slots -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Entropy

/-- One prime bin. Finer bounds on the width will be imposed separately. -/
structure Bin where
  x : ℝ
  S : Finset ℕ
  hx : 1 ≤ x
  hm : 2 ≤ S.card
  hp : ∀ p ∈ S, Nat.Prime p
  lo : ∀ p ∈ S, x ≤ p
  hi : ∀ p ∈ S, (p : ℝ) ≤ 2*x
  small : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1/2

namespace Bin

variable (b : Bin)
abbrev Letter := ↥b.S
def m : ℕ := b.S.card
def q : ℕ := Erase.modulus b.S
def cap : ℝ := 8*b.x / b.m
def mass : ℝ := b.m / b.x
end Bin

/-- A finite family of pairwise disjoint bins. -/
structure Slot where
  count : ℕ
  pos : 0 < count
  bin : Fin count → Bin
  disj : ∀ i j, i ≠ j → Disjoint (bin i).S (bin j).S

namespace Slot
variable (s : Slot)
abbrev Label := Fin s.count
def V : ℝ := ∑ i, (s.bin i).mass
def prior (i : s.Label) : ℝ := (s.bin i).mass / s.V
def S : Finset ℕ := univ.biUnion (fun i => (s.bin i).S)
def q : ℕ := ∏ i, (s.bin i).q
end Slot

end Chowla.Entropy
end
end

-- Chowla.Entropy.Density
/-! # Weighted mixtures and products of independent residue densities -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]

/-- A nonnegative function of a residue class with integral one. -/
structure Density (M q : ℕ) [NeZero M] (f : ℕ → ℝ) : Prop where
  divides : q ∣ M
  depends : Depends q f
  nonneg : ∀ z, 0 ≤ f z
  integral : mean M f = 1

/-- Second moment on the complete period M. -/
def second (M : ℕ) [NeZero M] (f : ℕ → ℝ) : ℝ :=
  mean M (fun z => (f z)^2)

theorem second_nonneg (M : ℕ) [NeZero M] (f : ℕ → ℝ) : 0 ≤ second M f :=
  mean_nonneg M (fun _ => sq_nonneg _)

theorem mark_density {p : ℕ} (hd : p ∣ M) : Density M p (mark p) :=
  ⟨hd, Depends.mark p, mark_nonneg p, mean_mark M hd⟩

theorem Density.second_le {q : ℕ} {f : ℕ → ℝ} (h : Density M q f)
    {R : ℝ} (hR : ∀ z, f z ≤ R) : second M f ≤ R := by
  have hs (z : ℕ) : (f z)^2 ≤ f z * R := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hR z) (h.nonneg z)
  exact (mean_mono M hs).trans_eq (by rw [mean_mul_const, h.integral, one_mul])

/-- An arbitrary convex combination of residue densities. -/
def mixture (w : ι → ℝ) (F : ι → ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ i, w i * F i z

theorem mean_mixture (M : ℕ) [NeZero M] (w : ι → ℝ) (F : ι → ℕ → ℝ) :
    mean M (mixture w F) = ∑ i, w i * mean M (F i) := by
  unfold mixture
  rw [mean_sum M _ (fun i z => w i * F i z)]
  simp only [mean_const_mul]

variable {q : ι → ℕ} {F : ι → ℕ → ℝ} {w : ι → ℝ}

theorem density_mixture {m : ℕ} (hd : m ∣ M) (hqm : ∀ i, q i ∣ m)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) :
    Density M m (mixture w F) := by
  refine ⟨hd, ?_, fun z => sum_nonneg (fun i _ => mul_nonneg (hw i) ((hf i).nonneg z)), ?_⟩
  · intro x y he
    exact sum_congr rfl (fun i _ => congrArg (w i * ·) ((hf i).depends x y (he.of_dvd (hqm i))))
  · rw [mean_mixture]
    simp only [(hf _).integral, mul_one, hn]

private theorem mean_row (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) (j : ι) :
    mean M (fun z => F j z * mixture w F z) = 1 + w j * (second M (F j) - 1) := by
  classical
  have hx (i : ι) (hi : i ≠ j) : mean M (fun z => F j z * F i z) = 1 := by
    rw [mean_mul M (hf j).divides (hf i).divides (hc (Ne.symm hi))
      (hf j).depends (hf i).depends, (hf j).integral, (hf i).integral, one_mul]
  have hprod : (fun z => F j z * mixture w F z) =
      mixture w (fun i z => F j z * F i z) := by
    funext z
    simp only [mixture, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hprod, mean_mixture, ← sum_erase_add _ _ (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, w i * mean M (fun z => F j z * F i z) =
      ∑ i ∈ univ.erase j, w i := sum_congr rfl fun i hi => by rw [hx i (mem_erase.mp hi).1, mul_one]
  rw [he]
  rw [← sum_erase_add _ _ (mem_univ j)] at hn
  simp only [second, sq]
  linarith

/-- The excess second moment of the mixture only sees the diagonal.
This also allows the moduli to involve different sets of primes. -/
theorem second_mixture_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i))
    {δ : ℝ} (hδ : ∀ i, w i * (second M (F i) - 1) ≤ δ) :
    second M (mixture w F) ≤ 1 + δ := by
  have hprod : (fun z => (mixture w F z)^2) =
      mixture w (fun i z => F i z * mixture w F z) := by
    funext z
    simp only [mixture, sq, ← mul_assoc, ← sum_mul]
  rw [second, hprod, mean_mixture]
  calc
    _ ≤ ∑ i, w i * (1 + δ) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      rw [mean_row hc hn hf i]
      exact add_le_add le_rfl (hδ i)
    _ = _ := by rw [← sum_mul, hn, one_mul]

theorem density_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    Density M (∏ i, q i) (fun z => ∏ i, F i z) := by
  refine ⟨prod_dvd M hc (fun i => (hf i).divides) _,
    Depends.prod _ (fun i _ => (hf i).depends),
    (fun z => prod_nonneg fun i _ => (hf i).nonneg z), ?_⟩
  rw [mean_prod M hc (fun i => (hf i).divides) (fun i => (hf i).depends)]
  exact prod_eq_one fun i _ => (hf i).integral

theorem second_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    second M (fun z => ∏ i, F i z) = ∏ i, second M (F i) := by
  simp only [second, ← prod_pow]
  exact mean_prod M hc (fun i => (hf i).divides)
    (fun i => (hf i).depends.map (fun a => a^2)) univ

theorem Density.variance {k : ℕ} {f : ℕ → ℝ} (h : Density M k f) :
    mean M (fun z => (f z - 1)^2) = second M f - 1 := by
  simp only [sub_sq, one_pow, mul_one]
  rw [mean_add, mean_sub, mean_const, mean_const_mul, h.integral, second]
  ring

theorem variance_prod_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i))
    {δ : ι → ℝ} (hδ : ∀ i, second M (F i) ≤ 1 + δ i) :
    mean M (fun z => ((∏ i, F i z) - 1)^2) ≤ Real.exp (∑ i, δ i) - 1 := by
  rw [(density_prod hc hf).variance, second_prod hc hf, Real.exp_sum]
  refine sub_le_sub ?_ le_rfl
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (hδ i).trans (by rw [add_comm]; exact Real.add_one_le_exp _))

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.CutMoments
/-! # Weighted label tables for the ordinary cutoff law

The finite conditional entropy argument only needs the masses of the
joint public and private labels. The target can be any bounded observation.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable (u : Cut) (k : ℕ)

section Moments

variable {W Y : Obs}

/-- The mean of a bounded observation with a nonnegative weight. -/
def wmean (W Y : Obs) : ℝ := I u k (fun X n => W X n * Y X n) / I u k W

theorem wmean_mul (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hY : Bdd Y) :
    I u k W * wmean u k W Y = I u k (fun X n => W X n * Y X n) := by
  by_cases h : I u k W = 0
  · rw [h, zero_mul]
    obtain ⟨C, hC⟩ := hY
    have hle := (abs_I_le u k (hW.mul (show Bdd Y from ⟨C,hC⟩))).trans
      (I_mono u k (hW.mul (show Bdd Y from ⟨C,hC⟩)).abs (hW.mul (bdd_const C))
        (fun X n => by
          rw [abs_mul, abs_of_nonneg (hW₀ X n)]
          exact mul_le_mul_of_nonneg_left (hC X n) (hW₀ X n)))
    rw [I_mul_const u k hW, h, zero_mul] at hle
    exact (abs_nonpos_iff.mp hle).symm
  · exact mul_div_cancel₀ _ h

theorem weighted_shift_sq (hW : Bdd W) (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k (fun X n => W X n * (Y X n)^2) -
        I u k (fun X n => W X n * Y X n) * (2*a) + I u k W * a^2 := by
  have h₁ := hW.mul hY.sq
  have h₂ := (hW.mul hY).mul (bdd_const (2*a))
  have h₃ := hW.mul (bdd_const (a^2))
  rw [← I_mul_const u k (hW.mul hY), ← I_mul_const u k hW,
    ← I_sub u k h₁ h₂, ← I_add u k (h₁.sub h₂) h₃]
  exact I_congr u k fun _ _ _ _ => by ring

theorem weighted_shift_mean (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k W * (wmean u k W Y - a)^2 +
        I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  rw [weighted_shift_sq u k hW hY, weighted_shift_sq u k hW hY,
    ← wmean_mul u k hW hW₀ hY]
  ring

variable {K : Type*} [DecidableEq K]

/-- A bounded weight restricted to one joint label. -/
def onLabel (W : Obs) (s : ℕ → ℕ → K) (j : K) : Obs :=
  fun X n => if s X n = j then W X n else 0

theorem bdd_onLabel (hW : Bdd W) (s : ℕ → ℕ → K) (j : K) : Bdd (onLabel W s j) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨C, fun X n => ?_⟩
  unfold onLabel
  split
  · exact hC X n
  · simpa using (abs_nonneg (W X n)).trans (hC X n)

theorem onLabel_nonneg (hW₀ : ∀ X n, 0 ≤ W X n) (s : ℕ → ℕ → K) (j : K) (X n : ℕ) :
    0 ≤ onLabel W s j X n := by
  unfold onLabel
  split
  · exact hW₀ X n
  · exact le_rfl

theorem I_lookup [Fintype K] (hW : Bdd W) (s : ℕ → ℕ → K) (f : K → Obs)
    (hf : ∀ j, Bdd (f j)) :
    I u k (fun X n => W X n * f (s X n) X n) =
      ∑ j, I u k (fun X n => onLabel W s j X n * f j X n) := by
  rw [← I_sum u k univ (fun j X n => onLabel W s j X n * f j X n)
    (fun j _ => (bdd_onLabel hW s j).mul (hf j))]
  refine I_congr u k fun X n _ _ => ?_
  simp [onLabel, ite_mul]

end Moments

section Labels

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]

/-- Joint masses in the ordinary cutoff law. -/
def labelMass (W : Obs) (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : ℝ :=
  I u k (onLabel W s (b,i))

/-- The target mean within each joint label. -/
def targetMean (W : Obs) (s : ℕ → ℕ → B × Ω) (Y : V → Obs) (b : B) (v : V) (i : Ω) : ℝ :=
  wmean u k (onLabel W s (b,i)) (Y v)

/-- The part of the error common to all readings determined by the two labels. -/
def residualRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs) : ℝ :=
  ∑ b, ∑ v, ∑ i, rowMass (w b v) *
    I u k (fun X n => onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2)

/-- Integrated squared error across all rows. -/
def risk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v, ∑ d,
    w (s X n).1 v d * (Y v X n - a (s X n).1 v d (s X n).2)^2)

/-- Integrated squared error of the decoder. -/
def singleRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (z : B → V → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v,
    rowMass (w (s X n).1 v) * (Y v X n - z (s X n).1 v (s X n).2)^2)

variable {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

omit [Fintype B] [Fintype Ω] in
theorem labelMass_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : 0 ≤ labelMass u k W s b i :=
  I_nonneg u k (bdd_onLabel hW s (b,i)) (onLabel_nonneg hW₀ s (b,i))

theorem residualRisk_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hw : ∀ b v d, 0 ≤ w b v d)
    (hY : ∀ v, Bdd (Y v)) : 0 ≤ residualRisk u k W s w Y :=
  sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
    mul_nonneg (rowMass_nonneg (hw b v))
      (I_nonneg u k ((bdd_onLabel hW s (b,i)).mul
        ((hY v).sub (bdd_const (targetMean u k W s Y b v i))).sq)
        (fun X n => mul_nonneg (onLabel_nonneg hW₀ s (b,i) X n) (sq_nonneg _)))

private theorem at_label {Y : Obs} (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (w a : D → ℝ) :
    I u k (fun X n => W X n * ∑ d, w d * (Y X n - a d)^2) =
        I u k W * (∑ d, w d * (wmean u k W Y - a d)^2) +
        rowMass w * I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  let f (d : D) (X n : ℕ) := W X n * (Y X n - a d)^2
  have hf (d : D) : Bdd (f d) := hW.mul (hY.sub (bdd_const _)).sq
  calc
    _ = I u k (fun X n => ∑ d, w d * f d X n) := by
      refine I_congr u k fun X n _ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun d X n => w d * f d X n) (fun d _ => (bdd_const _).mul (hf d)),
        mul_sum, rowMass, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [I_const_mul u k (w d) (hf d)]
      unfold f
      rw [weighted_shift_mean u k hW hW₀ hY]
      ring

theorem risk_eq_rowMse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) :
    risk u k W s w Y a =
      rowMse (labelMass u k W s) w (targetMean u k W s Y) a + residualRisk u k W s w Y := by
  let f (j : B × Ω) (v : V) (X n : ℕ) :=
    ∑ d, w j.1 v d * (Y v X n - a j.1 v d j.2)^2
  have hf (j : B × Ω) (v : V) : Bdd (f j v) :=
    bdd_sum univ (fun d X n => w j.1 v d * (Y v X n - a j.1 v d j.2)^2)
      fun d _ => (bdd_const _).mul ((hY v).sub (bdd_const _)).sq
  have hf' (j : B × Ω) : Bdd (fun X n => ∑ v, f j v X n) :=
    bdd_sum univ (f j) fun v _ => hf j v
  unfold risk
  rw [I_lookup u k hW s (fun j X n => ∑ v, f j v X n) hf', Fintype.sum_prod_type]
  unfold rowMse residualRisk
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_add_distrib]
  rw [sum_comm (f := fun v i =>
    labelMass u k W s b i * (∑ d, w b v d * (targetMean u k W s Y b v i - a b v d i)^2) +
      rowMass (w b v) * I u k (fun X n =>
        onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2))]
  refine sum_congr rfl fun i _ => ?_
  have hWi := bdd_onLabel hW s (b,i)
  calc
    _ = I u k (fun X n => ∑ v, onLabel W s (b,i) X n * f (b,i) v X n) :=
      I_congr u k fun _ _ _ _ => mul_sum _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun v X n => onLabel W s (b,i) X n * f (b,i) v X n)
        (fun v _ => hWi.mul (hf (b,i) v))]
      exact sum_congr rfl fun v _ => at_label u k hWi (onLabel_nonneg hW₀ s (b,i))
        (hY v) (w b v) (fun d => a b v d i)

end Labels
end Chowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Cut
/-! # Row entropy contraction directly on an ordinary cutoff law -/

noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]
  (u : Cut) (k : ℕ) {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

theorem singleRisk_eq_mse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v)) (w : B → V → D → ℝ)
    (z : B → V → Ω → ℝ) :
    singleRisk u k W s w Y z =
      mse (labelMass u k W s) w (targetMean u k W s Y) z + residualRisk u k W s w Y := by
  simpa only [singleRisk, risk, rowMse, mse, rowMass, ← sum_mul, mul_assoc] using
    (risk_eq_rowMse_add u k hW hW₀ s hY w (fun b v _ i => z b v i))

theorem sum_labelMass_mul (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (f : B → ℝ) :
    (∑ b, (∑ i, labelMass u k W s b i) * f b) =
      I u k (fun X n => W X n * f (s X n).1) := by
  rw [I_lookup u k hW s (fun j _ _ => f j.1) (fun _ => bdd_const _),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (I_mul_const u k (bdd_onLabel hW s (b,i)) (f b)).symm

theorem totalWeight_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) :
    totalWeight (labelMass u k W s) w =
      I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) := by
  rw [← sum_labelMass_mul u k hW s (fun b => ∑ v, rowMass (w b v))]
  unfold totalWeight
  exact sum_congr rfl fun b _ => by rw [← sum_mul, mul_comm]

theorem charge_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (μ : B → D → ℝ) (c : D → ℝ)
    (θ : ℝ) :
    charge (labelMass u k W s) μ c θ =
      I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ :=
  congrArg (· / θ) (sum_labelMass_mul u k hW s fun b => ∑ d, μ b d * c d)

theorem transfer_risk_bound (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (hw : ∀ b v d, 0 ≤ w b v d) {a : B → V → D → Ω → ℝ}
    {z : B → V → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse (labelMass u k W s) w y z) ≤ √(rowMse (labelMass u k W s) w y a) + δ) :
    √(singleRisk u k W s w Y z) ≤ √(risk u k W s w Y a) + δ := by
  rw [singleRisk_eq_mse_add u k hW hW₀ s hY, risk_eq_rowMse_add u k hW hW₀ s hY]
  exact transfer_residual_bound (labelMass_nonneg u k hW hW₀ s) hw
    (residualRisk_nonneg u k hW hW₀ s hw hY) hδ h _

variable [DecidableEq D] {M : B → D → Type*} [∀ b d, Fintype (M b d)]
  [∀ b d, DecidableEq (M b d)]

/-- Weighted Lemma 10 in the ordinary law. The sole sample data passed to
the decoder are the public label and one retained tuple. All dependence on
the cutoff and sample in the dictionary is through those finite data. -/
theorem cut_contraction_with_overlap_bound
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows (labelMass u k W s) w A f S b r v| ≤ 1) ∧
      ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
        Fintype.card B * Real.exp (θ * ∑ d, c d) ∧
      ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
        √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
          √(risk u k W s w Y (readRows A f)) + 2*√β +
            √(√(8 * (I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ))) := by
  have hm : totalWeight (labelMass u k W s) w ≤ 1 :=
    (totalWeight_eq_I u k hW s w).le.trans hmass
  have hc' (b : B) (d : D) : Real.log (Fintype.card (M b d)) ≤ c d := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hc d
    · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)
  obtain ⟨S, hs, hbound, hfin⟩ :=
    contraction_with_overlap_bound (labelMass u k W s) w μ A f c θ β
      (labelMass_nonneg u k hW hW₀ s) hw hm hb hβ hμ hover hc hθ hc' hf
  refine ⟨S, hs, hbound, dictionary_card_le hcard hs, ?_⟩
  intro Y hY
  rw [← charge_eq_I u k hW s μ c θ, add_assoc]
  refine transfer_risk_bound u k hW hW₀ s hY hw (by positivity) (fun y => ?_)
  rw [← add_assoc]
  exact hfin y

end Chowla.Entropy.Ordinary
end
end
