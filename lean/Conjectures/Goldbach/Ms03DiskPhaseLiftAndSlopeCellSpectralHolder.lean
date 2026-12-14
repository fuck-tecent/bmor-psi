import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree

namespace Cell

open Matrix

noncomputable def mass {N : ℕ} (x : Fin N → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

noncomputable def step {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :=
  if Even n then A.conjTranspose else A

noncomputable def walk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℕ → Matrix (Fin N) (Fin N) ℂ
  | 0 => 1
  | n + 1 => step A n * walk A n

theorem entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x y : Fin N → ℂ) :
    ‖∑ i, ∑ k, star (x i) * A i k * y k‖ ≤
      Real.sqrt (mass y) * Real.sqrt (mass (A.conjTranspose.mulVec x)) := by
  have h : (∑ i, ∑ k, star (x i) * A i k * y k) =
      ∑ k, y k * star ((A.conjTranspose.mulVec x) k) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Matrix.conjTranspose_apply,
      star_sum, star_mul, star_star, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ (fun k => ‖y k‖)
    (fun k => ‖(A.conjTranspose.mulVec x) k‖)

theorem middle {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    mass (A.mulVec x) ≤
      Real.sqrt (mass x) * Real.sqrt (mass (A.conjTranspose.mulVec (A.mulVec x))) := by
  have h : (∑ i, ∑ k, star ((A.mulVec x) i) * A i k * x k) = (mass (A.mulVec x) : ℂ) := by
    unfold mass
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, mul_comm]
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Finset.mul_sum, mul_assoc]
  have hn : 0 ≤ mass (A.mulVec x) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he := entry A (A.mulVec x) x
  rwa [h, Complex.norm_of_nonneg hn] at he

private theorem next_step {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    step A (n + 1) = (step A n).conjTranspose := by
  by_cases h : Even n <;> simp [step, Nat.even_add_one, h]

private theorem right_double {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    (step A n).conjTranspose * (step A n * walk A n) =
    walk A n * (A * A.conjTranspose) := by
  induction n with
  | zero => simp [step, walk]
  | succ n ih =>
    rw [next_step, Matrix.conjTranspose_conjTranspose, walk, ih, Matrix.mul_assoc]

private theorem gram_walk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    (walk A n).conjTranspose * walk A n = (A * A.conjTranspose) ^ n := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, Matrix.conjTranspose_mul, Matrix.mul_assoc, right_double,
      ← Matrix.mul_assoc, ih, pow_succ]

private theorem diag_gram {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    ((W.conjTranspose * W) i i).re = ∑ j, ‖W j i‖ ^ 2 := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem row_cs_bound {N : ℕ} (W : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin N → ℂ) (S : Finset (Fin N)) (hf : ∀ i, i ∉ S → f i = 0) (j : Fin N) :
    ‖(W.mulVec f) j‖ ^ 2 ≤ (∑ i ∈ S, ‖W j i‖ ^ 2) * mass f := by
  have eq : (W.mulVec f) j = ∑ i ∈ S, W j i * f i := by
    change (∑ i, W j i * f i) = _
    exact (Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => by rw [hf i hi, mul_zero])).symm
  rw [eq]
  calc
    _ ≤ (∑ i ∈ S, ‖W j i * f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ S, ‖W j i‖ * ‖f i‖) ^ 2 := by simp only [norm_mul]
    _ ≤ (∑ i ∈ S, ‖W j i‖ ^ 2) * (∑ i ∈ S, ‖f i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖W j i‖) (fun i => ‖f i‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg ‖f i‖))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)

theorem last {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (R : ℕ)
    (f : Fin N → ℂ) (S : Finset (Fin N)) (hf : ∀ i, i ∉ S → f i = 0) :
    mass ((walk A R).mulVec f) ≤ (∑ i ∈ S, (((A * A.conjTranspose) ^ R) i i).re) * mass f := by
  rw [← gram_walk]
  simp only [diag_gram]
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => row_cs_bound (walk A R) f S hf j)

theorem interp (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (h : ∀ n, a (n+1) ^ 2 ≤ a n * a (n+2)) (R : ℕ) (hR : 1 ≤ R) :
    a 1 ^ R ≤ a 0 ^ (R-1) * a R := by
  have hstep (n : ℕ) : a 1 * a n ≤ a 0 * a (n+1) := by
    induction n with
    | zero => exact le_of_eq (mul_comm _ _)
    | succ n ih =>
      rcases (ha n).eq_or_lt with hn | hn
      · have hz : a (n+1) = 0 := by
          have hb := h n
          rw [← hn, zero_mul] at hb
          nlinarith
        change a 1 * a (n+1) ≤ a 0 * a (n+2)
        rw [hz, mul_zero]
        exact mul_nonneg (ha _) (ha _)
      · apply le_of_mul_le_mul_right _ hn
        calc
          _ = a 1 * a n * a (n+1) := by ring
          _ ≤ a 0 * a (n+1) * a (n+1) := mul_le_mul_of_nonneg_right ih (ha _)
          _ = a 0 * a (n+1) ^ 2 := by ring
          _ ≤ a 0 * (a n * a (n+2)) := mul_le_mul_of_nonneg_left (h n) (ha _)
          _ = _ := by ring
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    calc
      _ = a 1 ^ k * a 1 := pow_succ _ _
      _ ≤ (a 0 ^ (k-1) * a k) * a 1 := mul_le_mul_of_nonneg_right ih (ha _)
      _ = a 0 ^ (k-1) * (a 1 * a k) := by ring
      _ ≤ a 0 ^ (k-1) * (a 0 * a (k+1)) :=
        mul_le_mul_of_nonneg_left (hstep k) (pow_nonneg (ha _) _)
      _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk, Nat.add_sub_cancel]

private theorem nonneg_mass {N : ℕ} (x : Fin N → ℂ) : 0 ≤ mass x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem gather {J : ℕ} (x y z : Fin J → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (hz : ∀ j, 0 ≤ z j)
    (h : ∀ j, x j ≤ Real.sqrt (y j) * Real.sqrt (z j)) :
    (∑ j, x j) ^ 2 ≤ (∑ j, y j) * (∑ j, z j) := by
  have H := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans
    (Real.sum_sqrt_mul_sqrt_le _ hy hz)
  have H' := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hx j) H 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun j _ => hy j),
    Real.sq_sqrt (Finset.sum_nonneg fun j _ => hz j)] at H'

private theorem spectral : (∀ (N J R : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
   (f h : Fin J → Fin N → ℂ) (S_cell : Fin J → Finset (Fin N)),
  1 ≤ N → 1 ≤ R →
  (∀ (j : Fin J) (i : Fin N), i ∉ S_cell j → f j i = 0) →
  let B : Matrix (Fin N) (Fin N) ℂ := A * A.conjTranspose
  let t_tr : Fin J → ℝ := fun j => (S_cell j).sum (fun i => ((B ^ R) i i).re)
  let norm2 : (Fin N → ℂ) → ℝ := fun v => Finset.univ.sum (fun i => ‖v i‖ ^ 2)
  let pair : Fin J → ℂ := fun j =>
    Finset.univ.sum (fun i => Finset.univ.sum (fun k => star (f j i) * A i k * h j k))
  ((Finset.univ : Finset (Fin J)).sum (fun j => ‖pair j‖)) ^ (2 * R) ≤
    (((Finset.univ : Finset (Fin J)).sum (fun j => norm2 (h j))) ^ R) *
      (((Finset.univ : Finset (Fin J)).sum (fun j => norm2 (f j))) ^ (R - 1)) *
      ((Finset.univ : Finset (Fin J)).sum (fun j => t_tr j * norm2 (f j)))) := by
  intro N J R A f h S _hN hR hs
  let u := fun (n : ℕ) (j : Fin J) => mass ((walk A n).mulVec (f j))
  let a := fun n => ∑ j, u n j
  have ha (n : ℕ) : 0 ≤ a n := Finset.sum_nonneg fun j _ => nonneg_mass _
  have hrec (n : ℕ) : a (n+1) ^ 2 ≤ a n * a (n+2) := by
    apply gather (u (n+1)) (u n) (u (n+2)) (fun _ => nonneg_mass _)
      (fun _ => nonneg_mass _) (fun _ => nonneg_mass _)
    intro j
    unfold u
    simp only [walk, next_step, ← Matrix.mulVec_mulVec]
    exact middle _ _
  intro B tr nrm pair
  let H := ∑ j, mass (h j)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => nonneg_mass _
  have h0 : a 0 = ∑ j, nrm (f j) := by simp [a, u, walk, nrm, mass]
  have hfirst : (∑ j, ‖pair j‖) ^ 2 ≤ H * a 1 := by
    apply gather (fun j => ‖pair j‖) (fun j => mass (h j)) (u 1)
      (fun _ => norm_nonneg _) (fun _ => nonneg_mass _) (fun _ => nonneg_mass _)
    intro j
    have hh : walk A 1 = A.conjTranspose := by simp [walk, step]
    unfold u
    rw [hh]
    exact entry A (f j) (h j)
  have hend : a R ≤ ∑ j, tr j * nrm (f j) :=
    Finset.sum_le_sum fun j _ => last A R (f j) (S j) (hs j)
  have hi := (interp a ha hrec R hR).trans
    (mul_le_mul_of_nonneg_left hend (pow_nonneg (ha 0) _))
  rw [h0] at hi
  rw [pow_mul, mul_assoc]
  have hh := pow_le_pow_left₀ (sq_nonneg _) hfirst R
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hi (pow_nonneg hH _))

end Cell


set_option maxHeartbeats 1000000 in
theorem phaseLift : (letI := Classical.propDecidable;
(∀ (P : Finset ℕ) (xi : ℕ → ℂ) (a b : ℕ),
  (∀ p ∈ P, p.Prime) →
  (∀ p ∈ P, ‖xi p‖ ≤ 1) →
  Squarefree a → Squarefree b →
  a.primeFactors ⊆ P → b.primeFactors ⊆ P → Nat.Coprime a b →
  let u_dir : ℂ → ℂ := fun w => if w = 0 then 1 else w / (‖w‖ : ℂ)
  let p_pos : ℂ → ℝ := fun w => (1 + ‖w‖) / 2
  let p_neg : ℂ → ℝ := fun w => (1 - ‖w‖) / 2
  let sigma : (↥P → Bool) → ℕ → ℂ := fun om n =>
    n.primeFactors.prod (fun p =>
      if h : p ∈ P then
        if om ⟨p, h⟩ then u_dir (xi p) else - u_dir (xi p)
      else 1)
  (∀ om : ↥P → Bool, ‖sigma om a‖ = 1 ∧ ‖sigma om b‖ = 1) ∧
  (Finset.univ : Finset (↥P → Bool)).sum (fun om =>
    (((Finset.univ : Finset ↥P).prod
      (fun p => if om p then p_pos (xi p.val) else p_neg (xi p.val)) : ℝ) : ℂ) *
      sigma om a * star (sigma om b)) =
    (a.primeFactors.prod xi) * star (b.primeFactors.prod xi))) := by
  let := Classical.propDecidable
  intro P xi a b _ _ _ _ ha hb hab u pos neg sig
  have un (w : ℂ) : ‖u w‖ = 1 := by
    dsimp only [u]
    by_cases hw : w = 0
    · rw [ite_eq_left hw, norm_one]
    · rw [ite_eq_right hw, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        div_self (norm_ne_zero_iff.mpr hw)]
  have um (w : ℂ) : (‖w‖ : ℂ) * u w = w := by
    dsimp only [u]
    by_cases hw : w = 0
    · rw [hw, norm_zero, Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right hw, mul_comm,
        div_mul_cancel₀ w (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))]
  constructor
  · have H (om : ↥P → Bool) (n : ℕ) : ‖sig om n‖ = 1 := by
      dsimp only [sig]
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro p _
      split
      · split
        · exact un _
        · rw [norm_neg, un]
      · exact norm_one
    exact fun om => ⟨H om a, H om b⟩
  have hsum (w : ℂ) : (pos w : ℂ) + (neg w : ℂ) = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_one]
    congr 1
    dsimp only [pos, neg]
    ring
  have hdiff (w : ℂ) : (pos w : ℂ) - (neg w : ℂ) = (‖w‖ : ℂ) := by
    rw [← Complex.ofReal_sub]
    congr 1
    dsimp only [pos, neg]
    ring
  have hmean (w : ℂ) : (pos w : ℂ) * u w + (neg w : ℂ) * (-u w) = w := by
    rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, hdiff, um]
  have hconj (w : ℂ) : (pos w : ℂ) * star (u w) + (neg w : ℂ) * star (-u w) = star w := by
    have h := congrArg (starRingEnd ℂ) (hmean w)
    rw [map_add, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal] at h
    exact h
  have spread (s : Finset ℕ) (hs : s ⊆ P) (f : ℕ → ℂ) :
      s.prod f = ∏ p : ↥P, if p.val ∈ s then f p.val else 1 := by
    let g := fun p : ℕ => if p ∈ s then f p else 1
    calc
      s.prod f = s.prod g := Finset.prod_congr rfl fun p hp => (ite_eq_left hp).symm
      _ = P.prod g := Finset.prod_subset hs fun p _ h => ite_eq_right h
      _ = _ := Finset.prod_subtype (p := fun x => x ∈ P) P (fun _ => Iff.rfl) g
  let val := fun (p : ↥P) (z : Bool) => if z then u (xi p.val) else -u (xi p.val)
  let v := fun (n : ℕ) (p : ↥P) (z : Bool) =>
    if p.val ∈ n.primeFactors then val p z else 1
  have spreadSig (n : ℕ) (hn : n.primeFactors ⊆ P) (om : ↥P → Bool) :
      sig om n = ∏ p : ↥P, v n p (om p) := by
    dsimp only [sig]
    rw [spread n.primeFactors hn]
    apply Finset.prod_congr rfl
    intro p _
    rw [dite_eq_left p.property]
  let wt := fun (p : ↥P) (z : Bool) => ((if z then pos (xi p.val) else neg (xi p.val) : ℝ) : ℂ)
  let g := fun (p : ↥P) (z : Bool) => wt p z * v a p z * star (v b p z)
  calc
    _ = ∑ om : ↥P → Bool, ∏ p : ↥P, g p (om p) := by
      apply Finset.sum_congr rfl
      intro om _
      rw [Complex.ofReal_prod, spreadSig a ha, spreadSig b hb, star_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = ∏ p : ↥P, ∑ z : Bool, g p z := (Fintype.prod_sum (κ := fun _ : ↥P => Bool) g).symm
    _ = _ := by
      rw [spread _ ha, spread _ hb, star_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p _
      rw [Fintype.sum_bool]
      by_cases h : p.val ∈ a.primeFactors
      · have h' : p.val ∉ b.primeFactors := Finset.disjoint_left.mp hab.disjoint_primeFactors h
        simp only [g, wt, v, val, h, h', ite_true, ite_false, Bool.false_eq_true, star_one, mul_one]
        exact hmean _
      · by_cases h' : p.val ∈ b.primeFactors
        · simp only [g, wt, v, val, h, h', ite_true, ite_false, Bool.false_eq_true, one_mul, mul_one]
          exact hconj _
        · simp only [g, wt, v, val, h, h', ite_true, ite_false, Bool.false_eq_true, star_one, mul_one]
          exact hsum _


theorem Conjectures.Goldbach.Ms03DiskPhaseLiftAndSlopeCellSpectralHolder : (letI := Classical.propDecidable;
(∀ (P : Finset ℕ) (xi : ℕ → ℂ) (a b : ℕ),
  (∀ p ∈ P, p.Prime) →
  (∀ p ∈ P, ‖xi p‖ ≤ 1) →
  Squarefree a → Squarefree b →
  a.primeFactors ⊆ P → b.primeFactors ⊆ P → Nat.Coprime a b →
  let u_dir : ℂ → ℂ := fun w => if w = 0 then 1 else w / (‖w‖ : ℂ)
  let p_pos : ℂ → ℝ := fun w => (1 + ‖w‖) / 2
  let p_neg : ℂ → ℝ := fun w => (1 - ‖w‖) / 2
  let sigma : (↥P → Bool) → ℕ → ℂ := fun om n =>
    n.primeFactors.prod (fun p =>
      if h : p ∈ P then
        if om ⟨p, h⟩ then u_dir (xi p) else - u_dir (xi p)
      else 1)
  (∀ om : ↥P → Bool, ‖sigma om a‖ = 1 ∧ ‖sigma om b‖ = 1) ∧
  (Finset.univ : Finset (↥P → Bool)).sum (fun om =>
    (((Finset.univ : Finset ↥P).prod
      (fun p => if om p then p_pos (xi p.val) else p_neg (xi p.val)) : ℝ) : ℂ) *
      sigma om a * star (sigma om b)) =
    (a.primeFactors.prod xi) * star (b.primeFactors.prod xi)) ∧
(∀ (N J R : ℕ) (A : Matrix (Fin N) (Fin N) ℂ)
   (f h : Fin J → Fin N → ℂ) (S_cell : Fin J → Finset (Fin N)),
  1 ≤ N → 1 ≤ R →
  (∀ (j : Fin J) (i : Fin N), i ∉ S_cell j → f j i = 0) →
  let B : Matrix (Fin N) (Fin N) ℂ := A * A.conjTranspose
  let t_tr : Fin J → ℝ := fun j => (S_cell j).sum (fun i => ((B ^ R) i i).re)
  let norm2 : (Fin N → ℂ) → ℝ := fun v => Finset.univ.sum (fun i => ‖v i‖ ^ 2)
  let pair : Fin J → ℂ := fun j =>
    Finset.univ.sum (fun i => Finset.univ.sum (fun k => star (f j i) * A i k * h j k))
  ((Finset.univ : Finset (Fin J)).sum (fun j => ‖pair j‖)) ^ (2 * R) ≤
    (((Finset.univ : Finset (Fin J)).sum (fun j => norm2 (h j))) ^ R) *
      (((Finset.univ : Finset (Fin J)).sum (fun j => norm2 (f j))) ^ (R - 1)) *
      ((Finset.univ : Finset (Fin J)).sum (fun j => t_tr j * norm2 (f j))))) := by
  refine ⟨phaseLift, ?_⟩
  intro N J R A f h S hn hr hs
  convert Cell.spectral N J R A f h S hn hr hs using 1
  dsimp only
  congr!
