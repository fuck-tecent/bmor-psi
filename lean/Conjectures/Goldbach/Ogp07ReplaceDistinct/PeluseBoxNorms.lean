import Mathlib

open scoped BigOperators Classical

namespace Conjectures.Goldbach.Ogp07.Peluse

/-!
# Peluse Box Norms, Gowers–Cauchy–Schwarz, and van der Corput's Inequality

Self-contained finite-sum box-norm engine for Track A
(`Peluse 1909.00309`, `Kravitz–Kuca–Leng 2407.08636`, `Teräväinen 2401.03174`, `Shao–Wang 2505.16822`).
-/

/-! ## Section 1: Additive Character `eC` and Conjugation Powers -/

noncomputable def eC (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * star (eC y) := by
  unfold eC
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma star_eC (x : ℝ) : star (eC x) = eC (-x) := by
  have h := eC_sub 0 x
  rw [zero_sub, eC_zero, one_mul] at h
  exact h.symm

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  have h : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma eC_add_int (x : ℝ) (n : ℤ) : eC (x + n) = eC x := by
  rw [eC_add, eC_int, mul_one]

lemma eC_mul_int_add (α : ℝ) (a b : ℤ) :
    eC (α * ((a + b : ℤ) : ℝ)) = eC (α * a) * eC (α * b) := by
  rw [Int.cast_add, mul_add, eC_add]

def conjPow (n : ℕ) (z : ℂ) : ℂ :=
  if Even n then z else star z

lemma conjPow_zero (z : ℂ) : conjPow 0 z = z := by
  simp [conjPow]

lemma conjPow_one (z : ℂ) : conjPow 1 z = star z := by
  simp [conjPow]

lemma conjPow_add (a b : ℕ) (z : ℂ) : conjPow (a + b) z = conjPow a (conjPow b z) := by
  unfold conjPow
  by_cases ha : Even a <;> by_cases hb : Even b
  · have hab : Even (a + b) := ha.add hb
    simp only [eq_true ha, eq_true hb, eq_true hab, ↓reduceIte]
  · have hab : ¬ Even (a + b) := by
      rw [Nat.even_add]
      simp only [eq_true ha, eq_false hb, iff_false, not_true_eq_false, not_false_eq_true]
    simp only [eq_true ha, eq_false hb, eq_false hab, ↓reduceIte]
  · have hab : ¬ Even (a + b) := by
      rw [Nat.even_add]
      simp only [eq_false ha, eq_true hb, false_iff, not_true_eq_false, not_false_eq_true]
    simp only [eq_false ha, eq_true hb, eq_false hab, ↓reduceIte]
  · have hab : Even (a + b) := by
      rw [Nat.even_add]
      simp only [eq_false ha, eq_false hb]
    simp only [eq_false ha, eq_false hb, eq_true hab, ↓reduceIte, star_star]

lemma conjPow_mul (n : ℕ) (z w : ℂ) : conjPow n (z * w) = conjPow n z * conjPow n w := by
  unfold conjPow
  split_ifs
  · rfl
  · exact star_mul' z w

lemma conjPow_prod {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℂ) :
    conjPow n (∏ i ∈ s, f i) = ∏ i ∈ s, conjPow n (f i) := by
  unfold conjPow
  split_ifs
  · rfl
  · exact map_prod (starRingEnd ℂ) f s

lemma norm_conjPow (n : ℕ) (z : ℂ) : ‖conjPow n z‖ = ‖z‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · exact norm_star z

lemma conjPow_star (n : ℕ) (z : ℂ) : star (conjPow n z) = conjPow (n + 1) z := by
  rw [Nat.add_comm, conjPow_add, conjPow_one]

/-- Complex-weighted Cauchy–Schwarz on a `Finset`. -/
lemma norm_sum_mul_sq_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (a b : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * (a i * star (b i))‖ ^ 2 ≤
      (∑ i ∈ s, w i * ‖a i‖ ^ 2) * (∑ i ∈ s, w i * ‖b i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ s, (w i : ℂ) * (a i * star (b i))‖ ≤
      ∑ i ∈ s, (Real.sqrt (w i) * ‖a i‖) * (Real.sqrt (w i) * ‖b i‖) := by
    calc ‖∑ i ∈ s, (w i : ℂ) * (a i * star (b i))‖
        ≤ ∑ i ∈ s, ‖(w i : ℂ) * (a i * star (b i))‖ := norm_sum_le s _
      _ = ∑ i ∈ s, (Real.sqrt (w i) * ‖a i‖) * (Real.sqrt (w i) * ‖b i‖) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi), norm_star]
          have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
          calc w i * (‖a i‖ * ‖b i‖)
              = (Real.sqrt (w i) * Real.sqrt (w i)) * (‖a i‖ * ‖b i‖) := by rw [hsq]
            _ = (Real.sqrt (w i) * ‖a i‖) * (Real.sqrt (w i) * ‖b i‖) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * ‖a i‖)
    (fun i => Real.sqrt (w i) * ‖b i‖)
  have h2 : ‖∑ i ∈ s, (w i : ℂ) * (a i * star (b i))‖ ^ 2 ≤
      (∑ i ∈ s, (Real.sqrt (w i) * ‖a i‖) * (Real.sqrt (w i) * ‖b i‖)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans (hcs.trans ?_)
  apply le_of_eq
  congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
  · rw [mul_pow, Real.sq_sqrt (hw i hi)]
  · rw [mul_pow, Real.sq_sqrt (hw i hi)]

/-- Weighted Jensen for `‖·‖²` when `∑ w = 1` (`w ≥ 0`). -/
lemma norm_sum_sq_le_of_prob {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (a : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * a i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖a i‖ ^ 2 := by
  have h := norm_sum_mul_sq_le s w hw a (fun _ => 1)
  simp only [star_one, mul_one, norm_one, one_pow] at h
  rw [hsum, mul_one] at h
  exact h

/-- Weighted Jensen for real nonnegative `x ↦ x ^ k` (`k : ℕ`) when `∑ w = 1`, `w ≥ 0`. -/
lemma sum_mul_pow_le_of_prob {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    (∑ i ∈ s, w i * a i) ^ k ≤ ∑ i ∈ s, w i * (a i) ^ k := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := convexOn_pow k
  simpa only [smul_eq_mul] using
    hconv.map_sum_le hw hsum (fun i hi => Set.mem_Ici.mpr (ha i hi))

/-! ## Section 2: Discrete Multiplicative Derivatives on `ℤ` -/

def shiftFn (h : ℤ) (f : ℤ → ℂ) (x : ℤ) : ℂ := f (x + h)

def delta1 (h : ℤ) (f : ℤ → ℂ) (x : ℤ) : ℂ := f x * star (f (x + h))

def deltaPrime1 (h h' : ℤ) (f : ℤ → ℂ) (x : ℤ) : ℂ := f (x + h) * star (f (x + h'))

def deltaVec : ∀ {s : ℕ}, (Fin s → ℤ) → (ℤ → ℂ) → (ℤ → ℂ)
  | 0, _, f => f
  | _ + 1, h, f => delta1 (h 0) (deltaVec (Fin.tail h) f)

def deltaPrimeVec : ∀ {s : ℕ}, (Fin s → ℤ) → (Fin s → ℤ) → (ℤ → ℂ) → (ℤ → ℂ)
  | 0, _, _, f => f
  | _ + 1, h, h', f => deltaPrime1 (h 0) (h' 0) (deltaPrimeVec (Fin.tail h) (Fin.tail h') f)

lemma deltaPrimeVec_mul {s : ℕ} (h h' : Fin s → ℤ) (f g : ℤ → ℂ) (x : ℤ) :
    deltaPrimeVec h h' (fun y => f y * g y) x =
      deltaPrimeVec h h' f x * deltaPrimeVec h h' g x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [deltaPrimeVec, deltaPrime1]
    rw [ih (Fin.tail h) (Fin.tail h') (x + h 0), ih (Fin.tail h) (Fin.tail h') (x + h' 0), star_mul']
    ring

lemma norm_deltaPrimeVec_le_one {s : ℕ} (h h' : Fin s → ℤ) (f : ℤ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : ℤ) : ‖deltaPrimeVec h h' f x‖ ≤ 1 := by
  induction s generalizing x with
  | zero => exact hf x
  | succ s ih =>
    simp only [deltaPrimeVec, deltaPrime1, norm_mul, norm_star]
    have h1 := ih (Fin.tail h) (Fin.tail h') (x + h 0)
    have h2 := ih (Fin.tail h) (Fin.tail h') (x + h' 0)
    calc ‖deltaPrimeVec (Fin.tail h) (Fin.tail h') f (x + h 0)‖ *
         ‖deltaPrimeVec (Fin.tail h) (Fin.tail h') f (x + h' 0)‖
        ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Number of `true` coordinates in `ω : Fin s → Bool`. -/
def boolWeight {s : ℕ} (ω : Fin s → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin s => ω i = true)).card

/-- Explicit cube-product expansion of `deltaPrimeVec`. -/
lemma deltaPrimeVec_eq_prod {s : ℕ} (h h' : Fin s → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaPrimeVec h h' f x =
      ∏ ω : Fin s → Bool,
        conjPow (boolWeight ω) (f (x + ∑ i : Fin s, if ω i then h' i else h i)) := by
  induction s generalizing x with
  | zero =>
    simp only [deltaPrimeVec, boolWeight, Finset.univ_unique, Finset.prod_singleton,
      Fin.sum_univ_zero, add_zero]
    have hcard : ∀ ω : Fin 0 → Bool, (Finset.univ.filter (fun i : Fin 0 => ω i = true)).card = 0 :=
      fun _ => Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    rw [hcard, conjPow_zero]
  | succ s ih =>
    simp only [deltaPrimeVec, deltaPrime1]
    rw [ih (Fin.tail h) (Fin.tail h') (x + h 0), ih (Fin.tail h) (Fin.tail h') (x + h' 0)]
    rw [Complex.star_def, map_prod (starRingEnd ℂ)]
    simp_rw [← Complex.star_def]
    let e : (Fin (s + 1) → Bool) ≃ Bool × (Fin s → Bool) :=
      { toFun := fun ω => (ω 0, Fin.tail ω)
        invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        left_inv := fun ω => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨b, t⟩ => by ext <;> rfl }
    rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type, Fintype.prod_bool]
    conv_rhs => rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun ω _ => ?_
      have hcard : boolWeight (Fin.cons (α := fun _ => Bool) false ω) = boolWeight ω := by
        unfold boolWeight
        refine Finset.card_bij
          (fun i (hi : i ∈ Finset.univ.filter (fun i : Fin (s + 1) => Fin.cons (α := fun _ => Bool) false ω i = true)) =>
            i.pred (by
              intro h0
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, h0, Fin.cons_zero,
                Bool.false_eq_true] at hi))
          ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          cases i using Fin.cases with
          | zero => simp at hi
          | succ j => simpa using hi
        · intro i₁ hi₁ i₂ hi₂ heq
          cases i₁ using Fin.cases with
          | zero => simp at hi₁
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => simp at hi₂
            | succ j₂ =>
              simp only [Fin.pred_succ] at heq
              rw [heq]
        · intro j hj
          refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa using hj
      have hsum : x + ∑ i : Fin (s + 1), (if Fin.cons (α := fun _ => Bool) false ω i then h' i else h i) =
          x + h 0 + ∑ i : Fin s, (if ω i then Fin.tail h' i else Fin.tail h i) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, Fin.cons_succ, Fin.tail]
        ring
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rw [hcard, hsum]
    · refine Finset.prod_congr rfl fun ω _ => ?_
      have hcard : boolWeight (Fin.cons (α := fun _ => Bool) true ω) = boolWeight ω + 1 := by
        unfold boolWeight
        have h0 : (0 : Fin (s + 1)) ∈ Finset.univ.filter (fun i : Fin (s + 1) => Fin.cons (α := fun _ => Bool) true ω i = true) := by
          simp
        rw [← Finset.card_erase_add_one h0]
        congr 1
        refine Finset.card_bij
          (fun i (hi : i ∈ (Finset.univ.filter (fun i : Fin (s + 1) => Fin.cons (α := fun _ => Bool) true ω i = true)).erase 0) =>
            i.pred (Finset.ne_of_mem_erase hi))
          ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          cases i using Fin.cases with
          | zero => exact absurd rfl hi.1
          | succ j => simpa using hi.2
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_erase] at hi₁ hi₂
          cases i₁ using Fin.cases with
          | zero => exact absurd rfl hi₁.1
          | succ j₁ =>
            cases i₂ using Fin.cases with
            | zero => exact absurd rfl hi₂.1
            | succ j₂ =>
              simp only [Fin.pred_succ] at heq
              rw [heq]
        · intro j hj
          refine ⟨j.succ, ?_, by simp⟩
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨Fin.succ_ne_zero j, by simpa using hj⟩
      have hsum : x + ∑ i : Fin (s + 1), (if Fin.cons (α := fun _ => Bool) true ω i then h' i else h i) =
          x + h' 0 + ∑ i : Fin s, (if ω i then Fin.tail h' i else Fin.tail h i) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ, Fin.tail]
        ring
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rw [hcard, hsum, ← conjPow_star]

lemma deltaVec_eq_prod {s : ℕ} (h : Fin s → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaVec h f x =
      ∏ ω : Fin s → Bool,
        conjPow (boolWeight ω) (f (x + ∑ i : Fin s, if ω i then h i else 0)) := by
  have hzero : deltaVec h f x = deltaPrimeVec (fun _ => 0) h f x := by
    induction s generalizing x with
    | zero => rfl
    | succ s ih =>
      simp only [deltaVec, deltaPrimeVec, delta1, deltaPrime1, add_zero]
      rw [ih (Fin.tail h) x, ih (Fin.tail h) (x + h 0)]
      rfl
  rw [hzero, deltaPrimeVec_eq_prod]

lemma deltaPrimeVec_eq_shift_deltaVec {s : ℕ} (h h' : Fin s → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaPrimeVec h h' f x = deltaVec (fun i => h' i - h i) f (x + ∑ i : Fin s, h i) := by
  rw [deltaPrimeVec_eq_prod, deltaVec_eq_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 2
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

lemma deltaPrimeVec_comp_equiv {s : ℕ} (e : Fin s ≃ Fin s) (h h' : Fin s → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaPrimeVec (h ∘ e) (h' ∘ e) f x = deltaPrimeVec h h' f x := by
  rw [deltaPrimeVec_eq_prod, deltaPrimeVec_eq_prod]
  let E : (Fin s → Bool) ≃ (Fin s → Bool) :=
    { toFun := fun ω => ω ∘ e
      invFun := fun ω => ω ∘ e.symm
      left_inv := fun ω => by ext i; simp
      right_inv := fun ω => by ext i; simp }
  rw [← Equiv.prod_comp E]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hcard : boolWeight (E ω) = boolWeight ω := by
    unfold boolWeight
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h12; exact e.injective h12
    · intro j hj; refine ⟨e.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E] at hj ⊢; simpa using hj
  have hsum : ∑ i : Fin s, (if (E ω) i then (h' ∘ e) i else (h ∘ e) i) =
      ∑ i : Fin s, (if ω i then h' i else h i) := by
    exact Equiv.sum_comp e (fun j => if ω j then h' j else h j)
  rw [hcard, hsum]

lemma deltaPrimeVec_append {k m : ℕ} (h₁ h₁' : Fin k → ℤ) (h₂ h₂' : Fin m → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaPrimeVec (Fin.append h₁ h₂) (Fin.append h₁' h₂') f x =
      deltaPrimeVec h₁ h₁' (deltaPrimeVec h₂ h₂' f) x := by
  rw [deltaPrimeVec_eq_prod, deltaPrimeVec_eq_prod]
  simp_rw [deltaPrimeVec_eq_prod, conjPow_prod]
  let E : (Fin (k + m) → Bool) ≃ (Fin k → Bool) × (Fin m → Bool) :=
    { toFun := fun ω => (fun i => ω (Fin.castAdd m i), fun j => ω (Fin.natAdd k j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun ω => by
        ext i
        cases i using Fin.addCases with
        | left j => simp [Fin.append_left]
        | right j => simp [Fin.append_right]
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  rw [← Equiv.prod_comp E.symm, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun ω₁ _ => Finset.prod_congr rfl fun ω₂ _ => ?_
  dsimp only [E, Equiv.coe_fn_symm_mk]
  rw [← conjPow_add]
  have hcard : boolWeight (Fin.append ω₁ ω₂) = boolWeight ω₁ + boolWeight ω₂ := by
    unfold boolWeight
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin k => ω₁ i = true)).map (Fin.castAddEmb m))
        ((Finset.univ.filter (fun j : Fin m => ω₂ j = true)).map (Fin.natAddEmb k)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castAddEmb_apply, Fin.natAddEmb_apply] at ha hb
      rcases ha with ⟨i, _, rfl⟩
      rcases hb with ⟨j, _, hjeq⟩
      have h1 : (Fin.castAdd m i).val < k := i.isLt
      have h2 : k ≤ (Fin.natAdd k j).val := Nat.le_add_right k j.val
      omega
    have hunion : Finset.univ.filter (fun i : Fin (k + m) => Fin.append ω₁ ω₂ i = true) =
        ((Finset.univ.filter (fun i : Fin k => ω₁ i = true)).map (Fin.castAddEmb m)) ∪
        ((Finset.univ.filter (fun j : Fin m => ω₂ j = true)).map (Fin.natAddEmb k)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      cases a using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        constructor
        · intro h; left; exact ⟨i, h, rfl⟩
        · rintro (⟨i', hi', heq⟩ | ⟨j, _, heq⟩)
          · have : i' = i := Fin.castAdd_injective _ _ heq
            subst this; exact hi'
          · have h1 : (Fin.castAdd m i).val < k := i.isLt
            have h2 : k ≤ (Fin.natAdd k j).val := Nat.le_add_right k j.val
            omega
      | right j =>
        simp only [Fin.append_right]
        constructor
        · intro h; right; exact ⟨j, h, rfl⟩
        · rintro (⟨i, _, heq⟩ | ⟨j', hj', heq⟩)
          · have h1 : (Fin.castAdd m i).val < k := i.isLt
            have h2 : k ≤ (Fin.natAdd k j).val := Nat.le_add_right k j.val
            omega
          · have : j' = j := Fin.natAdd_injective _ _ heq
            subst this; exact hj'
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hsum : x + ∑ i : Fin (k + m), (if Fin.append ω₁ ω₂ i then Fin.append h₁' h₂' i else Fin.append h₁ h₂ i) =
      x + (∑ i : Fin k, if ω₁ i then h₁' i else h₁ i) +
      ∑ j : Fin m, if ω₂ j then h₂' j else h₂ j := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    ring
  rw [hcard, hsum]

lemma deltaPrimeVec_comm {k m : ℕ} (h₁ h₁' : Fin k → ℤ) (h₂ h₂' : Fin m → ℤ) (f : ℤ → ℂ) (x : ℤ) :
    deltaPrimeVec h₁ h₁' (deltaPrimeVec h₂ h₂' f) x =
      deltaPrimeVec h₂ h₂' (deltaPrimeVec h₁ h₁' f) x := by
  rw [deltaPrimeVec_eq_prod, deltaPrimeVec_eq_prod]
  simp_rw [deltaPrimeVec_eq_prod, conjPow_prod]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun ω₂ _ => Finset.prod_congr rfl fun ω₁ _ => ?_
  rw [← conjPow_add, ← conjPow_add, add_comm]
  congr 2
  ring

/-! ## Section 3: Probability Direction Weights (`DirWeight`) -/

structure DirWeight where
  supp : Finset ℤ
  w : ℤ → ℝ
  nonneg : ∀ x, 0 ≤ w x
  zero_of_not_mem : ∀ x, x ∉ supp → w x = 0
  sum_eq_one : ∑ x ∈ supp, w x = 1

namespace DirWeight

lemma supp_nonempty (μ : DirWeight) : μ.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := μ.sum_eq_one
  rw [h, Finset.sum_empty] at this
  linarith

lemma sum_subset (μ : DirWeight) {S : Finset ℤ} (hS : μ.supp ⊆ S) (g : ℤ → ℂ) :
    ∑ x ∈ S, (μ.w x : ℂ) * g x = ∑ x ∈ μ.supp, (μ.w x : ℂ) * g x := by
  symm
  refine Finset.sum_subset hS fun x _ hx => ?_
  rw [μ.zero_of_not_mem x hx, Complex.ofReal_zero, zero_mul]

lemma sum_subset_real (μ : DirWeight) {S : Finset ℤ} (hS : μ.supp ⊆ S) (g : ℤ → ℝ) :
    ∑ x ∈ S, μ.w x * g x = ∑ x ∈ μ.supp, μ.w x * g x := by
  symm
  refine Finset.sum_subset hS fun x _ hx => ?_
  rw [μ.zero_of_not_mem x hx, zero_mul]

noncomputable def unif (S : Finset ℤ) (hS : S.Nonempty) : DirWeight where
  supp := S
  w := fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
  nonneg := fun x => by
    split_ifs
    · positivity
    · exact le_rfl
  zero_of_not_mem := fun x hx => by simp only [eq_false hx, ↓reduceIte]
  sum_eq_one := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    calc ∑ x ∈ S, (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0)
        = ∑ x ∈ S, (1 : ℝ) / (S.card : ℝ) :=
            Finset.sum_congr rfl fun x hx => by simp only [eq_true hx, ↓reduceIte]
      _ = (S.card : ℝ) * ((1 : ℝ) / (S.card : ℝ)) := by simp
      _ = 1 := mul_one_div_cancel hpos

noncomputable def unifIcc (a b : ℤ) (hab : a ≤ b) : DirWeight :=
  unif (Finset.Icc a b) ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

noncomputable def unifSymm (H : ℕ) : DirWeight :=
  unifIcc (-(H : ℤ)) (H : ℤ) (by omega)

noncomputable def map (φ : ℤ → ℤ) (μ : DirWeight) : DirWeight where
  supp := μ.supp.image φ
  w := fun z => ∑ x ∈ μ.supp.filter (fun x => φ x = z), μ.w x
  nonneg := fun z => Finset.sum_nonneg fun x _ => μ.nonneg x
  zero_of_not_mem := fun z hz => by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    exact absurd (Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩) hz
  sum_eq_one := by
    rw [Finset.sum_fiberwise_of_maps_to (g := φ) (fun x hx => Finset.mem_image_of_mem φ hx)]
    exact μ.sum_eq_one

lemma sum_map (φ : ℤ → ℤ) (μ : DirWeight) (g : ℤ → ℂ) :
    ∑ z ∈ (μ.map φ).supp, ((μ.map φ).w z : ℂ) * g z =
      ∑ x ∈ μ.supp, (μ.w x : ℂ) * g (φ x) := by
  dsimp only [map]
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  have h1 :
      ∑ z ∈ μ.supp.image φ, ∑ x ∈ μ.supp.filter (fun x => φ x = z), (μ.w x : ℂ) * g z =
      ∑ z ∈ μ.supp.image φ, ∑ x ∈ μ.supp.filter (fun x => φ x = z), (μ.w x : ℂ) * g (φ x) :=
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x hx => by
      rw [(Finset.mem_filter.mp hx).2]
  rw [h1, Finset.sum_fiberwise_of_maps_to (g := φ) (fun x hx => Finset.mem_image_of_mem φ hx)]

noncomputable def scale (c : ℤ) (μ : DirWeight) : DirWeight :=
  μ.map (fun x => c * x)

noncomputable def neg (μ : DirWeight) : DirWeight :=
  μ.map (fun x => -x)

noncomputable def add (μ ν : DirWeight) : DirWeight where
  supp := (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2)
  w := fun z => ∑ p ∈ (μ.supp ×ˢ ν.supp).filter (fun p => p.1 + p.2 = z), μ.w p.1 * ν.w p.2
  nonneg := fun z => Finset.sum_nonneg fun p _ => mul_nonneg (μ.nonneg p.1) (ν.nonneg p.2)
  zero_of_not_mem := fun z hz => by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_filter] at hp
    exact absurd (Finset.mem_image.mpr ⟨p, hp.1, hp.2⟩) hz
  sum_eq_one := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 + p.2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    rw [Finset.sum_product, ← Finset.sum_mul_sum, μ.sum_eq_one, ν.sum_eq_one, mul_one]

lemma sum_add (μ ν : DirWeight) (g : ℤ → ℂ) :
    ∑ z ∈ (μ.add ν).supp, ((μ.add ν).w z : ℂ) * g z =
      ∑ x ∈ μ.supp, ∑ y ∈ ν.supp, (μ.w x : ℂ) * (ν.w y : ℂ) * g (x + y) := by
  dsimp only [add]
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  have h1 :
      ∑ z ∈ (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2),
        ∑ p ∈ (μ.supp ×ˢ ν.supp).filter (fun p => p.1 + p.2 = z), ((μ.w p.1 * ν.w p.2 : ℝ) : ℂ) * g z =
      ∑ z ∈ (μ.supp ×ˢ ν.supp).image (fun p => p.1 + p.2),
        ∑ p ∈ (μ.supp ×ˢ ν.supp).filter (fun p => p.1 + p.2 = z), ((μ.w p.1 * ν.w p.2 : ℝ) : ℂ) * g (p.1 + p.2) :=
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun p hp => by
      rw [(Finset.mem_filter.mp hp).2]
  rw [h1, Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 + p.2)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.ofReal_mul]

noncomputable def sub (μ ν : DirWeight) : DirWeight :=
  μ.add ν.neg

lemma sum_sub (μ ν : DirWeight) (g : ℤ → ℂ) :
    ∑ z ∈ (μ.sub ν).supp, ((μ.sub ν).w z : ℂ) * g z =
      ∑ x ∈ μ.supp, ∑ y ∈ ν.supp, (μ.w x : ℂ) * (ν.w y : ℂ) * g (x - y) := by
  unfold sub
  rw [sum_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simpa [neg, sub_eq_add_neg] using ν.sum_map (fun y => -y) (fun z => g (x + z))

noncomputable def fejer (μ : DirWeight) : DirWeight :=
  μ.sub μ

end DirWeight

/-! ## Section 4: Box Moments, Box Inner Products, and Gowers–Cauchy–Schwarz -/

/-- Finite-support predicate for `f : ℤ → ℂ`. -/
def SupportedOn (B : Finset ℤ) (f : ℤ → ℂ) : Prop :=
  ∀ x : ℤ, x ∉ B → f x = 0

lemma supportedOn_deltaPrimeVec {s : ℕ} {B : Finset ℤ} {f : ℤ → ℂ} (hf : SupportedOn B f)
    (h h' : Fin s → ℤ) :
    SupportedOn (B.image (fun y => y - ∑ i : Fin s, h i)) (deltaPrimeVec h h' f) := by
  intro x hx
  rw [deltaPrimeVec_eq_prod]
  have hmem : x + ∑ i : Fin s, h i ∉ B := by
    intro hB
    apply hx
    exact Finset.mem_image.mpr ⟨x + ∑ i : Fin s, h i, hB, by ring⟩
  refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
  have hcard : boolWeight (fun _ : Fin s => false) = 0 := by
    unfold boolWeight; simp
  simp only [hcard, conjPow_zero, Bool.false_eq_true, ↓reduceIte]
  exact hf _ hmem

lemma summable_of_supportedOn {B : Finset ℤ} {f : ℤ → ℂ} (hf : SupportedOn B f) :
    Summable f :=
  summable_of_ne_finset_zero (s := B) (fun x hx => hf x hx)

noncomputable def boxPow {s : ℕ} (μ : Fin s → DirWeight) (f : ℤ → ℂ) : ℂ :=
  ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
  ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
    ((∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) : ℝ) : ℂ) *
      ∑' x : ℤ, deltaPrimeVec h h' f x

noncomputable def boxPowR {s : ℕ} (μ : Fin s → DirWeight) (f : ℤ → ℂ) : ℝ :=
  (boxPow μ f).re

noncomputable def boxInner {s : ℕ} (μ : Fin s → DirWeight) (f : (Fin s → Bool) → ℤ → ℂ) : ℂ :=
  ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
  ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
    ((∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) : ℝ) : ℂ) *
      ∑' x : ℤ, ∏ ω : Fin s → Bool,
        conjPow (boolWeight ω) (f ω (x + ∑ i : Fin s, if ω i then h' i else h i))

lemma boxInner_const {s : ℕ} (μ : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxInner μ (fun _ => f) = boxPow μ f := by
  unfold boxInner boxPow
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  congr 1
  refine tsum_congr fun x => ?_
  exact (deltaPrimeVec_eq_prod h h' f x).symm

/-- Inductive formula for `boxPow` when splitting `Fin (k + m)` into `Fin k` and `Fin m`. -/
lemma boxPow_append {k m : ℕ} (μ : Fin k → DirWeight) (ν : Fin m → DirWeight) (f : ℤ → ℂ) :
    boxPow (Fin.append μ ν) f =
      ∑ h₁ ∈ Fintype.piFinset (fun i => (μ i).supp),
      ∑ h₁' ∈ Fintype.piFinset (fun i => (μ i).supp),
        ((∏ i : Fin k, (μ i).w (h₁ i) * (μ i).w (h₁' i) : ℝ) : ℂ) *
          boxPow ν (deltaPrimeVec h₁ h₁' f) := by
  unfold boxPow
  let E : (Fin (k + m) → ℤ) ≃ (Fin k → ℤ) × (Fin m → ℤ) :=
    { toFun := fun v => (fun i => v (Fin.castAdd m i), fun j => v (Fin.natAdd k j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun v => by
        ext i; cases i using Fin.addCases with
        | left j => simp [Fin.append_left]
        | right j => simp [Fin.append_right]
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  have hpi : Fintype.piFinset (fun i : Fin (k + m) => (Fin.append μ ν i).supp) =
      (Fintype.piFinset (fun i : Fin k => (μ i).supp) ×ˢ
       Fintype.piFinset (fun j : Fin m => (ν j).supp)).map E.symm.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product,
      Equiv.toEmbedding_apply]
    constructor
    · intro hv
      refine ⟨E v, ⟨fun i => ?_, fun j => ?_⟩, E.symm_apply_apply v⟩
      · simpa [E, Fin.append_left] using hv (Fin.castAdd m i)
      · simpa [E, Fin.append_right] using hv (Fin.natAdd k j)
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ i
      cases i using Fin.addCases with
      | left j => simpa [E, Fin.append_left] using ha j
      | right j => simpa [E, Fin.append_right] using hb j
  rw [hpi, Finset.sum_map]
  simp_rw [Finset.sum_map, Finset.sum_product]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext h₁
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₁' _ => ?_
  refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₂' _ => ?_
  dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Complex.ofReal_mul]
  have hdp : ∀ x : ℤ,
      deltaPrimeVec (Fin.append h₁ h₂) (Fin.append h₁' h₂') f x =
      deltaPrimeVec h₂ h₂' (deltaPrimeVec h₁ h₁' f) x := fun x => by
    rw [deltaPrimeVec_append, deltaPrimeVec_comm]
  simp_rw [hdp]
  ring

/-- Permutation invariance of `boxPow`. -/
lemma boxPow_perm {s : ℕ} (e : Fin s ≃ Fin s) (μ : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxPow (μ ∘ e) f = boxPow μ f := by
  unfold boxPow
  let E : (Fin s → ℤ) ≃ (Fin s → ℤ) :=
    { toFun := fun v => v ∘ e.symm
      invFun := fun v => v ∘ e
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  have hpi : Fintype.piFinset (fun i : Fin s => ((μ ∘ e) i).supp) =
      (Fintype.piFinset (fun i : Fin s => (μ i).supp)).map E.symm.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply, Function.comp_apply]
    constructor
    · intro hv
      refine ⟨E v, fun i => ?_, E.symm_apply_apply v⟩
      simpa [E] using hv (e.symm i)
    · rintro ⟨u, hu, rfl⟩ i
      exact hu (e i)
  rw [hpi, Finset.sum_map]
  simp_rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk, Function.comp_apply]
  have hprod : (∏ i : Fin s, (μ (e i)).w (h (e i)) * (μ (e i)).w (h' (e i))) =
      ∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) :=
    Equiv.prod_comp e (fun i => (μ i).w (h i) * (μ i).w (h' i))
  rw [hprod]
  congr 1
  refine tsum_congr fun x => deltaPrimeVec_comp_equiv e h h' f x

/-- `s = 1` box moment equals `∑' x, ‖∑ h, μ.w h * f (x + h)‖²`, hence real and nonnegative. -/
lemma boxPow_one_eq_norm_sq {B : Finset ℤ} (μ : DirWeight) {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPow (fun _ : Fin 1 => μ) f =
      ∑' x : ℤ, ((‖∑ h ∈ μ.supp, (μ.w h : ℂ) * f (x + h)‖ ^ 2 : ℝ) : ℂ) := by
  unfold boxPow
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hpi : Fintype.piFinset (fun _ : Fin 1 => μ.supp) = μ.supp.map e.symm.toEmbedding := by
    ext v
    simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro hv; exact ⟨v 0, hv 0, by ext i; fin_cases i; rfl⟩
    · rintro ⟨a, ha, rfl⟩ i; fin_cases i; exact ha
  rw [hpi, Finset.sum_map]
  simp_rw [Finset.sum_map, Equiv.toEmbedding_apply, Fin.prod_univ_one]
  have hdp : ∀ a b x : ℤ,
      deltaPrimeVec (e.symm a) (e.symm b) f x = f (x + a) * star (f (x + b)) := by
    intro a b x
    simp [deltaPrimeVec, deltaPrime1, e, Equiv.funUnique]
  have he0 : ∀ a : ℤ, e.symm a 0 = a := fun a => rfl
  simp_rw [he0, hdp]
  have hsumm : ∀ a b : ℤ, Summable (fun x : ℤ =>
      ((μ.w a * μ.w b : ℝ) : ℂ) * (f (x + a) * star (f (x + b)))) := by
    intro a b
    refine summable_of_ne_finset_zero (s := B.image (fun y => y - a)) fun x hx => ?_
    have hmem : x + a ∉ B := fun hB => hx (Finset.mem_image.mpr ⟨x + a, hB, by ring⟩)
    rw [hf _ hmem, zero_mul, mul_zero]
  simp_rw [← tsum_mul_left]
  have hinner : ∀ a : ℤ,
      ∑ b ∈ μ.supp, ∑' x : ℤ, ((μ.w a * μ.w b : ℝ) : ℂ) * (f (x + a) * star (f (x + b))) =
      ∑' x : ℤ, ∑ b ∈ μ.supp, ((μ.w a * μ.w b : ℝ) : ℂ) * (f (x + a) * star (f (x + b))) :=
    fun a => (Summable.tsum_finsetSum (fun b _ => hsumm a b)).symm
  simp_rw [hinner]
  rw [← Summable.tsum_finsetSum (fun a _ => summable_sum fun b _ => hsumm a b)]
  refine tsum_congr fun x => ?_
  have hmul : (∑ a ∈ μ.supp, ∑ b ∈ μ.supp, ((μ.w a * μ.w b : ℝ) : ℂ) * (f (x + a) * star (f (x + b)))) =
      (∑ a ∈ μ.supp, (μ.w a : ℂ) * f (x + a)) * star (∑ b ∈ μ.supp, (μ.w b : ℂ) * f (x + b)) := by
    rw [Complex.star_def, map_sum (starRingEnd ℂ), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_mul, map_mul, Complex.conj_ofReal, ← Complex.star_def]
    ring
  rw [hmul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For `s ≥ 1` and finitely supported `f`, `boxPow μ f` is real and nonnegative. -/
lemma boxPow_real_nonneg {s : ℕ} (hs : 1 ≤ s) {B : Finset ℤ} (μ : Fin s → DirWeight)
    {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPow μ f = (boxPowR μ f : ℂ) ∧ 0 ≤ boxPowR μ f := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  let μ₁ : Fin k → DirWeight := fun i => μ (Fin.castAdd 1 i)
  let μ₂ : Fin 1 → DirWeight := fun j => μ (Fin.natAdd k j)
  have heq : Fin.append μ₁ μ₂ = μ := by
    ext i; cases i using Fin.addCases with
    | left j => simp [μ₁, Fin.append_left]
    | right j => simp [μ₂, Fin.append_right]
  rw [← heq, boxPow_append]
  have hterm : ∀ h₁ h₁' : Fin k → ℤ,
      ∃ r : ℝ, 0 ≤ r ∧ boxPow μ₂ (deltaPrimeVec h₁ h₁' f) = (r : ℂ) := by
    intro h₁ h₁'
    have hμ₂ : μ₂ = fun _ : Fin 1 => μ₂ 0 := by ext j; fin_cases j; rfl
    rw [hμ₂, boxPow_one_eq_norm_sq (μ₂ 0) (supportedOn_deltaPrimeVec hf h₁ h₁')]
    have hfs : Summable (fun x : ℤ => ‖∑ h ∈ (μ₂ 0).supp, ((μ₂ 0).w h : ℂ) * deltaPrimeVec h₁ h₁' f (x + h)‖ ^ 2) := by
      refine summable_of_ne_finset_zero
        (s := ((B.image (fun y => y - ∑ i : Fin k, h₁ i)) ×ˢ (μ₂ 0).supp).image (fun p => p.1 - p.2))
        fun x hx => ?_
      have hz : ∑ h ∈ (μ₂ 0).supp, ((μ₂ 0).w h : ℂ) * deltaPrimeVec h₁ h₁' f (x + h) = 0 := by
        refine Finset.sum_eq_zero fun h hh => ?_
        have hnot : x + h ∉ B.image (fun y => y - ∑ i : Fin k, h₁ i) := fun hmem =>
          hx (Finset.mem_image.mpr ⟨(x + h, h), Finset.mem_product.mpr ⟨hmem, hh⟩, by ring⟩)
        rw [supportedOn_deltaPrimeVec hf h₁ h₁' (x + h) hnot, mul_zero]
      rw [hz, norm_zero, zero_pow (by norm_num)]
    refine ⟨∑' x : ℤ, ‖∑ h ∈ (μ₂ 0).supp, ((μ₂ 0).w h : ℂ) * deltaPrimeVec h₁ h₁' f (x + h)‖ ^ 2,
      tsum_nonneg fun _ => sq_nonneg _, ?_⟩
    exact (Complex.ofReal_tsum _).symm
  choose r hr_nonneg hr_eq using hterm
  have htotal :
      ∑ h₁ ∈ Fintype.piFinset (fun i => (μ₁ i).supp),
      ∑ h₁' ∈ Fintype.piFinset (fun i => (μ₁ i).supp),
        ((∏ i : Fin k, (μ₁ i).w (h₁ i) * (μ₁ i).w (h₁' i) : ℝ) : ℂ) *
          boxPow μ₂ (deltaPrimeVec h₁ h₁' f) =
      ((∑ h₁ ∈ Fintype.piFinset (fun i => (μ₁ i).supp),
        ∑ h₁' ∈ Fintype.piFinset (fun i => (μ₁ i).supp),
          (∏ i : Fin k, (μ₁ i).w (h₁ i) * (μ₁ i).w (h₁' i)) * r h₁ h₁' : ℝ) : ℂ) := by
    simp_rw [hr_eq, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hnonneg : 0 ≤
      ∑ h₁ ∈ Fintype.piFinset (fun i => (μ₁ i).supp),
      ∑ h₁' ∈ Fintype.piFinset (fun i => (μ₁ i).supp),
        (∏ i : Fin k, (μ₁ i).w (h₁ i) * (μ₁ i).w (h₁' i)) * r h₁ h₁' :=
    Finset.sum_nonneg fun h₁ _ => Finset.sum_nonneg fun h₁' _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg ((μ₁ i).nonneg _) ((μ₁ i).nonneg _))
        (hr_nonneg h₁ h₁')
  unfold boxPowR
  rw [boxPow_append, htotal, Complex.ofReal_re]
  exact ⟨rfl, hnonneg⟩

lemma boxPowR_nonneg {s : ℕ} (hs : 1 ≤ s) {B : Finset ℤ} (μ : Fin s → DirWeight)
    {f : ℤ → ℂ} (hf : SupportedOn B f) : 0 ≤ boxPowR μ f :=
  (boxPow_real_nonneg hs μ hf).2

lemma boxPowR_perm {s : ℕ} (e : Fin s ≃ Fin s) (μ : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxPowR (μ ∘ e) f = boxPowR μ f := by
  unfold boxPowR
  rw [boxPow_perm]

lemma boxPowR_append {k m : ℕ} (μ : Fin k → DirWeight) (ν : Fin m → DirWeight) (f : ℤ → ℂ) :
    boxPowR (Fin.append μ ν) f =
      ∑ h₁ ∈ Fintype.piFinset (fun i => (μ i).supp),
      ∑ h₁' ∈ Fintype.piFinset (fun i => (μ i).supp),
        (∏ i : Fin k, (μ i).w (h₁ i) * (μ i).w (h₁' i)) *
          boxPowR ν (deltaPrimeVec h₁ h₁' f) := by
  unfold boxPowR
  rw [boxPow_append]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Monotonicity of box norms (`KKL Lemma 3.3 (3)`): adding one direction `ν`. -/
lemma boxPowR_snoc_ge {s : ℕ} (hs : 1 ≤ s) {B : Finset ℤ} (μ : Fin s → DirWeight) (ν : DirWeight)
    {f : ℤ → ℂ} (hf : SupportedOn B f) (C : ℝ) (_hC : 0 < C)
    (hcard : (((B ×ˢ ν.supp).image (fun p => p.1 - p.2)).card : ℝ) ≤ C * (B.card : ℝ)) :
    (boxPowR μ f) ^ 2 ≤ C * (B.card : ℝ) * boxPowR (Fin.append μ (fun _ : Fin 1 => ν)) f := by
  let S : Finset ℤ := (B ×ˢ ν.supp).image (fun p => p.1 - p.2)
  -- Express boxPowR μ f by shifting inside ν and applying Cauchy–Schwarz
  have hshift : boxPow μ f =
      ∑ h ∈ Fintype.piFinset (fun i => (μ i).supp),
      ∑ h' ∈ Fintype.piFinset (fun i => (μ i).supp),
        ((∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) : ℝ) : ℂ) *
          ∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a) := by
    unfold boxPow
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
    congr 1
    have hsum1 : ∑ a ∈ ν.supp, (ν.w a : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, ν.sum_eq_one, Complex.ofReal_one]
    have hsumm : ∀ a : ℤ, Summable (fun x : ℤ => (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)) := by
      intro a
      refine summable_of_ne_finset_zero
        (s := (B.image (fun y => y - ∑ i : Fin s, h i)).image (fun y => y - a)) fun x hx => ?_
      have hnot : x + a ∉ B.image (fun y => y - ∑ i : Fin s, h i) := fun hmem =>
        hx (Finset.mem_image.mpr ⟨x + a, hmem, by ring⟩)
      rw [supportedOn_deltaPrimeVec hf h h' (x + a) hnot, mul_zero]
    rw [Summable.tsum_finsetSum (fun a _ => hsumm a)]
    calc ∑' x : ℤ, deltaPrimeVec h h' f x
        = 1 * ∑' x : ℤ, deltaPrimeVec h h' f x := (one_mul _).symm
      _ = (∑ a ∈ ν.supp, (ν.w a : ℂ)) * ∑' x : ℤ, deltaPrimeVec h h' f x := by rw [hsum1]
      _ = ∑ a ∈ ν.supp, (ν.w a : ℂ) * ∑' x : ℤ, deltaPrimeVec h h' f x := Finset.sum_mul _ _ _
      _ = ∑ a ∈ ν.supp, ∑' x : ℤ, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← tsum_mul_left]
          exact (Equiv.tsum_eq (Equiv.addRight a)
            (fun y => (ν.w a : ℂ) * deltaPrimeVec h h' f y)).symm
  -- Support of `x ↦ ∑ a ∈ ν.supp, ν.w a * deltaPrimeVec h h' f (x + a)` is contained in `S - ∑ h`
  have hsupp : ∀ h h' : Fin s → ℤ,
      SupportedOn (S.image (fun y => y - ∑ i : Fin s, h i))
        (fun x => ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)) := by
    intro h h' x hx
    refine Finset.sum_eq_zero fun a ha => ?_
    have hnot : x + a + ∑ i : Fin s, h i ∉ B := by
      intro hB
      apply hx
      have hS : x + ∑ i : Fin s, h i ∈ S :=
        Finset.mem_image.mpr ⟨(x + a + ∑ i : Fin s, h i, a), Finset.mem_product.mpr ⟨hB, ha⟩, by ring⟩
      exact Finset.mem_image.mpr ⟨x + ∑ i : Fin s, h i, hS, by ring⟩
    have hnot' : x + a ∉ B.image (fun y => y - ∑ i : Fin s, h i) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have : y = x + a + ∑ i : Fin s, h i := by linarith
      rw [← this] at hnot
      exact hnot hy
    rw [supportedOn_deltaPrimeVec hf h h' (x + a) hnot', mul_zero]
  -- Bound `boxPowR μ f = ‖boxPow μ f‖` via triangle inequality + CS
  have hre_eq : (boxPowR μ f) ^ 2 = ‖boxPow μ f‖ ^ 2 := by
    have ⟨hreal, hnn⟩ := boxPow_real_nonneg hs μ hf
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hre_eq, hshift]
  -- First apply triangle inequality + CS over `(h, h')`
  let P := Fintype.piFinset (fun i : Fin s => (μ i).supp)
  have hPsum : ∑ h ∈ P, ∑ h' ∈ P, ∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) = 1 := by
    have h1 : ∀ (h : Fin s → ℤ), ∑ h' ∈ P, ∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) =
        (∏ i : Fin s, (μ i).w (h i)) * ∑ h' ∈ P, ∏ i : Fin s, (μ i).w (h' i) := by
      intro h
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [Finset.prod_mul_distrib]
    simp_rw [h1, ← Finset.sum_mul]
    have hprod1 : ∑ h ∈ P, ∏ i : Fin s, (μ i).w (h i) = 1 := by
      have hfactor : ∀ (k : ℕ) (S : Fin k → Finset ℤ) (g : Fin k → ℤ → ℝ),
          ∑ h ∈ Fintype.piFinset S, ∏ i : Fin k, g i (h i) = ∏ i : Fin k, ∑ a ∈ S i, g i a := by
        intro k
        induction k with
        | zero =>
          intro S g
          have hpi0 : Fintype.piFinset S = {Fin.elim0} := by
            ext v; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
            exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
          rw [hpi0, Finset.sum_singleton, Fin.prod_univ_zero, Fin.prod_univ_zero]
        | succ k ih =>
          intro S g
          let E : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
            { toFun := fun v => (v 0, Fin.tail v)
              invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
              left_inv := fun v => by ext i; cases i using Fin.cases <;> rfl
              right_inv := fun ⟨a, t⟩ => by ext <;> rfl }
          have hpi : Fintype.piFinset S =
              (S 0 ×ˢ Fintype.piFinset (fun i : Fin k => S i.succ)).map E.symm.toEmbedding := by
            ext v
            simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
            constructor
            · intro hv; exact ⟨E v, ⟨hv 0, fun i => hv i.succ⟩, E.symm_apply_apply v⟩
            · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ i
              cases i using Fin.cases with
              | zero => exact ha
              | succ j => exact ht j
          rw [hpi, Finset.sum_map, Finset.sum_product, Fin.prod_univ_succ, ← ih (fun i => S i.succ) (fun i => g i.succ)]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfactor]
      exact Finset.prod_eq_one fun i _ => (μ i).sum_eq_one
    rw [hprod1, one_mul]
  have hstep1 : ‖∑ h ∈ P, ∑ h' ∈ P,
      ((∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) : ℝ) : ℂ) *
        ∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 ≤
      ∑ h ∈ P, ∑ h' ∈ P,
        (∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i)) *
          ‖∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 := by
    have h := norm_sum_sq_le_of_prob (P ×ˢ P)
      (fun p => ∏ i : Fin s, (μ i).w (p.1 i) * (μ i).w (p.2 i))
      (fun p _ => Finset.prod_nonneg fun i _ => mul_nonneg ((μ i).nonneg _) ((μ i).nonneg _))
      (by rw [Finset.sum_product]; exact hPsum)
      (fun p => ∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec p.1 p.2 f (x + a))
    simpa only [Finset.sum_product] using h
  -- For each `(h, h')`, CS over `x ∈ S.image (· - ∑ h)`
  have hstep2 : ∀ h h' : Fin s → ℤ,
      ‖∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 ≤
        (S.card : ℝ) * boxPowR (fun _ : Fin 1 => ν) (deltaPrimeVec h h' f) := by
    intro h h'
    let Sh := S.image (fun y => y - ∑ i : Fin s, h i)
    have htsum : ∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a) =
        ∑ x ∈ Sh, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a) :=
      tsum_eq_sum fun x hx => hsupp h h' x hx
    rw [htsum]
    have hcs := norm_sum_mul_sq_le Sh (fun _ => 1) (fun _ _ => zero_le_one)
      (fun x => ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)) (fun _ => 1)
    simp only [Complex.ofReal_one, one_mul, star_one, mul_one, norm_one, one_pow,
      Finset.sum_const, nsmul_eq_mul] at hcs
    have hShcard : (Sh.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hbox1 : boxPowR (fun _ : Fin 1 => ν) (deltaPrimeVec h h' f) =
        ∑ x ∈ Sh, ‖∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 := by
      unfold boxPowR
      rw [boxPow_one_eq_norm_sq ν (supportedOn_deltaPrimeVec hf h h')]
      rw [tsum_eq_sum (s := Sh)]
      · simp only [Complex.re_sum, Complex.ofReal_re]
      · intro x hx
        have hx0 := hsupp h h' x hx
        dsimp only at hx0
        rw [hx0, norm_zero, zero_pow (by norm_num), Complex.ofReal_zero]
    rw [hbox1]
    calc ‖∑ x ∈ Sh, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2
        ≤ (∑ x ∈ Sh, ‖∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2) * (Sh.card : ℝ) := hcs
      _ = (Sh.card : ℝ) * ∑ x ∈ Sh, ‖∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 := mul_comm _ _
      _ ≤ (S.card : ℝ) * ∑ x ∈ Sh, ‖∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hShcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcomb : ∑ h ∈ P, ∑ h' ∈ P,
      (∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i)) *
        ‖∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2 ≤
      (S.card : ℝ) * boxPowR (Fin.append μ (fun _ : Fin 1 => ν)) f := by
    rw [boxPowR_append, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h' _ => ?_
    have hw : 0 ≤ ∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i) :=
      Finset.prod_nonneg fun i _ => mul_nonneg ((μ i).nonneg _) ((μ i).nonneg _)
    calc (∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i)) *
          ‖∑' x : ℤ, ∑ a ∈ ν.supp, (ν.w a : ℂ) * deltaPrimeVec h h' f (x + a)‖ ^ 2
        ≤ (∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i)) *
          ((S.card : ℝ) * boxPowR (fun _ : Fin 1 => ν) (deltaPrimeVec h h' f)) :=
          mul_le_mul_of_nonneg_left (hstep2 h h') hw
      _ = (S.card : ℝ) * ((∏ i : Fin s, (μ i).w (h i) * (μ i).w (h' i)) *
          boxPowR (fun _ : Fin 1 => ν) (deltaPrimeVec h h' f)) := by ring
  refine hstep1.trans (hcomb.trans ?_)
  exact mul_le_mul_of_nonneg_right hcard (boxPowR_nonneg (by omega) _ hf)

/-- Enlarging direction weights (`KKL Lemma 3.3 (4)`): if `s ≥ 2` and `(μ i).w x ≤ K i * (ν i).w x`. -/
lemma boxPowR_enlarge {s : ℕ} (hs : 2 ≤ s) {B : Finset ℤ}
    (μ ν : Fin s → DirWeight) (K : Fin s → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hle : ∀ i x, (μ i).w x ≤ K i * (ν i).w x)
    {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPowR μ f ≤ (∏ i : Fin s, (K i) ^ 2) * boxPowR ν f := by
  -- Prove single-coordinate enlargement first, then iterate over all `s` coordinates
  have hsingle : ∀ (i₀ : Fin s) (α β : Fin s → DirWeight) (c : ℝ), 0 ≤ c →
      (∀ x, (α i₀).w x ≤ c * (β i₀).w x) →
      (∀ i, i ≠ i₀ → α i = β i) →
      boxPowR α f ≤ c ^ 2 * boxPowR β f := by
    intro i₀ α β c hc hle0 hrest
    obtain ⟨m, hm⟩ : ∃ m, s = 1 + m := ⟨s - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    subst hm
    -- Permute `i₀` to `0`
    let e : Fin (1 + m) ≃ Fin (1 + m) := Equiv.swap 0 i₀
    rw [← boxPowR_perm e α f, ← boxPowR_perm e β f]
    let α₁ : Fin 1 → DirWeight := fun _ => (α ∘ e) 0
    let α₂ : Fin m → DirWeight := fun j => (α ∘ e) (Fin.natAdd 1 j)
    let β₁ : Fin 1 → DirWeight := fun _ => (β ∘ e) 0
    let β₂ : Fin m → DirWeight := fun j => (β ∘ e) (Fin.natAdd 1 j)
    have hα : Fin.append α₁ α₂ = α ∘ e := by
      ext i; cases i using Fin.addCases with
      | left j =>
        fin_cases j
        rw [Fin.append_left]
        exact congrArg (α ∘ e) (Fin.ext rfl)
      | right j => simp [α₂, Fin.append_right]
    have hβ : Fin.append β₁ β₂ = β ∘ e := by
      ext i; cases i using Fin.addCases with
      | left j =>
        fin_cases j
        rw [Fin.append_left]
        exact congrArg (β ∘ e) (Fin.ext rfl)
      | right j => simp [β₂, Fin.append_right]
    have h2eq : α₂ = β₂ := by
      ext j
      simp only [α₂, β₂, Function.comp_apply]
      apply hrest
      intro heq
      have : e (Fin.natAdd 1 j) = e 0 := by rw [heq]; simp [e]
      have h0 : Fin.natAdd 1 j = (0 : Fin (1 + m)) := e.injective this
      have := congrArg Fin.val h0
      simp at this
    rw [← hα, ← hβ, boxPowR_append, boxPowR_append, h2eq]
    -- Convert sums over `Fin 1 → ℤ` to `ℤ` over union `S = (α₁ 0).supp ∪ (β₁ 0).supp`
    let e1 : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
    have hpi : ∀ (w : Fin 1 → DirWeight),
        Fintype.piFinset (fun i : Fin 1 => (w i).supp) = (w 0).supp.map e1.symm.toEmbedding := by
      intro w; ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hv; exact ⟨v 0, hv 0, by ext i; fin_cases i; rfl⟩
      · rintro ⟨a, ha, rfl⟩ i; fin_cases i; exact ha
    have he10 : ∀ a : ℤ, e1.symm a 0 = a := fun _ => rfl
    rw [hpi α₁, hpi β₁, Finset.sum_map, Finset.sum_map]
    simp_rw [Finset.sum_map, Equiv.toEmbedding_apply, Fin.prod_univ_one, he10]
    let U := (α₁ 0).supp ∪ (β₁ 0).supp
    have hsum_α : ∑ a ∈ (α₁ 0).supp, ∑ b ∈ (α₁ 0).supp,
        ((α₁ 0).w a * (α₁ 0).w b) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f) =
      ∑ a ∈ U, ∑ b ∈ U,
        ((α₁ 0).w a * (α₁ 0).w b) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f) := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_subset (Finset.product_subset_product Finset.subset_union_left Finset.subset_union_left)
        fun p _ hp => ?_
      rw [Finset.mem_product, not_and_or] at hp
      rcases hp with ha | hb
      · rw [(α₁ 0).zero_of_not_mem _ ha, zero_mul, zero_mul]
      · rw [(α₁ 0).zero_of_not_mem _ hb, mul_zero, zero_mul]
    have hsum_β : ∑ a ∈ (β₁ 0).supp, ∑ b ∈ (β₁ 0).supp,
        ((β₁ 0).w a * (β₁ 0).w b) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f) =
      ∑ a ∈ U, ∑ b ∈ U,
        ((β₁ 0).w a * (β₁ 0).w b) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f) := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_subset (Finset.product_subset_product Finset.subset_union_right Finset.subset_union_right)
        fun p _ hp => ?_
      rw [Finset.mem_product, not_and_or] at hp
      rcases hp with ha | hb
      · rw [(β₁ 0).zero_of_not_mem _ ha, zero_mul, zero_mul]
      · rw [(β₁ 0).zero_of_not_mem _ hb, mul_zero, zero_mul]
    rw [hsum_α, hsum_β, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hnn : 0 ≤ boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f) :=
      boxPowR_nonneg hm1 β₂ (supportedOn_deltaPrimeVec hf _ _)
    have hα0 : α₁ 0 = α i₀ := by simp [α₁, e]
    have hβ0 : β₁ 0 = β i₀ := by simp [β₁, e]
    have hwa : (α₁ 0).w a ≤ c * (β₁ 0).w a := by rw [hα0, hβ0]; exact hle0 a
    have hwb : (α₁ 0).w b ≤ c * (β₁ 0).w b := by rw [hα0, hβ0]; exact hle0 b
    have hprod : (α₁ 0).w a * (α₁ 0).w b ≤ c ^ 2 * ((β₁ 0).w a * (β₁ 0).w b) := by
      calc (α₁ 0).w a * (α₁ 0).w b
          ≤ (c * (β₁ 0).w a) * (c * (β₁ 0).w b) :=
            mul_le_mul hwa hwb ((α₁ 0).nonneg b) (mul_nonneg hc ((β₁ 0).nonneg a))
        _ = c ^ 2 * ((β₁ 0).w a * (β₁ 0).w b) := by ring
    calc ((α₁ 0).w a * (α₁ 0).w b) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f)
        ≤ (c ^ 2 * ((β₁ 0).w a * (β₁ 0).w b)) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f) :=
          mul_le_mul_of_nonneg_right hprod hnn
      _ = c ^ 2 * (((β₁ 0).w a * (β₁ 0).w b) * boxPowR β₂ (deltaPrimeVec (e1.symm a) (e1.symm b) f)) := by
          ring
  -- Telescope across coordinates `0, 1, ..., s`
  suffices htele : ∀ t : ℕ, t ≤ s →
      let γ : Fin s → DirWeight := fun i => if i.val < t then ν i else μ i
      boxPowR μ f ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val < t), (K i) ^ 2) * boxPowR γ f by
    have hfull := htele s le_rfl
    have hfilt : Finset.univ.filter (fun i : Fin s => i.val < s) = Finset.univ := by
      ext i; simp
    have hγ : (fun i : Fin s => if i.val < s then ν i else μ i) = ν := by
      ext i; simp
    rw [hfilt, hγ] at hfull
    exact hfull
  intro t ht
  induction t with
  | zero =>
    have hfilt : Finset.univ.filter (fun i : Fin s => i.val < 0) = ∅ := by ext i; simp
    have hγ : (fun i : Fin s => if i.val < 0 then ν i else μ i) = μ := by ext i; simp
    dsimp only
    rw [hfilt, hγ, Finset.prod_empty, one_mul]
  | succ t ih =>
    have ht' : t ≤ s := Nat.le_of_succ_le ht
    have hstep := ih ht'
    let i₀ : Fin s := ⟨t, ht⟩
    let γ₀ : Fin s → DirWeight := fun i => if i.val < t then ν i else μ i
    let γ₁ : Fin s → DirWeight := fun i => if i.val < t + 1 then ν i else μ i
    have h1 := hsingle i₀ γ₀ γ₁ (K i₀) (hK i₀)
      (by intro x; simp [γ₀, γ₁, i₀]; exact hle i₀ x)
      (by
        intro i hi
        have hne : i.val ≠ t := fun h => hi (Fin.ext h)
        simp only [γ₀, γ₁]
        by_cases hlt : i.val < t
        · have hlt1 : i.val < t + 1 := by omega
          simp only [eq_true hlt, eq_true hlt1, ↓reduceIte]
        · have hlt1 : ¬ (i.val < t + 1) := by omega
          simp only [eq_false hlt, eq_false hlt1, ↓reduceIte])
    have hfilt : Finset.univ.filter (fun i : Fin s => i.val < t + 1) =
        insert i₀ (Finset.univ.filter (fun i : Fin s => i.val < t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
      omega
    have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin s => i.val < t) := by
      simp [i₀]
    rw [hfilt, Finset.prod_insert hnotmem]
    have hPnn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val < t), (K i) ^ 2 :=
      Finset.prod_nonneg fun i _ => sq_nonneg _
    calc boxPowR μ f
        ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val < t), (K i) ^ 2) * boxPowR γ₀ f := hstep
      _ ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val < t), (K i) ^ 2) * ((K i₀) ^ 2 * boxPowR γ₁ f) :=
          mul_le_mul_of_nonneg_left h1 hPnn
      _ = ((K i₀) ^ 2 * ∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val < t), (K i) ^ 2) * boxPowR γ₁ f := by
          ring

/-- Trimming a convolution summand (`s = 1`, zero loss!): `‖f‖_{α + β}² ≤ ‖f‖_α²`. -/
lemma boxPowR_trim_add_one {B : Finset ℤ} (α β : DirWeight) {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPowR (fun _ : Fin 1 => α.add β) f ≤ boxPowR (fun _ : Fin 1 => α) f := by
  let g : ℤ → ℂ := fun y => ∑ a ∈ α.supp, (α.w a : ℂ) * f (y + a)
  have hg_supp : SupportedOn ((B ×ˢ α.supp).image (fun p => p.1 - p.2)) g := by
    intro y hy
    refine Finset.sum_eq_zero fun a ha => ?_
    have hnot : y + a ∉ B := fun hB =>
      hy (Finset.mem_image.mpr ⟨(y + a, a), Finset.mem_product.mpr ⟨hB, ha⟩, by ring⟩)
    rw [hf _ hnot, mul_zero]
  have hg_summ : ∀ b : ℤ, Summable (fun x : ℤ => ‖g (x + b)‖ ^ 2) := by
    intro b
    refine summable_of_ne_finset_zero
      (s := ((B ×ˢ α.supp).image (fun p => p.1 - p.2)).image (fun y => y - b)) fun x hx => ?_
    have hnot : x + b ∉ (B ×ˢ α.supp).image (fun p => p.1 - p.2) := fun hmem =>
      hx (Finset.mem_image.mpr ⟨x + b, hmem, by ring⟩)
    rw [hg_supp _ hnot, norm_zero, zero_pow (by norm_num)]
  have hlhs_eq : boxPowR (fun _ : Fin 1 => α.add β) f =
      ∑' x : ℤ, ‖∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b)‖ ^ 2 := by
    unfold boxPowR
    rw [boxPow_one_eq_norm_sq (α.add β) hf]
    have hrew : ∀ x : ℤ,
        ∑ z ∈ (α.add β).supp, ((α.add β).w z : ℂ) * f (x + z) =
        ∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b) := by
      intro x
      rw [DirWeight.sum_add, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadd : x + (a + b) = x + b + a := by ring
      rw [hadd]
      ring
    simp_rw [hrew]
    have hfs : Summable (fun x : ℤ => ‖∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b)‖ ^ 2) := by
      refine summable_of_ne_finset_zero
        (s := (((B ×ˢ α.supp).image (fun p => p.1 - p.2)) ×ˢ β.supp).image (fun p => p.1 - p.2))
        fun x hx => ?_
      have hz : ∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hnot : x + b ∉ (B ×ˢ α.supp).image (fun p => p.1 - p.2) := fun hmem =>
          hx (Finset.mem_image.mpr ⟨(x + b, b), Finset.mem_product.mpr ⟨hmem, hb⟩, by ring⟩)
        rw [hg_supp _ hnot, mul_zero]
      rw [hz, norm_zero, zero_pow (by norm_num)]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs_eq : boxPowR (fun _ : Fin 1 => α) f = ∑' x : ℤ, ‖g x‖ ^ 2 := by
    unfold boxPowR
    rw [boxPow_one_eq_norm_sq α hf, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hlhs_eq, hrhs_eq]
  have hfs_lhs : Summable (fun x : ℤ => ‖∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b)‖ ^ 2) := by
    refine summable_of_ne_finset_zero
      (s := (((B ×ˢ α.supp).image (fun p => p.1 - p.2)) ×ˢ β.supp).image (fun p => p.1 - p.2))
      fun x hx => ?_
    have hz : ∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hnot : x + b ∉ (B ×ˢ α.supp).image (fun p => p.1 - p.2) := fun hmem =>
        hx (Finset.mem_image.mpr ⟨(x + b, b), Finset.mem_product.mpr ⟨hmem, hb⟩, by ring⟩)
      rw [hg_supp _ hnot, mul_zero]
    rw [hz, norm_zero, zero_pow (by norm_num)]
  have hfs_rhs : Summable (fun x : ℤ => ∑ b ∈ β.supp, β.w b * ‖g (x + b)‖ ^ 2) :=
    summable_sum fun b _ => (hg_summ b).mul_left (β.w b)
  calc ∑' x : ℤ, ‖∑ b ∈ β.supp, (β.w b : ℂ) * g (x + b)‖ ^ 2
      ≤ ∑' x : ℤ, ∑ b ∈ β.supp, β.w b * ‖g (x + b)‖ ^ 2 := by
        refine Summable.tsum_le_tsum (fun x => ?_) hfs_lhs hfs_rhs
        exact norm_sum_sq_le_of_prob β.supp β.w (fun b _ => β.nonneg b) β.sum_eq_one (fun b => g (x + b))
    _ = ∑ b ∈ β.supp, ∑' x : ℤ, β.w b * ‖g (x + b)‖ ^ 2 :=
        Summable.tsum_finsetSum fun b _ => (hg_summ b).mul_left (β.w b)
    _ = ∑ b ∈ β.supp, β.w b * ∑' x : ℤ, ‖g x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [tsum_mul_left]
        congr 1
        exact Equiv.tsum_eq (Equiv.addRight b) (fun y => ‖g y‖ ^ 2)
    _ = (∑ b ∈ β.supp, β.w b) * ∑' x : ℤ, ‖g x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = ∑' x : ℤ, ‖g x‖ ^ 2 := by rw [β.sum_eq_one, one_mul]

/-- Trimming convolution summands in all `s ≥ 1` coordinates (zero loss!). -/
lemma boxPowR_trim_add {s : ℕ} (hs : 1 ≤ s) {B : Finset ℤ}
    (α β : Fin s → DirWeight) {f : ℤ → ℂ} (hf : SupportedOn B f) :
    boxPowR (fun i => (α i).add (β i)) f ≤ boxPowR α f := by
  have hsingle : ∀ (i₀ : Fin s) (μ ν : Fin s → DirWeight),
      μ i₀ = (ν i₀).add (β i₀) → (∀ i, i ≠ i₀ → μ i = ν i) →
      boxPowR μ f ≤ boxPowR ν f := by
    intro i₀ μ ν h0 hrest
    obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
    subst hk
    let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap (Fin.last k) i₀
    rw [← boxPowR_perm e μ f, ← boxPowR_perm e ν f]
    let μ₁ : Fin k → DirWeight := fun i => (μ ∘ e) (Fin.castAdd 1 i)
    let μ₂ : Fin 1 → DirWeight := fun _ => (μ ∘ e) (Fin.last k)
    let ν₁ : Fin k → DirWeight := fun i => (ν ∘ e) (Fin.castAdd 1 i)
    let ν₂ : Fin 1 → DirWeight := fun _ => (ν ∘ e) (Fin.last k)
    have hμ : Fin.append μ₁ μ₂ = μ ∘ e := by
      ext i; cases i using Fin.addCases with
      | left j => simp [μ₁, Fin.append_left]
      | right j =>
        fin_cases j
        rw [Fin.append_right]
        exact congrArg (μ ∘ e) (Fin.ext (by simp))
    have hν : Fin.append ν₁ ν₂ = ν ∘ e := by
      ext i; cases i using Fin.addCases with
      | left j => simp [ν₁, Fin.append_left]
      | right j =>
        fin_cases j
        rw [Fin.append_right]
        exact congrArg (ν ∘ e) (Fin.ext (by simp))
    have h1eq : μ₁ = ν₁ := by
      ext j
      simp only [μ₁, ν₁, Function.comp_apply]
      apply hrest
      intro heq
      have : e (Fin.castAdd 1 j) = e (Fin.last k) := by rw [heq]; simp [e]
      have hbad := congrArg Fin.val (e.injective this)
      simp [Fin.last] at hbad
      exact Nat.ne_of_lt j.isLt hbad
    rw [← hμ, ← hν, boxPowR_append, boxPowR_append, h1eq]
    refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ => ?_
    have hw : 0 ≤ ∏ i : Fin k, (ν₁ i).w (h i) * (ν₁ i).w (h' i) :=
      Finset.prod_nonneg fun i _ => mul_nonneg ((ν₁ i).nonneg _) ((ν₁ i).nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ hw
    have hlast : μ₂ = fun _ : Fin 1 => (ν i₀).add (β i₀) := by
      ext j; simp [μ₂, e, h0]
    have hlastν : ν₂ = fun _ : Fin 1 => ν i₀ := by
      ext j; simp [ν₂, e]
    rw [hlast, hlastν]
    exact boxPowR_trim_add_one (ν i₀) (β i₀) (supportedOn_deltaPrimeVec hf h h')
  suffices htele : ∀ t : ℕ, t ≤ s →
      boxPowR (fun i => (α i).add (β i)) f ≤
      boxPowR (fun i => if i.val < t then α i else (α i).add (β i)) f by
    have hfull := htele s le_rfl
    have hγ : (fun i : Fin s => if i.val < s then α i else (α i).add (β i)) = α := by
      ext i; simp [i.isLt]
    rw [hγ] at hfull
    exact hfull
  intro t ht
  induction t with
  | zero =>
    have hγ : (fun i : Fin s => if i.val < 0 then α i else (α i).add (β i)) =
        fun i => (α i).add (β i) := by ext i; simp
    rw [hγ]
  | succ t ih =>
    refine (ih (Nat.le_of_succ_le ht)).trans ?_
    let i₀ : Fin s := ⟨t, ht⟩
    refine hsingle i₀ _ _ (by simp [i₀]) fun i hi => ?_
    have hne : i.val ≠ t := fun h => hi (Fin.ext h)
    by_cases hlt : i.val < t
    · have hlt1 : i.val < t + 1 := by omega
      simp only [eq_true hlt, eq_true hlt1, ↓reduceIte]
    · have hlt1 : ¬ (i.val < t + 1) := by omega
      simp only [eq_false hlt, eq_false hlt1, ↓reduceIte]

/-- Equivalence of `boxPow` with the Fejér-kernel form (`KKL eq. (791)`). -/
lemma boxPow_eq_fejer {s : ℕ} (μ : Fin s → DirWeight) (f : ℤ → ℂ) :
    boxPow μ f =
      ∑ d ∈ Fintype.piFinset (fun i => (μ i).fejer.supp),
        ((∏ i : Fin s, (μ i).fejer.w (d i) : ℝ) : ℂ) * ∑' x : ℤ, deltaVec d f x := by
  unfold boxPow
  have hshift : ∀ h h' : Fin s → ℤ,
      ∑' x : ℤ, deltaPrimeVec h h' f x = ∑' x : ℤ, deltaVec (fun i => h' i - h i) f x := by
    intro h h'
    simp_rw [deltaPrimeVec_eq_shift_deltaVec]
    exact Equiv.tsum_eq (Equiv.addRight (∑ i : Fin s, h i)) (fun y => deltaVec (fun i => h' i - h i) f y)
  simp_rw [hshift]
  -- Group fibers by `d i = h' i - h i`
  -- Prove by induction on `s` that iterating `DirWeight.sum_sub` over `Fin s` matches!
  suffices hgen : ∀ (k : ℕ) (ν : Fin k → DirWeight) (G : (Fin k → ℤ) → ℂ),
      ∑ h ∈ Fintype.piFinset (fun i => (ν i).supp),
      ∑ h' ∈ Fintype.piFinset (fun i => (ν i).supp),
        ((∏ i : Fin k, (ν i).w (h i) * (ν i).w (h' i) : ℝ) : ℂ) * G (fun i => h' i - h i) =
      ∑ d ∈ Fintype.piFinset (fun i => (ν i).fejer.supp),
        ((∏ i : Fin k, (ν i).fejer.w (d i) : ℝ) : ℂ) * G d by
    exact hgen s μ (fun d => ∑' x : ℤ, deltaVec d f x)
  intro k
  induction k with
  | zero =>
    intro ν G
    have hpi0 : ∀ (w : Fin 0 → DirWeight),
        Fintype.piFinset (fun i : Fin 0 => (w i).supp) = {Fin.elim0} := by
      intro w; ext v
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    rw [hpi0 ν, hpi0 (fun i => (ν i).fejer)]
    simp only [Finset.sum_singleton, Fin.prod_univ_zero, Complex.ofReal_one, one_mul]
    exact congrArg G (funext fun i => Fin.elim0 i)
  | succ k ih =>
    intro ν G
    let E : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, t⟩ => by ext <;> rfl }
    have hpi : ∀ (w : Fin (k + 1) → DirWeight),
        Fintype.piFinset (fun i => (w i).supp) =
        ((w 0).supp ×ˢ Fintype.piFinset (fun i : Fin k => (w i.succ).supp)).map E.symm.toEmbedding := by
      intro w; ext v
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product, Equiv.toEmbedding_apply]
      constructor
      · intro hv
        refine ⟨E v, ⟨hv 0, fun i => hv i.succ⟩, E.symm_apply_apply v⟩
      · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ i
        cases i using Fin.cases with
        | zero => exact ha
        | succ j => exact ht j
    rw [hpi ν, Finset.sum_map]
    simp_rw [Finset.sum_map, Finset.sum_product]
    rw [hpi (fun i => (ν i).fejer), Finset.sum_map, Finset.sum_product]
    -- Reorder LHS so `(a, b)` is outermost, then apply `DirWeight.sum_sub`
    conv_lhs =>
      arg 2; ext a
      rw [Finset.sum_comm]
    have hprod_split : ∀ (a b : ℤ) (t t' : Fin k → ℤ),
        ((∏ i : Fin (k + 1), (ν i).w (Fin.cons (α := fun _ => ℤ) a t i) *
          (ν i).w (Fin.cons (α := fun _ => ℤ) b t' i) : ℝ) : ℂ) =
        ((ν 0).w b : ℂ) * ((ν 0).w a : ℂ) *
          ((∏ i : Fin k, (ν i.succ).w (t i) * (ν i.succ).w (t' i) : ℝ) : ℂ) := by
      intro a b t t'
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul]
      ring
    have hcons_sub : ∀ (a b : ℤ) (t t' : Fin k → ℤ),
        (fun i : Fin (k + 1) => Fin.cons (α := fun _ => ℤ) b t' i - Fin.cons (α := fun _ => ℤ) a t i) =
        Fin.cons (α := fun _ => ℤ) (b - a) (fun i : Fin k => t' i - t i) := by
      intro a b t t'; ext i; cases i using Fin.cases <;> simp
    have hstep1 :
        ∑ a ∈ (ν 0).supp, ∑ b ∈ (ν 0).supp,
          ∑ t ∈ Fintype.piFinset (fun i : Fin k => (ν i.succ).supp),
          ∑ t' ∈ Fintype.piFinset (fun i : Fin k => (ν i.succ).supp),
            ((∏ i : Fin (k + 1), (ν i).w (E.symm.toEmbedding (a, t) i) * (ν i).w (E.symm.toEmbedding (b, t') i) : ℝ) : ℂ) *
              G (fun i => E.symm.toEmbedding (b, t') i - E.symm.toEmbedding (a, t) i) =
        ∑ d₀ ∈ (ν 0).fejer.supp, ((ν 0).fejer.w d₀ : ℂ) *
          ∑ t ∈ Fintype.piFinset (fun i : Fin k => (ν i.succ).supp),
          ∑ t' ∈ Fintype.piFinset (fun i : Fin k => (ν i.succ).supp),
            ((∏ i : Fin k, (ν i.succ).w (t i) * (ν i.succ).w (t' i) : ℝ) : ℂ) *
              G (Fin.cons (α := fun _ => ℤ) d₀ (fun i => t' i - t i)) := by
      rw [Finset.sum_comm]
      have hsub := DirWeight.sum_sub (ν 0) (ν 0) (fun d₀ =>
        ∑ t ∈ Fintype.piFinset (fun i : Fin k => (ν i.succ).supp),
        ∑ t' ∈ Fintype.piFinset (fun i : Fin k => (ν i.succ).supp),
          ((∏ i : Fin k, (ν i.succ).w (t i) * (ν i.succ).w (t' i) : ℝ) : ℂ) *
            G (Fin.cons (α := fun _ => ℤ) d₀ (fun i => t' i - t i)))
      change _ = ∑ d₀ ∈ ((ν 0).sub (ν 0)).supp, (((ν 0).sub (ν 0)).w d₀ : ℂ) * _
      rw [hsub]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t' _ => ?_
      dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
      rw [hprod_split, hcons_sub]
      ring
    rw [hstep1]
    refine Finset.sum_congr rfl fun d₀ _ => ?_
    rw [ih (fun i => ν i.succ) (fun dt => G (Fin.cons (α := fun _ => ℤ) d₀ dt)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun dt _ => ?_
    dsimp only [Equiv.toEmbedding_apply, E, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul]
    ring

/-! ## Section 5: Gowers–Cauchy–Schwarz (`Peluse Lem 2.2` & `Lem 2.3`) -/

end Conjectures.Goldbach.Ogp07.Peluse
