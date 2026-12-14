import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14TorusBase
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Reduction
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Exp
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- PadicLogarithms.Torus.Kernel
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel

open Finset Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
variable {n m : ℕ}

def layer (α : K) (Q : K[X]) (i k j : Fin m) : K[X] :=
  C (α⁻¹ ^ j.val) * (cardinal i ((X : K[X])+j.val) * cardinal j (-(X : K[X])+k.val) *
    Q.comp ((X : K[X])+j.val))

def datum (m : ℕ) (α : K) (Q : K[X]) : Matrix (Fin m) (Fin m) K[X] :=
  .of fun i k => ∑ j, layer α Q i k j

def coord (a : Fin n) : K := (a.val : K) / n

def shift (a : Fin n) : K[X] := X + C (coord a)

def weight (y : K) (a : Fin n) : K := y⁻¹ ^ a.val / n

def term (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) : K[X] :=
  C (weight y a) * (layer α Q i k j).comp (shift a)

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

def block (n : ℕ) (α : K) (Q : K[X]) (y : K) (i k : Fin m) : Matrix Z Z K :=
  ∑ a : Fin n, ∑ j, F.jet (term α Q y i k a j)

theorem block_datum (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α Q y i k =
      ∑ a : Fin n, weight y a • F.jet ((datum m α Q i k).comp (shift a)) := by
  unfold datum block
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.of_apply, Polynomial.sum_comp, map_sum, Finset.smul_sum]
  exact sum_congr rfl fun _ _ => F.jet_C_mul ..

theorem term_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n)
    (j : Fin m) :
    (term α Q y i k a j).map f = term (f α) (Q.map f) (f y) i k a j := by
  simp only [term, layer, shift, coord, weight, Polynomial.map_mul, map_comp, polyMap_cardinal,
    Polynomial.map_add, Polynomial.map_neg, Polynomial.map_natCast, map_X, map_C, map_div₀,
    map_pow, Polynomial.map_pow, map_inv₀, map_natCast]

theorem block_map (f : K →+* L) (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    (block F n α Q y i k).map f = block F n (f α) (Q.map f) (f y) i k := by
  ext z z'
  simp only [Matrix.map_apply, block, Matrix.sum_apply, map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  rw [← term_map, ← F.map_jet, Matrix.map_apply]

theorem block_commute {T : Matrix Z Z K} (h : ∀ x, Commute T (F.step x))
    (α : K) (Q : K[X]) (y : K) (i k : Fin m) :
    Commute T (block F n α Q y i k) :=
  Commute.sum_right _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => F.commute_jet h _

theorem term_poly_mul (α : K) (P Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (P * Q) y i k a j =
      P.comp ((shift a : K[X]) + j.val) * term α Q y i k a j := by
  simp only [term, layer, mul_comp, comp_assoc, add_comp, X_comp, natCast_comp]
  ring

theorem term_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) (a : Fin n) (j : Fin m) :
    term α (C c * Q) y i k a j = C c * term α Q y i k a j := by
  rw [term_poly_mul, C_comp]

theorem block_C_mul (α c : K) (Q : K[X]) (y : K) (i k : Fin m) :
    block F n α (C c * Q) y i k = c • block F n α Q y i k := by
  simp only [block, term_C_mul, Flow.jet_C_mul, Finset.smul_sum]

theorem block_sum {ι : Type*} (s : Finset ι) (α : K) (Q : ι → K[X]) (y : K) (i k : Fin m) :
    block F n α (∑ l ∈ s, Q l) y i k = ∑ l ∈ s, block F n α (Q l) y i k := by
  unfold block
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s := s)]
  simp only [term, layer, Polynomial.sum_comp, mul_sum, map_sum]

variable {t : ℕ}

def param (s : ℕ) (p : Fin t → K) : K[X] :=
  C (s : K) * interp p

theorem param_map (s : ℕ) (p : Fin t → K) (f : K →+* L) :
    (param s p).map f = param s (fun j => f (p j)) := by
  rw [param, Polynomial.map_mul, map_C, interp_map, param, map_natCast]

theorem natDegree_param (s : ℕ) (ht : 0 < t) (p : Fin t → K) :
    (param s p).natDegree < t :=
  (natDegree_C_mul_le ..).trans_lt (natDegree_interp ht p)

theorem exists_param {s : ℕ} (hs : 0 < s) {Q : K[X]} (hQ : Q.natDegree < t) :
    ∃ p : Fin t → K, param s p = Q := by
  let P := C (s : K)⁻¹ * Q
  refine ⟨fun i => P.eval (i.val : K), ?_⟩
  rw [param, interp_eq ((natDegree_C_mul_le ..).trans_lt hQ), ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs.ne'), C_1, one_mul]

def basis (s : ℕ) (l : Fin t) : K[X] :=
  C (s : K) * cardinal l X

theorem basis_map (s : ℕ) (l : Fin t) (f : K →+* L) :
    (basis s l).map f = basis s l := by
  rw [basis, Polynomial.map_mul, map_C, map_natCast, polyMap_cardinal,
    map_X, basis]

theorem block_param (s : ℕ) (α : K) (p : Fin t → K) (y : K) (i k : Fin m) :
    block F n α (param s p) y i k =
      ∑ l, p l • block F n α (basis s l) y i k := by
  have h : param s p = ∑ l, C (p l) * basis s l := by
    rw [param, interp, mul_sum]
    exact sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [h, block_sum]
  exact sum_congr rfl fun l _ => block_C_mul ..

def symbolic {ι : Type} (n s : ℕ) (α : K) (v : Fin t → ι) (y : K) (i k : Fin m) :
    Matrix Z Z (MvPolynomial ι K) :=
  .of fun z z' =>
    ∑ l : Fin t, MvPolynomial.X (v l) *
      MvPolynomial.C (block F n α (basis s l) y i k z z')

theorem eval_symbolic {ι : Type} (s : ℕ) (α : K) (v : Fin t → ι)
    (f : K →+* L) (u : ι → L) (y : K) (i k : Fin m) :
    (symbolic F n s α v y i k).map (MvPolynomial.eval₂Hom f u) =
      block F n (f α) (param s (u ∘ v)) (f y) i k := by
  ext z z'
  rw [block_param, Matrix.map_apply, symbolic, Matrix.of_apply, Matrix.sum_apply, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
    ← basis_map _ _ f, ← block_map]
  rfl

def scale (n m t r d : ℕ) : ℕ :=
  (n*d) * (d^m * (binDen n m r^2 * binDen n m r^2 * binDen n t r^2))

theorem scale_pos {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (m t r : ℕ) :
    0 < scale n m t r d := by
  unfold scale
  have := binDen.pos hn m r
  have := binDen.pos hn t r
  positivity

variable {d : ℕ} {S : Subring K}

theorem coord_cleared (a : Fin n) :
    Cleared ⊥ n (coord (K := K) a) := by
  have := a.isLt
  rw [Cleared, coord, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact natCast_mem _ _

theorem weight_cleared (a : Fin n) {y : K}
    (hy : Cleared S d (y⁻¹ ^ a.val)) :
    Cleared S (n*d) (weight y a) := by
  have := a.isLt
  rw [Cleared, weight, Nat.cast_mul, mul_comm (n : K), mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact hy

theorem term_clearsJet {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (a : Fin n) (hy : Cleared S d (y⁻¹ ^ a.val))
    (i k j : Fin m) (r : ℕ) :
    ClearsJet S r (scale n m t r d) (term α (interp p) y i k a j) := by
  have e₁ : shift a + (j.val : K[X]) =
      C (coord a + (j.val : K)) + X * C 1 := by
    simp only [shift, map_add, map_natCast, map_one]; ring
  have e₂ : -shift a + (k.val : K[X]) =
      C ((k.val : K) - coord a) + X * C (-1) := by
    simp only [shift, map_sub, map_natCast, map_neg, map_one]; ring
  have h₁ : Cleared ⊥ n (coord a + (j.val : K)) :=
    (coord_cleared a).add (.of_mem (natCast_mem _ _))
  have h₂ : Cleared ⊥ n ((k.val : K) - coord a) :=
    (Cleared.of_mem (natCast_mem _ _)).sub (coord_cleared a)
  have hpow : Cleared S (d^m) (α⁻¹ ^ j.val) := by
    refine Cleared.mono ?_ (pow_dvd_pow d j.isLt.le)
    rw [Cleared, Nat.cast_pow, ← mul_pow]
    exact S.pow_mem hα _
  refine ClearsJet.C_mul (weight_cleared a hy) ?_
  simp only [layer, mul_comp, C_comp, comp_assoc, comp_cardinal, add_comp, neg_comp,
    X_comp, natCast_comp, e₁, e₂]
  exact ClearsJet.C_mul hpow (((ClearsJet.cardinal h₁ S.one_mem i).mul
    (.cardinal h₂ (S.neg_mem S.one_mem) j)).mul (.interp hp h₁ S.one_mem))

omit [CharZero K] in
theorem y_cleared (a : Fin n)
    (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α) :
    Cleared S d (y⁻¹ ^ a.val) := by
  have := a.isLt
  refine hpow _ (by omega) ?_
  rw [mul_pow, pow_right_comm, inv_pow, hy]
  have he : (d : K)^n = (d : K)^(n-a.val) * (d : K)^a.val := by
    rw [← pow_add, Nat.sub_add_cancel a.isLt.le]
  rw [he, mul_assoc, ← mul_pow]
  exact S.mul_mem (S.pow_mem (natCast_mem _ _) _) (S.pow_mem hα _)

theorem term_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k j : Fin m) (a : Fin n) (z z' : Z) :
    F.jet (term α (param (scale n m t (Fintype.card Z) d) p) y i k a j) z z' ∈ S := by
  refine F.jet_mem _ (fun h hh => ?_) _ _
  rw [param, term_C_mul, coeff_C_mul]
  exact term_clearsJet hp hα a (y_cleared a hpow hα hy) i k j _ _ hh

theorem block_mem (hpow : ∀ x : K, 0 < n → x ^ n ∈ S → x ∈ S)
    {p : Fin t → K} (hp : ∀ l, p l ∈ S)
    {α y : K} (hα : Cleared S d α⁻¹) (hy : y ^ n = α)
    (i k : Fin m) (z z' : Z) :
    block F n α (param (scale n m t (Fintype.card Z) d) p) y i k z z' ∈ S := by
  simp only [block, Matrix.sum_apply]
  exact S.sum_mem fun a _ => S.sum_mem fun j _ => term_mem F hpow hp hα hy i k j a z z'

def V (m : ℕ) (x : K) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => cardinal i (x+j.val)

theorem V_zero : V m (0 : K) = 1 := by
  ext i j
  rw [V, Matrix.of_apply, zero_add, cardinal_fin, Matrix.one_apply]

theorem V_add (x y : K) : V m (x+y) = V m x * V m y := by
  ext i j
  simp only [V, Matrix.of_apply, Matrix.mul_apply]
  rw [add_assoc, cardinal_add]

theorem V_inv (x : K) : V m x * V m (-x) = 1 := by
  rw [← V_add, add_neg_cancel, V_zero]

def dataset (m : ℕ) (α : K) (Q : K[X]) (x : K) : Matrix (Fin m) (Fin m) K :=
  (datum m α Q).map (eval x)

def eig (α : K) (Q : K[X]) (x : K) (j : Fin m) : K :=
  α⁻¹ ^ j.val * Q.eval (x+j.val)

theorem dataset_eq (α : K) (Q : K[X]) (x : K) :
    dataset m α Q x = V m x * Matrix.diagonal (eig α Q x) * V m (-x) := by
  ext i k
  rw [dataset, datum, Matrix.map_apply, Matrix.of_apply, eval_finsetSum, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [layer, eval_mul, eval_C, eval_comp, eval_cardinal, eval_add, eval_X, eval_neg,
    eval_natCast, Matrix.mul_diagonal, V, Matrix.of_apply, eig]
  ring

theorem dataset_sub (α : K) (Q : K[X]) (x c : K) (i k : Fin m) :
    (dataset m α Q x - c • 1) i k =
      ∑ j, V m x i j * (eig α Q x j - c) * V m (-x) j k := by
  rw [dataset_eq, ← V_inv x, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.mul_apply, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  ring

theorem dataset_mul (α : K) (Q : K[X]) (x : K) (i j : Fin m) :
    (dataset m α Q x * V m x) i j = V m x i j * eig α Q x j := by
  rw [dataset_eq, Matrix.mul_assoc, ← V_add, neg_add_cancel, V_zero, Matrix.mul_one,
    Matrix.mul_diagonal]

open Complex (exp)

def peeled (m : ℕ) (l : ℂ) (Q : ℂ[X]) (x : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  exp (-l*x) • dataset m (exp l) Q x

theorem peeled_mul (l : ℂ) (Q : ℂ[X]) (x : ℂ) (i j : Fin m) :
    (peeled m l Q x * V m x) i j =
      V m x i j * (exp (-l*(x+j.val)) * Q.eval (x+j.val)) := by
  rw [peeled, smul_mul_assoc, Matrix.smul_apply, dataset_mul, smul_eq_mul, eig,
    mul_add, Complex.exp_add, mul_comm (-l) (j.val : ℂ), Complex.exp_nat_mul, Complex.exp_neg]
  ring

theorem peeled_shift (l : ℂ) (Q : ℂ[X]) (x : ℂ) (d : ℤ) (i j : Fin m)
    (h : (j.val : ℤ) - d ∈ Set.Ico 0 (m : ℤ)) :
    (peeled m l Q (x+d) * V m x) i j =
      (peeled m l Q x * V m x) i j := by
  obtain ⟨hl,hu⟩ := h
  let j' : Fin m := ⟨((j.val : ℤ)-d).toNat, by omega⟩
  have he : x + d + j'.val = x + j.val := by
    rw [add_assoc]
    congr 1
    exact_mod_cast (show d + j'.val = j.val by dsimp [j']; omega)
  have hv (k : Fin m) : V m (x+d) k j' = V m x k j := by
    simp [V, he]
  trans (peeled m l Q (x+d) * V m (x+d)) i j'
  · simp only [Matrix.mul_apply, hv]
  · rw [peeled_mul, peeled_mul, he, hv]

def transform (n : ℕ) (y : ℂ) : Entire →ₗ[ℂ] Matrix Z Z ℂ :=
  ∑ a : Fin n, weight y a • (F.eval (coord a)).toLinearMap

theorem transform_eq (y : ℂ) (f : Entire) :
    transform F n y f =
      ∑ a : Fin n, weight y a • F.eval (coord a) f := by
  rw [transform, LinearMap.sum_apply]
  rfl

def kernel (m : ℕ) (α : ℂ) (Q : ℂ[X]) : Matrix (Fin m) (Fin m) Entire :=
  (datum m α Q).map Entire.poly

theorem kernel_eval (α : ℂ) (Q : ℂ[X]) (x : ℂ) (i k : Fin m) :
    ev x (kernel m α Q i k) = dataset m α Q x i k :=
  Entire.ev_poly ..

theorem transform_kernel (α : ℂ) (Q : ℂ[X]) (y : ℂ) (i k : Fin m) :
    transform F n y (kernel m α Q i k) = block F n α Q y i k := by
  rw [transform_eq, block_datum, kernel, Matrix.map_apply]
  exact sum_congr rfl fun a _ => by rw [Flow.eval_poly]; rfl

variable [NeZero n]

theorem transform_wave {l y : ℂ} (hy : y^n = exp l) :
    transform F n y (wave l) = if y = exp (l / n) then F.step l else 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne _)] at hy
    exact Complex.exp_ne_zero _ hy.symm
  set r := exp (l / n) / y
  have hr : r^n = 1 := by
    unfold r
    rw [div_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, hy,
      div_self (Complex.exp_ne_zero _)]
  rw [transform_eq]
  trans ((∑ a ∈ range n, r^a) / (n : ℂ)) • F.step l
  · rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div, Finset.sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [Flow.eval_wave, smul_smul, weight, coord,
      show l * (a.val / (n : ℂ)) = a.val * (l / (n : ℂ)) by ring, Complex.exp_nat_mul]
    congr 1
    dsimp [r]
    rw [div_eq_mul_inv (exp _), mul_pow]
    ring
  · have : r = 1 ↔ y = exp (l/n) := (div_eq_one_iff_eq hy0).trans eq_comm
    simp only [← this]
    split
    next h => simp [h]
    next h => simp [geom_sum_eq h, hr]

theorem norm_transform_le {y α : ℂ} {A b : ℝ} (hA : 1 ≤ A)
    (hy : y^n = α) (hα : ‖α⁻¹‖ ≤ A)
    {f : Entire} (hf : ∀ x, ‖x‖ ≤ 2 → ‖ev x f‖ ≤ b) (z z' : Z) :
    ‖transform F n y f z z'‖ ≤ A * (b * F.evalCost) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have w (a : Fin n) : ‖weight y a‖ ≤ A/n := by
    rw [weight, norm_div, norm_pow, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ hn.le
    obtain h|h := le_total ‖y⁻¹‖ 1
    · exact (pow_le_one₀ (norm_nonneg _) h).trans hA
    · exact (pow_le_pow_right₀ h a.isLt.le).trans (by rw [← norm_pow, inv_pow, hy]; exact hα)
  rw [transform_eq, Matrix.sum_apply]
  have e : A * (b * F.evalCost) =
      ∑ _a : Fin n, (A/n) * (b * F.evalCost) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (n : ℝ),
      mul_div_cancel₀ _ hn.ne']
  rw [e]
  refine norm_sum_le_of_le _ (fun a _ => ?_)
  rw [Matrix.smul_apply, norm_smul]
  have hc : ‖(coord a : ℂ)‖ ≤ 1 := by
    rw [coord, norm_div, Complex.norm_natCast, Complex.norm_natCast, div_le_one hn]
    exact_mod_cast a.isLt.le
  exact mul_le_mul (w a) (F.norm_eval_le hc hf ..) (norm_nonneg _) (by positivity)

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Kernel
end
end
end

-- PadicLogarithms.Torus.Padic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open Finset Polynomial
open IsUltrametricDist

section Ultrametric

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

structure PCong (t : ℕ) (x y : K) : Prop where
  le : ‖x‖ ≤ 1
  error : ‖x - y‖ ≤ Real.exp (-t)

namespace PCong
variable {t : ℕ} {x y z w : K}

omit [IsUltrametricDist K] in
theorem refl (h : ‖x‖ ≤ 1) : PCong t x x := ⟨h, by simp; positivity⟩

omit [IsUltrametricDist K] in
theorem zero : PCong t (0:K) 0 := refl (by simp)

theorem right (h : PCong t x y) : ‖y‖ ≤ 1 := by
  rw [← sub_sub_cancel x y, sub_eq_add_neg]
  exact (norm_add_le_max ..).trans (max_le h.le (by
    rw [norm_neg]
    exact h.error.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))

theorem add (h : PCong t x y) (h' : PCong t z w) : PCong t (x+z) (y+w) where
  le := (norm_add_le_max ..).trans (max_le h.le h'.le)
  error := by
    rw [add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le h.error h'.error)

theorem mul (h : PCong t x y) (h' : PCong t z w) : PCong t (x*z) (y*w) where
  le := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) h.le).trans h'.le)
  error := by
    rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · exact (mul_le_of_le_one_right (norm_nonneg _) h'.le).trans h.error
    · exact (mul_le_of_le_one_left (norm_nonneg _) h.right).trans h'.error

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → K} (h : ∀ i ∈ s, PCong t (f i) (g i)) :
    PCong t (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero : PCong t (0 : K) 0)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    rw [forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable {I J L : Type*}

def Mat (t : ℕ) (A B : Matrix I J K) : Prop := ∀ i j, PCong t (A i j) (B i j)

omit [IsUltrametricDist K] in
theorem Mat.refl {A : Matrix I J K} (h : ∀ i j, ‖A i j‖ ≤ 1) : Mat t A A :=
  fun i j => PCong.refl (h i j)

theorem Mat.mul [Fintype J] {A B : Matrix I J K} {C D : Matrix J L K}
    (h : Mat t A B) (h' : Mat t C D) : Mat t (A*C) (B*D) :=
  fun _ _ => PCong.sum fun _ _ => (h _ _).mul (h' _ _)

theorem Mat.sum {s : Finset L} {A B : L → Matrix I J K} (h : ∀ i ∈ s, Mat t (A i) (B i)) :
    Mat t (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply]
  exact PCong.sum fun k hk => h k hk i j

end PCong

variable (K) in
def integers : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := show ‖(0:K)‖ ≤ 1 by simp
  one_mem' := show ‖(1:K)‖ ≤ 1 by simp
  neg_mem' {x} hx := (norm_neg x).trans_le hx; add_mem' hx hy := (norm_add_le_max ..).trans (max_le hx hy)
  mul_mem' hx hy := (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

theorem of_pow_mem_integers {n : ℕ} (x : K) (hn : 0 < n) (h : x^n ∈ integers K) :
    x ∈ integers K := by
  show ‖x‖ ≤ 1
  change ‖x ^ n‖ ≤ 1 at h
  rw [norm_pow] at h
  by_contra! hh
  exact not_le.mpr (one_lt_pow₀ hh hn.ne') h

end Ultrametric

namespace Flow
variable {K : Type} [NormedField K] [IsUltrametricDist K]
  {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem jet_pCong {t : ℕ} {P Q : K[X]}
    (h : ∀ i < Fintype.card Z, PCong t (P.coeff i) (Q.coeff i)) :
    PCong.Mat t (F.jet P) (F.jet Q) := by
  intro i j
  rw [jet_apply, jet_apply]
  exact PCong.sum fun a ha =>
    (h _ (mem_range.mp ha)).mul (.refl (F.gen_power_mem (integers K) a i j))

theorem step_integral {x : K} (hx : ‖x‖ ≤ 1) (i j : Z) : ‖F.step x i j‖ ≤ 1 :=
  F.map_apply (integers K).subtype ⟨x,hx⟩ i j ▸ (F.step (⟨x,hx⟩ : integers K) i j).property

end Flow

theorem coeff_expPoly_comp {K : Type*} [Field K] [CharZero K] (x z : K) (h t : ℕ) :
    ((expPoly t x).comp (X + C z)).coeff h =
      x^h / h.factorial * ∑ j ∈ range (t-h), (x*z)^j / j.factorial := by
  simp only [expPoly, pref, Polynomial.sum_comp, finsetSum_coeff,
    ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
    coeff_X_add_C_pow]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih]
    by_cases ht : h ≤ t
    · rw [show t+1-h = t-h+1 by omega, sum_range_succ, mul_add]
      congr 1
      rw [Nat.cast_choose K ht, mul_pow,
        show x^t = x^h * x^(t-h) by rw [← pow_add, Nat.add_sub_of_le ht]]
      have fact : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr t.factorial_ne_zero
      field_simp
    · rw [show t+1-h = t-h by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        mul_zero, mul_zero, add_zero]

namespace PBridge

open PadicComplex
open NormedSpace (exp)

variable {p : ℕ} [hp : Fact p.Prime]

def Small (x : ℂ_[p]) : Prop :=
  ‖x‖ ≤ Real.exp (-1) * expRadius p

namespace Small
variable {x y : ℂ_[p]}

theorem of_bound (h : ‖x‖ ≤ ((p : ℝ)^4)⁻¹) : Small x := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he : Real.exp 1 ≤ (p : ℝ)^3 := by
    calc Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      _ ≤ (2 : ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  rw [show (4 : ℕ) = 3+1 by rfl, pow_succ, mul_inv] at h
  rw [Small, Real.exp_neg]
  exact h.trans (mul_le_mul (inv_anti₀ (by positivity) he) (inv_p_le_expRadius p)
    (by positivity) (by positivity))

theorem lt (h : Small x) : ‖x‖ < expRadius p :=
  h.trans_lt (mul_lt_of_lt_one_left (expRadius_pos p)
    (Real.exp_lt_one_iff.mpr (by norm_num)))

theorem le_one (h : Small x) : ‖x‖ ≤ 1 := (h.lt.trans (expRadius_lt_one p)).le

theorem neg (h : Small x) : Small (-x) := (norm_neg _).trans_le h

theorem mul_right (h : Small x) (hy : ‖y‖ ≤ 1) : Small (x*y) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hy).trans h)

theorem norm_exp_le (h : Small x) : ‖exp x‖ ≤ 1 := by
  rw [← sub_add_cancel (exp x) 1]
  refine (norm_add_le_max ..).trans (max_le ?_ (norm_one.le))
  exact (LogTheory.norm_exp_sub_one h.lt).trans_le h.le_one

theorem exp_add (hx : Small x) (hy : Small y) : exp (x+y) = exp x * exp y :=
  LogTheory.exp_add hx.lt hy.lt

theorem exp_nat_mul (h : Small x) (n : ℕ) : exp (n*x) = exp x ^ n :=
  LogTheory.exp_nat_mul h.lt n

theorem mul_exp_neg (h : Small x) : exp x * exp (-x) = 1 := by
  rw [← h.exp_add h.neg, add_neg_cancel, NormedSpace.exp_zero]

theorem exp_neg (h : Small x) : exp (-x) = (exp x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right h.mul_exp_neg).symm

theorem norm_exp_inv_le (h : Small x) : ‖(exp x)⁻¹‖ ≤ 1 := by
  rw [← h.exp_neg]; exact h.neg.norm_exp_le

theorem norm_coeff (h : Small x) (n : ℕ) :
    ‖x^n / n.factorial‖ ≤ Real.exp (-n) := by
  have hf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [norm_div, norm_pow, div_le_iff₀ (norm_pos_iff.mpr hf),
    ← mul_neg_one (n : ℝ), Real.exp_nat_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) h n).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (LogTheory.le_norm_factorial p _ n))
    (by positivity)
  exact pow_le_pow_of_le_one (expRadius_pos _).le (expRadius_lt_one _).le (by omega)

theorem norm_error (h : Small x) (t : ℕ) :
    ‖exp x - ∑ n ∈ range t, x^n / n.factorial‖ ≤ Real.exp (-t) := by
  have hs := (hasSum_nat_add_iff' (f := fun n => x^n / n.factorial) t).mpr (hasSum_exp h.lt)
  refine LogTheory.norm_hasSum_le hs
    (by positivity) (fun n => (h.norm_coeff (n+t)).trans ?_)
  gcongr; omega

theorem norm_mul_error (h : Small x) (t : ℕ) :
    ‖1 - exp x * ∑ n ∈ range t, (-x)^n / n.factorial‖ ≤ Real.exp (-t) := by
  rw [← h.mul_exp_neg, ← mul_sub]
  exact (norm_mul_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h.norm_exp_le).trans (h.neg.norm_error t))

end Small

def adjust (t : ℕ) (l z : ℂ_[p]) : (ℂ_[p])[X] :=
  C (exp (l*z)) * (expPoly t (-l)).comp (X + C z)

variable {l z : ℂ_[p]}

theorem adjust_coeff (hl : Small l) (hz : ‖z‖ ≤ 1) (t h : ℕ) :
    PCong t ((-l)^h / h.factorial) ((adjust t l z).coeff h) := by
  refine ⟨(hl.neg.norm_coeff h).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))), ?_⟩
  rw [adjust, coeff_C_mul, coeff_expPoly_comp, neg_mul, mul_left_comm,
    ← mul_one_sub]
  refine (norm_mul_le ..).trans ((mul_le_mul (hl.neg.norm_coeff h)
    ((hl.mul_right hz).norm_mul_error (t-h)) (norm_nonneg _) (by positivity)).trans ?_)
  rw [← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
  exact_mod_cast (show t ≤ h + (t-h) by omega)

variable {Z : Type} [Fintype Z] [DecidableEq Z] (F : Flow Z)

theorem adjust_jet (hl : Small l) (hz : ‖z‖ ≤ 1) (t : ℕ) :
    PCong.Mat t (F.step (-l)) (F.jet (adjust t l z)) := by
  rw [← F.jet_expPoly le_rfl]
  refine F.jet_pCong (fun i hi => ?_)
  rw [expPoly, coeff_pref _ hi]
  exact adjust_coeff hl hz t i

open Kernel

variable {n m : ℕ} {y y' : ℂ_[p]}

def point (p : ℕ) [Fact p.Prime] (a : Fin n) (j : Fin m) : ℂ_[p] :=
  coord a + (j.val : ℂ_[p])

theorem norm_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (a : Fin n) (j : Fin m) :
    ‖point p a j‖ ≤ 1 := by
  show point p a j ∈ integers _
  rw [point, coord, div_eq_mul_inv]
  exact add_mem (mul_mem (natCast_mem _ _) hn) (natCast_mem _ _)

theorem exp_point (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (a : Fin n) (j : Fin m) :
    exp (l * point p a j) = exp (l / n) ^ a.val * exp l ^ j.val := by
  have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
  rw [show l * point p a j = (l/n)*a.val + l*j.val by unfold point coord; ring,
    (ha.mul_right (natCast_mem (integers _) _)).exp_add
      (hl.mul_right (natCast_mem (integers _) _)),
    mul_comm (l/n), mul_comm l, ha.exp_nat_mul, hl.exp_nat_mul]

theorem split_term (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l)
    (hy : y = y' * exp (l / n)) (t : ℕ) (Q : (ℂ_[p])[X]) (i k j : Fin m) (a : Fin n) :
    term 1 (expPoly t (-l) * Q) y' i k a j =
      adjust t l (point p a j) * term (exp l) Q y i k a j := by
  have hwt : weight y' a =
      exp (l * point p a j) * (weight y a * (exp l)⁻¹ ^ j.val) := by
    have ha : Small (l / (n : ℂ_[p])) := by rw [div_eq_mul_inv]; exact hl.mul_right hn
    rw [weight, weight, exp_point hn hl, hy, mul_inv, mul_pow]
    have cancel {x : ℂ_[p]} (hx : Small x) (b : ℕ) : exp x ^ b * (exp x)⁻¹ ^ b = 1 := by
      rw [← mul_pow, ← hx.exp_neg, hx.mul_exp_neg, one_pow]
    conv_lhs => rw [← mul_one (y'⁻¹ ^ a.val), ← cancel ha a.val]
    conv_lhs => rw [← mul_one (_ / _), ← cancel hl j.val]
    ring
  have hz : shift a + (j.val : (ℂ_[p])[X]) = X + C (point p a j) := by
    rw [point, map_add, map_natCast, shift, add_assoc]
  rw [term_poly_mul, hz, adjust, term, term, layer, layer, hwt, inv_one, one_pow, map_one,
    one_mul, map_mul, map_mul]
  simp only [mul_comp, C_comp]
  ring

theorem split_block (hn : ‖(n : ℂ_[p])⁻¹‖ ≤ 1) (hl : Small l) (d t : ℕ)
    {T : ℕ} {u : Fin T → ℂ_[p]} (hu : ∀ i, ‖u i‖ ≤ 1)
    (hy : y = y' * exp (l / n)) (hr : y ^ n = exp l) (i k : Fin m) :
    let Q := param (scale n m T (Fintype.card Z) d) u
    PCong.Mat t
      (F.step (-l) * block F n (exp l) Q y i k)
      (block F n 1 (expPoly t (-l) * Q) y' i k) := by
  dsimp only
  simp only [block, Finset.mul_sum]
  refine PCong.Mat.sum fun a _ => PCong.Mat.sum fun j _ => ?_
  rw [split_term hn hl hy, map_mul]
  refine (adjust_jet F hl (norm_point hn a j) t).mul (PCong.Mat.refl fun z z' => ?_)
  have hs : ∀ i, u i ∈ integers _ := hu
  exact term_mem F of_pow_mem_integers hs (.of_mem hl.norm_exp_inv_le) hr i k j a z z'

end PBridge

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus
end
end
end
