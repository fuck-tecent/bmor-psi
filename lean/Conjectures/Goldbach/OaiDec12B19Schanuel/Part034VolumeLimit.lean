import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part065Final
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Spectrum.SingularValues
section

noncomputable section
section

namespace OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Diagonal of positive exponentials. -/
def keys (v : X → ℝ) : Matrix X X ℂ :=
  diagonal fun i => ↑(Real.exp (v i))

/-- An economy SVD with no ordering. -/
structure LogSVD (M : Matrix X Y ℂ) where
  /-- Log singular values. -/
  pitch : X → ℝ
  left : Matrix X X ℂ
  right : Matrix X Y ℂ
  left_mul : left * leftᴴ = 1
  right_mul : right * rightᴴ = 1
  eq_mul : M = left * keys pitch * right

section keys
variable (v w : X → ℝ)

omit [Fintype X] in
theorem keys_apply (i j : X) :
    keys v i j = if i = j then ↑(Real.exp (v i)) else 0 := by
  simp [keys, diagonal_apply]

omit [Fintype X] in
@[simp] theorem keys_zero : keys (0 : X → ℝ) = 1 := by
  ext
  simp [keys_apply, Matrix.one_apply]

omit [Fintype X] in
@[simp] theorem conjTranspose_keys : (keys v)ᴴ = keys v := by
  ext i j
  by_cases e : i = j
  · simp [keys_apply, e, -Complex.ofReal_exp]
  · simp [keys_apply, e, Ne.symm e]

theorem keys_add : keys (v + w) = keys v * keys w := by
  simp [keys, diagonal_mul_diagonal, Real.exp_add]

@[simp] theorem keys_neg_mul : keys (-v) * keys v = 1 := by
  rw [← keys_add, neg_add_cancel, keys_zero]

@[simp] theorem keys_mul_neg : keys v * keys (-v) = 1 := by
  rw [← keys_add, add_neg_cancel, keys_zero]

theorem det_keys :
    (keys v).det = ↑(Real.exp (∑ i, v i)) := by
  simp [keys, Real.exp_sum]
end keys

namespace LogSVD

variable {M : Matrix X Y ℂ}

@[simp]
theorem mul_left (s : LogSVD M) : s.leftᴴ * s.left = 1 :=
  mul_eq_one_comm.mp s.left_mul

theorem gram (s : LogSVD M) :
    M * Mᴴ = s.left * keys (s.pitch + s.pitch) * s.leftᴴ := by
  conv_lhs => rw [s.eq_mul]
  rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc s.right, s.right_mul, Matrix.one_mul,
      conjTranspose_keys, keys_add]
  simp only [Matrix.mul_assoc]

/-- Construct from any Gram diagonalization. -/
def ofGram (w : X → ℝ) (U : Matrix X X ℂ) (hU : U * Uᴴ = 1)
    (h : M * Mᴴ = U * keys (w + w) * Uᴴ) : LogSVD M where
  pitch := w
  left := U
  right := keys (-w) * Uᴴ * M
  left_mul := hU
  right_mul := by
    have hy : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_keys, Matrix.mul_assoc, ← Matrix.mul_assoc M, h, keys_add]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hy, Matrix.one_mul]
    rw [keys_mul_neg, Matrix.mul_one, keys_neg_mul]
  eq_mul := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (keys w),
      ← Matrix.mul_assoc (keys w), keys_mul_neg, Matrix.one_mul, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]

open scoped ComplexOrder in
theorem nonempty (hM : Function.Surjective M.mulVec) : Nonempty (LogSVD M) := by
  have hp : (M * Mᴴ).PosDef := by
    apply PosDef.mul_conjTranspose_self
    obtain ⟨N, hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hM
    intro v w e
    change v ᵥ* M = w ᵥ* M at e
    simpa [hN] using congrArg (fun x => x ᵥ* N) e
  have hh := hp.isHermitian
  let w : X → ℝ := fun i => Real.log (hh.eigenvalues i) / 2
  let U : Matrix X X ℂ := hh.eigenvectorUnitary
  refine ⟨ofGram w U hh.eigenvectorUnitary.2.2 ?_⟩
  have hd : keys (w + w) =
      diagonal (RCLike.ofReal ∘ hh.eigenvalues) := by
    unfold keys
    congr 1
    funext i
    change ((Real.exp (Real.log (hh.eigenvalues i) / 2 +
      Real.log (hh.eigenvalues i) / 2) : ℝ) : ℂ) = _
    rw [add_halves, Real.exp_log (hp.eigenvalues_pos i)]
    rfl
  rw [hd]
  exact hh.spectral_theorem

def choose (M : Matrix X Y ℂ) (hM : Function.Surjective M.mulVec) : LogSVD M :=
  Classical.choice (nonempty hM)

def twin (s : LogSVD M) : Matrix Y X ℂ :=
  s.rightᴴ * keys (-s.pitch) * s.leftᴴ

theorem mul_twin (s : LogSVD M) : M * s.twin = 1 := by
  conv_lhs => lhs; rw [s.eq_mul]
  unfold twin
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s.right, s.right_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (keys s.pitch), keys_mul_neg, Matrix.one_mul, s.left_mul]

theorem surjective (s : LogSVD M) : Function.Surjective M.mulVec :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨s.twin, s.mul_twin⟩

theorem gram_det (s : LogSVD M) :
    (M * Mᴴ).det = ↑(Real.exp (2 * ∑ i, s.pitch i)) := by
  conv_lhs => rw [s.gram]
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, s.left_mul, det_one, one_mul,
    det_keys, two_mul, ← Finset.sum_add_distrib]
  rfl

theorem gram_det_ne_zero (s : LogSVD M) :
    (M * Mᴴ).det ≠ 0 := by
  rw [s.gram_det]; exact_mod_cast Real.exp_pos _ |>.ne'

theorem log_gram (s : LogSVD M) :
    Real.log ‖(M * Mᴴ).det‖ = 2 * ∑ i, s.pitch i := by
  rw [s.gram_det, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp]

section square
variable {M : Matrix X X ℂ}

theorem mul_right (s : LogSVD M) : s.rightᴴ * s.right = 1 :=
  mul_eq_one_comm.mp s.right_mul

theorem det_ne_zero (s : LogSVD M) : M.det ≠ 0 :=
  (mul_ne_zero_iff.mp (det_mul M Mᴴ ▸ s.gram_det_ne_zero)).1

theorem log_det (s : LogSVD M) : Real.log ‖M.det‖ = ∑ i, s.pitch i := by
  have h := s.log_gram
  rw [det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, Real.log_pow] at h
  norm_num at h
  linarith

/-- Inverse with negated pitches, no permutation. -/
def dual (s : LogSVD M) : LogSVD s.twin where
  pitch := -s.pitch
  left := s.rightᴴ
  right := s.leftᴴ
  left_mul := by rw [conjTranspose_conjTranspose, s.mul_right]
  right_mul := by rw [conjTranspose_conjTranspose, s.mul_left]
  eq_mul := rfl
end square

section tensor

variable {Z T : Type} [Fintype Z] [Fintype T] [DecidableEq Z]
open scoped Kronecker

omit [Fintype X] [Fintype Z] in
theorem keys_kronecker
    (w : X → ℝ) (v : Z → ℝ) :
    keys w ⊗ₖ keys v = keys (fun i => w i.1 + v i.2) := by
  simp [keys, diagonal_kronecker_diagonal, Real.exp_add]

def kron {N : Matrix Z T ℂ} (s : LogSVD M) (t : LogSVD N) : LogSVD (M ⊗ₖ N) where
  pitch i := s.pitch i.1 + t.pitch i.2
  left := s.left ⊗ₖ t.left
  right := s.right ⊗ₖ t.right
  left_mul := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, s.left_mul,
    t.left_mul, one_kronecker_one]
  right_mul := by rw [conjTranspose_kronecker, ← mul_kronecker_mul, s.right_mul,
    t.right_mul, one_kronecker_one]
  eq_mul := by rw [← keys_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← s.eq_mul, ← t.eq_mul]

def sub (s : LogSVD M) (e : Z ≃ X) (f : T ≃ Y) : LogSVD (M.submatrix e f) where
  pitch := s.pitch ∘ e
  left := s.left.submatrix e e
  right := s.right.submatrix e f
  left_mul := by rw [conjTranspose_submatrix, submatrix_mul_equiv, s.left_mul, submatrix_one_equiv]
  right_mul := by rw [conjTranspose_submatrix, submatrix_mul_equiv, s.right_mul, submatrix_one_equiv]
  eq_mul := by
    rw [show keys _ = (keys s.pitch).submatrix e e by ext; simp [keys_apply],
      submatrix_mul_equiv, submatrix_mul_equiv, ← s.eq_mul]

end tensor

def iso (M : Matrix X Y ℂ) (h : M * Mᴴ = 1) : LogSVD M where
  pitch := 0
  left := 1
  right := M
  left_mul := by simp
  right_mul := h
  eq_mul := by simp

def ofKeys (w : X → ℝ) : LogSVD (keys w) where
  pitch := w
  left := 1
  right := 1
  left_mul := by simp
  right_mul := by simp
  eq_mul := by simp

def ofEq {N : Matrix X Y ℂ} (s : LogSVD M) (h : N = M) : LogSVD N where
  pitch := s.pitch
  left := s.left
  right := s.right
  left_mul := s.left_mul
  right_mul := s.right_mul
  eq_mul := h.trans s.eq_mul

def tune (s : LogSVD M) (a : ℝ) : LogSVD ((↑(Real.exp a) : ℂ) • M) where
  pitch i := s.pitch i + a
  left := s.left
  right := s.right
  left_mul := s.left_mul
  right_mul := s.right_mul
  eq_mul := by
    rw [show keys _ = (↑(Real.exp a) : ℂ) • keys s.pitch by
      ext i j
      simp [keys_apply, Real.exp_add, mul_comm],
      Matrix.mul_smul, Matrix.smul_mul, ← s.eq_mul]

end LogSVD

end OAI.NumberTheory.Transcendence.Schanuel.Spectrum

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics
section

/-!
First-order asymptotics for the direct sum rule (§B1).

A term of dimension `d` has log-price `x + b log d` where `b = h + t/2`,
`t` the thermal parameter λ. The exponent in the direct sum rule however
involves `w = width + t/2`. Extracting the leading dimension weight
gives a form with no need to handle `d=0` separately.
-/

noncomputable section
section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics

open Real

/-- Term appearing in the exponential sum. -/
def mass (d x w b : ℝ) : ℝ := d * Real.exp ((x - (w-b) * log d) / w)

@[simp]
theorem mass_zero (x w b : ℝ) : mass 0 x w b = 0 := by simp [mass]

theorem mass_eq {d x w b : ℝ} (hd : 0 < d) (hw : 0 < w) :
    mass d x w b = Real.exp ((x + b * log d) / w) := by
  unfold mass
  conv_lhs => lhs; rw [← exp_log hd]
  rw [← exp_add]
  congr 1
  field_simp
  ring

variable {I : Type} [Fintype I] {d : I → ℝ}

/-- Entropy contribution multiplied by total dimension. -/
def income (d : I → ℝ) : ℝ :=
  (∑ i, d i) * log (∑ i, d i) - ∑ i, d i * log (d i)

theorem income_nonneg (hd : ∀ i, 0 ≤ d i) : 0 ≤ income d := by
  unfold income
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i hi
  rw [← mul_sub]
  rcases (hd i).eq_or_lt with e | h
  · rw [← e, zero_mul]
  exact mul_nonneg h.le (sub_nonneg.mpr (log_le_log h
    (Finset.single_le_sum (fun j _ => hd j) hi)))

section exp
variable {x : I → ℝ} {y : ℝ}

private theorem logmean_lower (hd : ∀ i, 0 ≤ d i)
    (h : ∑ i, d i * exp (x i) ≤ (∑ i, d i) * exp y) :
    ∑ i, d i * x i ≤ (∑ i, d i) * y := by
  have aux := calc
    ∑ i, d i * x i - (∑ i, d i) * y + ∑ i, d i
        = ∑ i, d i * (x i - y + 1) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          simp [mul_add, mul_sub]
    _ ≤ ∑ i, d i * exp (x i - y) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (hd i)
    _ = (∑ i, d i * exp (x i)) / exp y := by simp [exp_sub, ← mul_div_assoc, Finset.sum_div]
    _ ≤ ∑ i, d i := (div_le_iff₀ (exp_pos y)).mpr h
  linarith only [aux]

private theorem logmean_upper {M : ℝ} (hd : ∀ i, 0 ≤ d i)
    (hx : ∀ i, 0 < d i → |x i| ≤ M) (hm : M ≤ 1)
    (h : (∑ i, d i) * exp y ≤ ∑ i, d i * exp (x i)) :
    (∑ i, d i) * y ≤ ∑ i, d i * x i + (∑ i, d i) * M ^ 2 := by
  have aux := calc
    (∑ i, d i) * (y + 1) ≤ (∑ i, d i) * exp y :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (Finset.sum_nonneg (fun i _ => hd i))
    _ ≤ ∑ i, d i * exp (x i) := h
    _ ≤ ∑ i, d i * (x i + M ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hd i).eq_or_lt with e | p
      · rw [← e, zero_mul, zero_mul]
      apply mul_le_mul_of_nonneg_left _ p.le
      have hx' := hx i p
      have h1 := abs_exp_sub_one_sub_id_le (hx'.trans hm)
      have h2 : x i ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx' _
      linarith only [(le_abs_self _).trans (h1.trans h2)]
  simp only [mul_add, mul_one, Finset.sum_add_distrib, add_le_add_iff_right] at aux
  rwa [← Finset.sum_mul] at aux

end exp

variable {x : I → ℝ} {y w b D : ℝ}

private theorem split :
    ∑ i, d i * ((x i - (w-b) * log (d i)) / w) =
    ((∑ i, d i * x i) - (w-b) * (∑ i, d i * log (d i))) / w := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl; intros; ring

/-- No remainder needed in the lower bound. -/
theorem lower (hd : ∀ i, 0 ≤ d i) (hD : D = ∑ i, d i) (hw : 0 < w)
    (h : ∑ i, mass (d i) (x i) w b ≤ mass D y w b) :
    ∑ i, d i * x i + (w-b) * income d ≤ D * y := by
  subst D
  have k := logmean_lower hd h
  rw [split, ← mul_div_assoc, div_le_div_iff_of_pos_right hw] at k
  unfold income
  linarith only [k]

theorem upper {M : ℝ} (hd : ∀ i, 0 ≤ d i) (hD : D = ∑ i, d i) (hw : 0 < w)
    (hx : ∀ i, 0 < d i → |x i - (w-b) * log (d i)| ≤ M) (hm : M ≤ w)
    (h : mass D y w b ≤ ∑ i, mass (d i) (x i) w b) :
    D * y ≤ ∑ i, d i * x i + (w-b) * income d + D * (M ^ 2 / w) := by
  subst D
  have l (i) (hi : 0 < d i) :
      |(x i - (w-b) * log (d i)) / w| ≤ M / w := by
    rw [abs_div, abs_of_pos hw]
    exact (div_le_div_iff_of_pos_right hw).mpr (hx i hi)
  have k := logmean_upper hd l ((div_le_one hw).mpr hm) h
  rw [split, div_pow, sq w, ← div_div, ← mul_div_assoc _ (_ / _) w, ← add_div,
      ← mul_div_assoc, div_le_div_iff_of_pos_right hw] at k
  unfold income
  linarith only [k]

theorem income_le (hd : ∀ i, 0 ≤ d i) :
    income d ≤ (∑ i, d i) * log (Fintype.card I) := by
  rcases isEmpty_or_nonempty I with h | h
  · simp [income]
  let c : ℝ := Fintype.card I
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 ≤ (∑ i, d i) := Finset.sum_nonneg (fun i _ => hd i)
  rcases hD.eq_or_lt with e | hD'
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp e.symm
    simp [income, fun i => hz i (Finset.mem_univ i)]

  have hl := lower (x := fun _ => 0) (y := log c) (w := 1) (b := 0) hd rfl one_pos
  simp only [mul_zero, Finset.sum_const_zero, zero_add, sub_zero, one_mul] at hl
  apply hl
  rw [mass_eq hD' one_pos, zero_mul, add_zero, div_one, exp_log hc]
  have h' : c = ∑ _ : I, (1 : ℝ) := by simp [c]
  rw [h']
  apply Finset.sum_le_sum
  intro i _
  rcases (hd i).eq_or_lt with e | hi
  · rw [← e, mass_zero]; exact zero_le_one
  rw [mass_eq hi one_pos]
  simp

open Filter Topology

variable {α : Type*} {l : Filter α}

theorem tends {f : I → α → ℝ} {g W B : α → ℝ} {r : ℝ}
    (hd : ∀ i, 0 ≤ d i) (hD : D = ∑ i, d i)
    (hf : ∀ i, Tendsto (f i) l (𝓝 (x i)))
    (hWB : Tendsto (fun a => W a - B a) l (𝓝 r))
    (hW : Tendsto W l atTop)
    (h : ∀ᶠ a in l, mass D (g a) (W a) (B a) =
      ∑ i, mass (d i) (f i a) (W a) (B a)) :
    Tendsto (fun a => D * g a) l (𝓝 (∑ i, d i * x i + r * income d)) := by
  let k (i) := |x i - r * log (d i)| + 1
  have hk (i) : 0 ≤ k i := add_nonneg (abs_nonneg _) zero_le_one
  let M := ∑ i, k i
  have hv : ∀ᶠ a in l, ∀ i, |f i a - (W a - B a) * log (d i)| ≤ M := by
    rw [Filter.eventually_all]
    intro i
    have t := ((hf i).sub (hWB.mul_const (log (d i)))).abs
    exact t.eventually (ge_mem_nhds ((show |x i - r * log (d i)| < k i from
        lt_add_one _).trans_le (Finset.single_le_sum (fun j _ => hk j) (Finset.mem_univ i))))

  have tf := (tendsto_finsetSum Finset.univ (fun i _ => (hf i).const_mul (d i))).add
    (hWB.mul_const (income d))
  have tu := tf.add (((tendsto_const_nhds (x := M ^ 2)).div_atTop hW).const_mul D)
  rw [mul_zero, add_zero] at tu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tf tu
  · filter_upwards [hW.eventually (eventually_gt_atTop 0), h] with a ha he
    exact lower hd hD ha he.ge
  · filter_upwards [hW.eventually (eventually_gt_atTop 0),
      hW.eventually (eventually_ge_atTop M), h, hv] with a ha hm he hv'
    exact upper hd hD ha (fun i _ => hv' i) hm he.le

theorem mass_rpow {d p w b : ℝ} (hd : 0 < d) (hp : 0 < p) (hw : 0 < w) :
    mass d (log p - b * log d) w b = p ^ w⁻¹ := by
  rw [mass_eq hd hw, sub_add_cancel, Real.rpow_def_of_pos hp, div_eq_mul_inv]

/-- Equal dimensions one; uniform remainder for bounded pitches. -/
theorem equal [Nonempty I] {M : ℝ} (hw : 0 < w)
    (hx : ∀ i, |x i| ≤ M) (hm : M ≤ w)
    (h : mass (Fintype.card I) y w w = ∑ i, exp (x i / w)) :
    let m := (∑ i, x i) / Fintype.card I
    m ≤ y ∧ y ≤ m + M ^ 2 / w := by
  dsimp only
  have hc : (Fintype.card I : ℝ) = ∑ _ : I, (1 : ℝ) := by simp
  have hc' : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : mass (Fintype.card I) y w w = ∑ i, mass 1 (x i) w w := by rw [h]; simp [mass]
  have hl := lower (fun _ => zero_le_one) hc hw h'.ge
  have ht : ∀ i, (0 : ℝ) < 1 → |x i - (w-w) * log 1| ≤ M := by simpa using hx
  have hu := upper (fun _ => zero_le_one) hc hw ht hm h'.le
  simp only [one_mul, sub_self, zero_mul, add_zero] at hl hu
  constructor
  · rw [div_le_iff₀' hc']; exact hl
  · rw [← sub_le_iff_le_add, le_div_iff₀' hc', mul_sub, sub_le_iff_le_add]
    exact hu

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
section

/-!
# Pitch bounds and Hilbert operator norm

For full-row-rank matrices, the operator norm is the largest exponential pitch.
And the smallest pitch controls the smallest norm of a right inverse.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open Matrix
open scoped Matrix.Norms.L2Operator

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem norm_gram (A : Matrix X Y ℂ) : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq]
    using l2_opNorm_conjTranspose_mul_self Aᴴ

theorem norm_mul_right (A : Matrix X Y ℂ) {U : Matrix Y Z ℂ} (h : U * Uᴴ = 1) :
    ‖A * U‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← norm_gram, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, h, Matrix.one_mul, norm_gram]

theorem norm_mul_left {U : Matrix X Y ℂ} (h : Uᴴ * U = 1) (A : Matrix Y Z ℂ) :
    ‖U * A‖ = ‖A‖ := by
  rw [← l2_opNorm_conjTranspose, conjTranspose_mul, norm_mul_right, l2_opNorm_conjTranspose]
  rwa [conjTranspose_conjTranspose]

theorem norm_keys_le {w : X → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖keys w‖ ≤ r ↔ ∀ i, Real.exp (w i) ≤ r := by
  rw [keys, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_keys_le_exp {w : X → ℝ} {a : ℝ} :
    ‖keys w‖ ≤ Real.exp a ↔ ∀ i, w i ≤ a := by
  simp only [norm_keys_le (Real.exp_pos a).le, Real.exp_le_exp]

namespace LogSVD

variable {M : Matrix X Y ℂ} {a : ℝ}

theorem norm_keys (s : LogSVD M) : ‖keys s.pitch‖ = ‖M‖ := by
  conv_rhs => rw [s.eq_mul]
  rw [norm_mul_right _ s.right_mul, norm_mul_left s.mul_left]

theorem exp_pitch_le (s : LogSVD M) (i : X) : Real.exp (s.pitch i) ≤ ‖M‖ :=
  (norm_keys_le (norm_nonneg M)).mp s.norm_keys.le i

theorem norm_le_exp (s : LogSVD M) : ‖M‖ ≤ Real.exp a ↔ ∀ i, s.pitch i ≤ a := by
  rw [← s.norm_keys, norm_keys_le_exp]

end LogSVD

theorem norm_le_one {U : Matrix X Y ℂ} (h : U * Uᴴ = 1) : ‖U‖ ≤ 1 := by
  rw [← Real.exp_zero, (LogSVD.iso U h).norm_le_exp]
  exact fun _ => le_rfl

namespace LogSVD

variable {M : Matrix X Y ℂ} {a : ℝ}

omit [DecidableEq Y] in
theorem norm_left_le (s : LogSVD M) : ‖s.left‖ ≤ 1 := norm_le_one s.left_mul
theorem norm_right_le (s : LogSVD M) : ‖s.right‖ ≤ 1 := norm_le_one s.right_mul

theorem norm_twin (s : LogSVD M) : ‖s.twin‖ = ‖keys (-s.pitch)‖ := by
  rw [twin, norm_mul_right, norm_mul_left]
  · rw [conjTranspose_conjTranspose, s.right_mul]
  · rw [conjTranspose_conjTranspose, s.mul_left]

theorem norm_twin_le_exp (s : LogSVD M) :
    ‖s.twin‖ ≤ Real.exp a ↔ ∀ i, -s.pitch i ≤ a := by
  rw [s.norm_twin, norm_keys_le_exp]
  rfl

omit [DecidableEq Y] in
theorem twin_mul (s : LogSVD M) : s.twin * M = s.rightᴴ * s.right := by
  conv_lhs => rhs; rw [s.eq_mul]
  rw [twin, Matrix.mul_assoc, Matrix.mul_assoc s.left,
    ← Matrix.mul_assoc s.leftᴴ, s.mul_left, Matrix.one_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (keys _), keys_neg_mul, Matrix.one_mul]

theorem norm_twin_min (s : LogSVD M) {N : Matrix Y X ℂ} (h : M * N = 1) :
    ‖s.twin‖ ≤ ‖N‖ := by
  rw [← Matrix.mul_one s.twin, ← h, ← Matrix.mul_assoc, s.twin_mul,
    Matrix.mul_assoc, norm_mul_left (U := s.rightᴴ)]
  · exact (l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) s.norm_right_le)
  · rw [conjTranspose_conjTranspose, s.right_mul]

theorem abs_pitch_le (s : LogSVD M) (hM : ‖M‖ ≤ Real.exp a) {N : Matrix Y X ℂ}
    (h : M * N = 1) (hN : ‖N‖ ≤ Real.exp a) (i : X) : |s.pitch i| ≤ a :=
  abs_le.mpr ⟨neg_le.mp (s.norm_twin_le_exp.mp ((s.norm_twin_min h).trans hN) i),
    s.norm_le_exp.mp hM i⟩

theorem abs_pitch_iff (s : LogSVD M) :
    (∀ i, |s.pitch i| ≤ a) ↔
      ‖M‖ ≤ Real.exp a ∧ ∃ N : Matrix Y X ℂ, M * N = 1 ∧ ‖N‖ ≤ Real.exp a := by
  constructor
  · intro hs
    exact ⟨s.norm_le_exp.mpr (fun i => (abs_le.mp (hs i)).2),
      s.twin, s.mul_twin, s.norm_twin_le_exp.mpr (fun i => neg_le.mpr (abs_le.mp (hs i)).1)⟩
  · rintro ⟨hM, N, h, hN⟩
    exact s.abs_pitch_le hM h hN

end LogSVD

omit [DecidableEq Y]

/-- Collapsed total log-volume at thermal parameter one, useful at other parameters by scaling. -/
def depth (M : Matrix X Y ℂ) := Real.log ‖(M * Mᴴ).det‖ / 2

theorem LogSVD.depth_eq {M : Matrix X Y ℂ} (s : LogSVD M) :
    depth M = ∑ i, s.pitch i := by
  rw [depth, s.log_gram]
  ring

theorem depth_of_iso (M : Matrix X Y ℂ) (h : M * Mᴴ = 1) : depth M = 0 := by
  simp [depth, h]

theorem depth_square (M : Matrix X X ℂ) : depth M = Real.log ‖M.det‖ := by
  rw [depth, det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, Real.log_pow]
  push_cast
  ring

theorem depth_mul_of_surjective {A : Matrix X X ℂ} {M : Matrix X Y ℂ}
    (h : Function.Surjective (A * M).mulVec) : depth (A * M) = depth A + depth M := by
  have he : ((A * M) * (A * M)ᴴ).det = (A * Aᴴ).det * (M * Mᴴ).det := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M,
      det_mul, det_mul, det_mul]
    ring
  have k := (LogSVD.choose _ h).gram_det_ne_zero
  rw [he, mul_ne_zero_iff] at k
  rw [depth, he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr k.1)
    (norm_ne_zero_iff.mpr k.2), add_div, depth, depth]

/-- If a full-row-rank matrix lies over two isometric row matrices, their
rows differ by a unitary matrix. -/
theorem row_change_unitary {U V : Matrix X Y ℂ}
    (hu : U * Uᴴ = 1) (hv : V * Vᴴ = 1) {A B : Matrix X X ℂ}
    (ha : Function.Surjective A.mulVec) (h : A * U = B * V) :
    ∃ R : Matrix X X ℂ, R * Rᴴ = 1 ∧ U = R * V := by
  obtain ⟨A', ha'⟩ := mulVec_surjective_iff_exists_right_inverse.mp ha
  have he : U = A' * B * V := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, mul_eq_one_comm.mp ha', Matrix.one_mul]
  refine ⟨_, ?_, he⟩
  rw [he, conjTranspose_mul, Matrix.mul_assoc (A' * B),
      ← Matrix.mul_assoc V, hv, Matrix.one_mul] at hu
  exact hu

theorem LogSVD.right_change {A : Matrix X X ℂ} {M N : Matrix X Y ℂ}
    (s : LogSVD M) (t : LogSVD N) (h : N = A * M) :
    ∃ R : Matrix X X ℂ, R * Rᴴ = 1 ∧ t.right = R * s.right := by
  refine row_change_unitary t.right_mul s.right_mul
    (A := t.left * keys t.pitch) (B := A * (s.left * keys s.pitch)) ?_ ?_
  · exact mulVec_surjective_iff_exists_right_inverse.mpr
      ⟨keys (-t.pitch) * t.leftᴴ, by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (keys t.pitch),
          keys_mul_neg, Matrix.one_mul, t.left_mul]⟩
  · rw [← t.eq_mul, Matrix.mul_assoc A, ← s.eq_mul]
    exact h

omit [DecidableEq Z]

/-- Gram for switching on an additional family of columns vs identity. -/
theorem depth_switch {M : Matrix X Y ℂ} (s : LogSVD M)
    {N : Matrix X Z ℂ} (h : N * Nᴴ = 1 + M * Mᴴ) :
    depth N = ∑ i, Real.log (1 + Real.exp (2 * s.pitch i)) / 2 := by
  have h1 : N * Nᴴ = s.left * (1 + keys (s.pitch + s.pitch)) * s.leftᴴ := by
    rw [h, s.gram, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s.left_mul]
  have h2 : 1 + keys (s.pitch + s.pitch) =
      diagonal (fun i => ((1 + Real.exp (2 * s.pitch i) : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, keys_apply, diagonal_apply, two_mul, Pi.add_apply]
    split
    · push_cast; rfl
    · rw [add_zero]
  rw [depth, h1, det_mul, det_mul, mul_right_comm, ← det_mul, s.left_mul, det_one,
    one_mul, h2, det_diagonal, norm_prod]
  have hz (i : X) :
      ‖((1 + Real.exp (2 * s.pitch i) : ℝ) : ℂ)‖ = 1 + Real.exp (2 * s.pitch i) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [hz]
  rw [Real.log_prod (by intros; positivity), Finset.sum_div]

theorem depth_switch_bounds {M : Matrix X Y ℂ} (s : LogSVD M)
    {N : Matrix X Z ℂ} (h : N * Nᴴ = 1 + M * Mᴴ) :
    depth N - ∑ i, max (s.pitch i) 0 ∈
      Set.Icc 0 (Fintype.card X * (Real.log 2 / 2)) := by
  rw [depth_switch s h, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro i _
    have ha : Real.exp (2 * s.pitch i) ≤ 1 + Real.exp (2 * s.pitch i) :=
      le_add_of_nonneg_left zero_le_one
    have hb : 1 ≤ 1 + Real.exp (2 * s.pitch i) :=
      le_add_of_nonneg_right (Real.exp_pos _).le
    have h1 := Real.log_le_log (Real.exp_pos _) ha
    rw [Real.log_exp] at h1
    have h2 := Real.log_nonneg hb
    rw [sub_nonneg, max_le_iff]
    constructor <;> linarith only [h1, h2]
  · rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    have h' : 1 + Real.exp (2 * s.pitch i) ≤ 2 * Real.exp (2 * max (s.pitch i) 0) := by
      rw [two_mul (Real.exp _)]
      exact add_le_add (Real.one_le_exp (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) (by positivity)))
    have h1 := Real.log_le_log (by positivity) h'
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h1
    linarith only [h1]

end OAI.NumberTheory.Transcendence.Schanuel.Spectrum

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {I X Y Z : Type}

/-- A coordinate splitting that isolates the image of M in a right block. -/
structure Split [Fintype X] [Fintype Y] (M : Matrix Y X ℂ) where
  J : Type
  [fintype : Fintype J]
  mat : Matrix (J ⊕ X) Y ℂ
  surj : Surj mat
  inj : Inj mat
  pad (x) : mat *ᵥ M *ᵥ x = PP.pad J x

instance fieldsch19252p0 : OAI.schProjectionType (@Split.fintype) := @Split.fintype

section
variable [Fintype X] [Fintype Y]

variable {M : Matrix Y X ℂ}

lemma Surj.card_le (h : Surj M) : Fintype.card Y ≤ Fintype.card X := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := M.mulVecLin) h

lemma Inj.card_le (h : Inj M) : Fintype.card X ≤ Fintype.card Y := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := M.mulVecLin) h

lemma Inj.exists_split (h : Inj M) : Nonempty (Split M) := by
  let e := LinearEquiv.ofInjective M.mulVecLin h
  obtain ⟨q,hq⟩ := M.mulVecLin.range.exists_isCompl
  let f := (Module.finBasis ℂ q).equivFun.symm
  let J := Fin (Module.finrank ℂ q)
  let g := LinearEquiv.sumArrowLequivProdArrow J X ℂ ℂ ≪≫ₗ f.prodCongr e ≪≫ₗ
    q.prodEquivOfIsCompl _ hq.symm
  refine ⟨⟨J, LinearMap.toMatrix' g.symm.toLinearMap, ?_, ?_, ?_⟩⟩
  · intro x
    exact ⟨g x, by rw [LinearMap.toMatrix'_mulVec]; exact g.symm_apply_apply x⟩
  · intro x y hxy
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hxy
    exact g.symm.injective hxy
  · intro x
    rw [LinearMap.toMatrix'_mulVec]
    apply g.injective
    change g (g.symm _) = (f 0).val + M *ᵥ x
    rw [g.apply_symm_apply, map_zero, Submodule.coe_zero, zero_add]

def Inj.split (h : Inj M) : Split M := Classical.choice h.exists_split

end

lemma Surj.codiag [Fintype X] [Fintype Y] [DecidableEq Y] (M : Matrix Y X ℂ) :
    Surj (fromCols M (1 : Matrix Y Y ℂ)) := fun y =>
  ⟨PP.pad X y, by rw [PP.pad, fromCols_mulVec_sumElim, mulVec_zero, one_mulVec, zero_add]⟩

lemma Inj.graph [Fintype X] [DecidableEq X] (M : Matrix Y X ℂ) :
    Inj (fromRows (1 : Matrix X X ℂ) M) := by
  intro x y h
  rw [fromRows_mulVec, fromRows_mulVec, one_mulVec, one_mulVec] at h
  exact funext fun i => congrFun h (.inl i)

namespace PP

/-- Condition the left block of the output. -/
abbrev fiber (p : PP (X ⊕ Y)) [Fintype X] : PP Y where
  K := p.K ⊕ X
  gen := p.gen.rows _ (Equiv.sumAssoc ..).injective

variable [Fintype X] [Fintype Y]

/-- Pull back a PP along an injective matrix, using a noncanonical splitting. -/
abbrev pull (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M) : PP X :=
  (q.push h.split.mat h.split.surj).fiber

/-- Adjoin a linear image. -/
abbrev merge [DecidableEq Y] (p : PP X) (q : PP Y) (M : Matrix Y X ℂ) : PP Y :=
  (p.sum q).push _ (Surj.codiag M)

/-- Require membership after applying M. -/
abbrev guardAlong [DecidableEq X] (p : PP X) (q : PP Y) (M : Matrix Y X ℂ) : PP X :=
  (p.sum q).pull _ (Inj.graph M)

/-- Dimension overhead in a presentation. -/
def size (p : PP X) : ℝ := Fintype.card (p.K ⊕ X)

lemma size_eq (p : PP X) : p.size = Fintype.card p.K + (Fintype.card X : ℝ) := by
  simp [size]
lemma size_nonneg (p : PP X) : 0 ≤ p.size := Nat.cast_nonneg _
lemma dim_le_size (p : PP X) : (Fintype.card X : ℝ) ≤ p.size := by
  rw [size_eq]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

@[simp] lemma size_pp (g : Gen X) : g.pp.size = Fintype.card X := by
  simp [Gen.pp, size_eq]

@[simp] lemma size_reindex (p : PP X) (e : X ≃ Y) : (p.reindex e).size = p.size := by
  simp [size_eq, reindex, Fintype.card_congr e]

lemma size_push_le (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).size ≤ p.size := by
  rw [size_eq, size_eq]
  exact add_le_add le_rfl (Nat.cast_le.mpr h.card_le)

@[simp] lemma size_fiber (p : PP (X ⊕ Y)) : p.fiber.size = p.size := by
  simp [fiber, size_eq, add_assoc]

@[simp] lemma size_pull (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M) :
    (q.pull M h).size = q.size := by
  rw [pull, size_fiber, size_eq, size_eq,
    le_antisymm h.split.surj.card_le h.split.inj.card_le]


@[simp] lemma size_prod (p : PP X) (q : PP Y) :
    (p.prod q).size = p.size * q.size := by
  simp [size_eq, prod, add_mul, mul_add, add_assoc]
  exact add_left_comm ..

@[simp] lemma size_sigma [Fintype I] [Nonempty I] {A : I → Type} [∀ i, Fintype (A i)]
    (ps : ∀ i, PP (A i)) :
    (sigma ps).size = ∑ i, (ps i).size := by
  simp [size_eq, sigma, Fintype.card_sigma, Finset.sum_add_distrib]

@[simp] lemma size_sum (p : PP X) (q : PP Y) :
    (p.sum q).size = p.size + q.size := by
  simp [size_eq, sum, sigma, reindex, Fintype.card_sigma, sides]
  abel

omit [Fintype X] [Fintype Y] in
lemma rad_sum_le (p : PP X) (q : PP Y) :
    (p.sum q).portLayout.rad ≤ max p.portLayout.rad q.portLayout.rad := by
  apply PortLayout.rad_sigma_le (fun b => (sides p q b).portLayout)
  rintro (_|_)
  · exact le_max_left ..
  · exact le_max_right ..

omit [Fintype Y] in
lemma sol_push (p : PP X) (M : Matrix Y X ℂ) (h : Surj M)
    (v : p.portLayout.port → ℂ) (y : Y → ℂ) :
    (p.push M h).Sol v y ↔ ∃ x, p.Sol v x ∧ M *ᵥ x = y := by
  unfold Sol push Gen.push
  dsimp
  rw [← mulVec_mulVec, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]

  constructor
  · intro h
    refine ⟨(p.gen.mat *ᵥ v) ∘ Sum.inr, ?_, funext fun i => congrFun h (.inr i)⟩
    ext (i|i)
    · exact congrFun h (.inl i)
    · rfl
  · rintro ⟨x,h,rfl⟩
    rw [h]
    rfl

omit [Fintype Y] in
lemma sol_fiber (p : PP (X ⊕ Y)) (v : p.portLayout.port → ℂ) (y : Y → ℂ) :
    p.fiber.Sol v y ↔ p.Sol v (pad X y) := by
  constructor
  · intro h
    ext (k|x)
    · exact congrFun h (.inl (.inl k))
    · cases x with
      | inl x => exact congrFun h (.inl (.inr x))
      | inr x => exact congrFun h (.inr x)
  · intro h
    ext ((k|x)|i)
    · exact congrFun h (.inl k)
    · exact congrFun h (.inr (.inl x))
    · exact congrFun h (.inr (.inr i))

lemma sol_pull (q : PP Y) (M : Matrix Y X ℂ) (h : Inj M)
    (v : q.portLayout.port → ℂ) (x : X → ℂ) :
    (q.pull M h).Sol v x ↔ q.Sol v (M *ᵥ x) := by
  unfold pull; rw [sol_fiber, sol_push]
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [← h.split.inj (e.trans (h.split.pad x).symm)]
  · intro hx
    exact ⟨_,hx,h.split.pad x⟩

omit [Fintype X] [Fintype Y] in
lemma sol_reindex (p : PP X) (e : X ≃ Y)
    (v : p.portLayout.port → ℂ) (y : Y → ℂ) :
    (p.reindex e).Sol v y ↔ p.Sol v (y ∘ e) := by
  constructor
  · intro h
    ext (k|i)
    · exact congrFun h (.inl k)
    · have H := congrFun h (.inr (e i))
      change (p.gen.mat *ᵥ v) (.inr (e.symm (e i))) = y (e i) at H
      rwa [e.symm_apply_apply] at H
  · intro h
    ext (k|i)
    · exact congrFun h (.inl k)
    · exact (congrFun h (.inr (e.symm i))).trans (congrArg y (e.apply_symm_apply i))

lemma sol_sigma [Fintype I] [Nonempty I] {A : I → Type} (ps : ∀ i, PP (A i))
    (v : (sigma ps).portLayout.port → ℂ) (x : Sigma A → ℂ) :
    (sigma ps).Sol v x ↔ ∀ i,
      (ps i).Sol (v ∘ PortLayout.tag (fun i => (ps i).portLayout) i) (fun a => x ⟨i,a⟩) := by
  have H := Gen.sigmaMat_mulVec (fun i => (ps i).gen) v
  constructor
  · intro h i
    ext (k|a)
    · exact (H i (.inl k)).symm.trans (congrFun h (.inl ⟨i,k⟩))
    · exact (H i (.inr a)).symm.trans (congrFun h (.inr ⟨i,a⟩))
  · intro h
    ext (⟨i,k⟩|⟨i,a⟩)
    · exact (H i (.inl k)).trans (congrFun (h i) (.inl k))
    · exact (H i (.inr a)).trans (congrFun (h i) (.inr a))

omit [Fintype X] [Fintype Y] in
lemma sol_sum (p : PP X) (q : PP Y)
    (v : (p.sum q).portLayout.port → ℂ) (x : X ⊕ Y → ℂ) :
    (p.sum q).Sol v x ↔
      p.Sol (v ∘ PortLayout.tag (fun b => (sides p q b).portLayout) false) (x ∘ Sum.inl) ∧
      q.Sol (v ∘ PortLayout.tag (fun b => (sides p q b).portLayout) true) (x ∘ Sum.inr) := by
  unfold sum; rw [sol_reindex, sol_sigma, Bool.forall_bool]
  rfl

omit [Fintype X] in
lemma sol_pp (g : Gen X) (v : g.portLayout.port → ℂ) (x : X → ℂ) :
    g.pp.Sol v x ↔ g.mat *ᵥ v = x := by
  constructor
  · intro h
    exact funext fun i => congrFun h (.inr i)
  · intro h
    ext (_|i)
    · contradiction
    · exact congrFun h i

end PP
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix

namespace Gen

/-- Base set of wires with specified placement. -/
abbrev pulse {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Tensor.Layout ℝ X) : Gen X where
  portLayout := { port := X, net := net }
  mat := (1 : Matrix X X ℂ)
  surj := Surj.one

/-- Small generator with price error allowance and size allowance.

Informally, rows lie in the span of rows of a tagged sum of products of
single wires. Its total number of rows must fit within the size allowance.
Charging an error as well at each sum lets us pay for tags. Arbitrary linear
operations are allowed on rows (not on the column indices).

For a presentation p (with equations), test p.gen. The equations
do not themselves need to be controlled beyond this. -/
inductive Small : {X : Type} → Gen X → ℝ → ℝ → Prop
  | mono {X : Type} {g : Gen X} {a m b n : ℝ}
      (s : Small g a m) (h : a ≤ b) (k : m ≤ n) : Small g b n
  | wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
      Small (Gen.wire y X) 0 (Fintype.card X)
  | pulse {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] (net : Tensor.Layout ℝ X) :
      Small (Gen.pulse net) 0 (Fintype.card X)
  | void {X : Type} [IsEmpty X] (g : Gen X) : Small g 0 0
  | push {X Y : Type} [Fintype X] {g : Gen X} {a m : ℝ} (s : Small g a m)
      (M : Matrix Y X ℂ) (h : Surj M) : Small (g.push M h) a m
  | rows {X Y : Type} {g : Gen X} {a m : ℝ} (s : Small g a m)
      (f : Y → X) (h : Function.Injective f) : Small (g.rows f h) a m
  | prod {X Y : Type} {g : Gen X} {k : Gen Y} {a m b n : ℝ}
      (s : Small g a m) (t : Small k b n) :
      Small (g.prod k) (a+b) (m*n)
  | sigma {I : Type} [Fintype I] [Nonempty I] {X : I → Type} {g : ∀ i, Gen (X i)}
      {a : ℝ} {m : I → ℝ} (s : ∀ i, Small (g i) a (m i))
      (r : ℝ) (hr : ∀ i, (g i).portLayout.rad ≤ r) :
      Small (Gen.sigma g) (a + 4 * r * Real.log (Fintype.card I)) (∑ i, m i)

lemma Small.err_nonneg {X : Type} {g : Gen X} {a m : ℝ}
    (s : Small g a m) : 0 ≤ a := by
  induction s with
  | mono _ h _ ih => exact ih.trans h
  | wire | pulse | void => exact le_rfl
  | push | rows => assumption
  | prod _ _ ih j => exact add_nonneg ih j
  | @sigma I _ _ _ g _ _ _ r hr ih =>
    let i : I := Classical.ofNonempty
    exact add_nonneg (ih i) (mul_nonneg
      (mul_nonneg (by norm_num) ((g i).portLayout.rad_nonneg.trans (hr i)))
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))

lemma Small.size_nonneg {X : Type} {g : Gen X} {a m : ℝ}
    (s : Small g a m) : 0 ≤ m := by
  induction s with
  | mono _ _ h ih => exact ih.trans h
  | wire | pulse => exact Nat.cast_nonneg _
  | void => exact le_rfl
  | push | rows => assumption
  | prod _ _ ih j => exact mul_nonneg ih j
  | sigma _ _ _ ih => exact Finset.sum_nonneg fun i _ => ih i

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension
section

/-!
# Small generator dimension accounting
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {X Y : Type}

theorem Surj.dim_bound [Fintype X] [Fintype Y] {M : Matrix Y X ℂ} (h : Surj M) :
    Fintype.card Y ≤ Fintype.card X := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (show Surjective M.mulVecLin from h)

theorem Gen.finite_rows (g : Gen Y) : Finite Y := by
  by_contra! hn
  let i := (Fin.valEmbedding (n := (Fintype.card g.portLayout.port).succ)).trans
    (Infinite.natEmbedding Y)
  simpa using (g.surj.rows i.injective).dim_bound

theorem Gen.Small.ncard {g : Gen X} {a d : ℝ} (s : Small g a d) :
    (Nat.card X : ℝ) ≤ d := by
  induction s with
  | mono _ _ h ih => exact ih.trans h
  | wire | pulse => rw [Nat.card_eq_fintype_card]
  | void => simp
  | @push X Y _ g _ _ _ M h ih =>
    have := (g.push M h).finite_rows
    let := Fintype.ofFinite Y
    refine le_trans ?_ ih
    simp only [Nat.card_eq_fintype_card]
    exact_mod_cast h.dim_bound
  | @rows X Y g _ _ _ f hf ih =>
    have := g.finite_rows
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans ih
  | prod s t hs ht =>
    rw [Nat.card_prod, Nat.cast_mul]
    exact mul_le_mul hs ht (Nat.cast_nonneg _) s.size_nonneg
  | @sigma I _ _ X g _ _ _ _ _ ih =>
    have := fun i => (g i).finite_rows
    rw [Nat.card_sigma, Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => ih i

theorem Gen.Small.card [Fintype X] {g : Gen X} {a d : ℝ} (s : Small g a d) :
    (Fintype.card X : ℝ) ≤ d := by
  rw [← Nat.card_eq_fintype_card]
  exact s.ncard

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
section

/-!
Sites on the thermal wall and far horizontal hubs (§B).
We use the existing Gaussian width lemmas (`Tensor.Flat.Geometry`)
to compute the width contribution to a hub asymptotic.
-/

noncomputable section
section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Tensor Flat Filter Topology
open scoped RealInnerProductSpace

/-- Location by physical planar coordinates. -/
def loc (x y : ℝ) : Plane := !₂[x, y]

def wall (y : ℝ) : Plane := loc 0 y

inductive Side
| east
| west
deriving DecidableEq, Repr

def Side.flip : Side → Side
| east => west
| west => east

def Side.sign : Side → ℝ
| east => 1
| west => -1

/-- A hub on horizontal axis. -/
def Side.hub (s : Side) (h : ℝ) : Plane := loc (s.sign * h) 0

@[simp] theorem loc_x (x y : ℝ) : loc x y 0 = x := by simp [loc]
@[simp] theorem loc_y (x y : ℝ) : loc x y 1 = y := by simp [loc]

@[simp] theorem wall_x (y : ℝ) : wall y 0 = 0 := loc_x _ _
@[simp] theorem wall_y (y : ℝ) : wall y 1 = y := loc_y _ _

@[simp] theorem loc_zero : loc 0 0 = 0 := by ext i; fin_cases i <;> simp
@[simp] theorem wall_zero : wall 0 = 0 := loc_zero

theorem ext_loc (g : Plane) : loc (g 0) (g 1) = g := by ext i; fin_cases i <;> simp

theorem inner_loc (x y : ℝ) (g : Plane) :
    ⟪loc x y, g⟫ = x * g 0 + y * g 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem dist_loc_sq (x y x' y' : ℝ) :
    dist (loc x y) (loc x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq]

theorem dist_loc (x y x' y' : ℝ) :
    dist (loc x y) (loc x' y') = Real.sqrt ((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [← dist_loc_sq, Real.sqrt_sq dist_nonneg]

theorem dist_wall (y y' : ℝ) :
    dist (wall y) (wall y') = |y - y'| := by
  simp [wall, dist_loc, Real.sqrt_sq_eq_abs]

theorem wall_injective : Function.Injective wall :=
  Function.LeftInverse.injective (g := fun p => p 1) fun _ => wall_y _

namespace Side
variable (s : Side)

@[simp] theorem sign_east : east.sign = 1 := rfl
@[simp] theorem sign_west : west.sign = -1 := rfl
@[simp] theorem flip_flip : s.flip.flip = s := by cases s <;> rfl
@[simp] theorem sign_flip : s.flip.sign = -s.sign := by cases s <;> simp [flip]
@[simp] theorem abs_sign : |s.sign| = 1 := by cases s <;> simp
@[simp] theorem sq_sign : s.sign ^ 2 = 1 := by cases s <;> simp

@[simp] theorem hub_x (h : ℝ) : s.hub h 0 = s.sign * h := loc_x _ _
@[simp] theorem hub_y (h : ℝ) : s.hub h 1 = 0 := loc_y _ _
@[simp] theorem hub_zero : s.hub 0 = 0 := by simp [hub]

theorem flip_hub (h : ℝ) : s.flip.hub h = s.hub (-h) := by
  simp [hub]

theorem dist_hub (h h' : ℝ) :
    dist (s.hub h) (s.hub h') = |h - h'| := by
  simp [hub, dist_loc, ← mul_sub, mul_pow, Real.sqrt_sq_eq_abs]

theorem hub_ne_wall {h : ℝ} (hh : h ≠ 0) (y : ℝ) :
    s.hub h ≠ wall y := by
  intro e
  have t := congrArg (fun p : Plane => p 0) e
  cases s <;> simp [hh] at t

theorem hub_ne_flip {h : ℝ} (hh : h ≠ 0) :
    s.hub h ≠ s.flip.hub h := by
  rw [← dist_ne_zero, flip_hub, dist_hub]
  simpa [← two_mul] using hh

/-- Hub distance to a fixed location with horizontal coordinate `sign * x`. -/
theorem dist_hub_loc (h x y : ℝ) :
    dist (s.hub h) (loc (s.sign * x) y) = Real.sqrt ((h - x) ^ 2 + y ^ 2) := by
  simp [hub, dist_loc, ← mul_sub, mul_pow]

theorem dist_hub_wall (h y : ℝ) :
    dist (s.hub h) (wall y) = Real.sqrt (h ^ 2 + y ^ 2) := by
  simpa [wall] using s.dist_hub_loc h 0 y

theorem tends_sq (y : ℝ) :
    Tendsto (fun h : ℝ => Real.sqrt (h ^ 2 + y ^ 2) - h) atTop (𝓝 0) := by
  have hplus : Tendsto (fun h : ℝ => Real.sqrt (h ^ 2 + y ^ 2) + h) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  apply (tendsto_const_nhds (x := y ^ 2) |>.div_atTop hplus).congr'
  filter_upwards [eventually_gt_atTop 0] with h hh
  rw [div_eq_iff (by positivity), mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
  ring

theorem tends_hub_wall (y : ℝ) :
    Tendsto (fun h => dist (s.hub h) (wall y) - h) atTop (𝓝 0) := by
  simpa [dist_hub_wall] using tends_sq y

theorem tends_hub_loc (x y : ℝ) :
    Tendsto (fun h => dist (s.hub h) (loc (s.sign * x) y) - (h - x)) atTop (𝓝 0) := by
  simp_rw [dist_hub_loc]
  exact (tends_sq y).comp (tendsto_atTop_add_const_right _ (-x) tendsto_id)

end Side

section
variable {s : Finset ℝ}

private theorem support_wall (hs : s.Nonempty) :
    Cap.support (s.image wall) =
      Cap.support {wall (s.min' hs), wall (s.max' hs)} := by
  funext g
  rw [Cap.ins (Finset.singleton_nonempty _), Cap.support_one]
  apply le_antisymm
  · rw [Cap.support, dite_eq_left (hs.image _)]
    apply Finset.sup'_le
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    simp only [wall, inner_loc, zero_mul, zero_add]
    rcases le_total 0 (g 1) with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right (s.le_max' y hy) h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right (s.min'_le y hy) h)
  · exact max_le (Cap.le_support (Finset.mem_image_of_mem _ (s.min'_mem hs)) _)
      (Cap.le_support (Finset.mem_image_of_mem _ (s.max'_mem hs)) _)

theorem width_wall (hs : s.Nonempty) :
    Tensor.Flat.width (s.image wall) = s.max' hs - s.min' hs := by
  rw [Cap.width_eq, support_wall hs, ← Cap.width_eq,
      Cap.width_pair, dist_comm, dist_wall]
  exact abs_of_nonneg (sub_nonneg.mpr (s.le_max' _ (s.min'_mem _)))

theorem width_wall_nonneg : 0 ≤ Tensor.Flat.width (s.image wall) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Tensor.Flat.width]
  rw [width_wall hs]
  exact sub_nonneg.mpr (s.le_max' _ (s.min'_mem _))

theorem width_wall_le {a b : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ s, y ∈ Set.Icc a b) : Tensor.Flat.width (s.image wall) ≤ b - a := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Tensor.Flat.width, hab]
  rw [width_wall hs]
  exact sub_le_sub (h _ (s.max'_mem _)).2 (h _ (s.min'_mem _)).1

theorem width_wall_le_twice {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y ∈ s, |y| ≤ r) : Tensor.Flat.width (s.image wall) ≤ 2 * r := by
  rw [two_mul, ← sub_neg_eq_add]
  exact width_wall_le (by linarith) (fun y hy => abs_le.mp (h y hy))

theorem width_insert_wall (hs : s.Nonempty) (p : Plane) :
    Tensor.Flat.width (insert p (s.image wall)) =
      (dist p (wall (s.min' hs)) + Tensor.Flat.width (s.image wall) +
       dist p (wall (s.max' hs))) / 2 := by
  have e : Cap.support (insert p (s.image wall)) =
      Cap.support {p, wall (s.min' hs), wall (s.max' hs)} := by
    funext
    rw [Cap.ins (hs.image _), Cap.ins (Finset.insert_nonempty ..), support_wall hs]
  rw [Cap.width_eq, e, ← Cap.width_eq, Cap.width_triangle,
      perim3, Cap.width_eq, support_wall hs, ← Cap.width_eq,
      Cap.width_pair, dist_comm _ p]

/-- Width with hub = h + half Tensor.Flat.width of segment + o(1). -/
theorem Side.tends_hub_width (side : Side) (hs : s.Nonempty) :
    Tendsto (fun h => Tensor.Flat.width (insert (side.hub h) (s.image wall)) - h)
      atTop (𝓝 (Tensor.Flat.width (s.image wall) / 2)) := by
  have t := ((((side.tends_hub_wall (s.min' hs)).add_const
    (Tensor.Flat.width (s.image wall))).add (side.tends_hub_wall (s.max' hs))).div_const 2)
  rw [zero_add, add_zero] at t
  exact t.congr (fun h => by rw [width_insert_wall hs]; ring)

/-- Nonnegativity in this layout, also at short hubs. -/
theorem width_insert_wall_nonneg (hs : s.Nonempty) (p : Plane) :
    0 ≤ Tensor.Flat.width (insert p (s.image wall)) := by
  have h : 0 ≤ Tensor.Flat.width (s.image wall) := width_wall_nonneg
  rw [width_insert_wall hs]; positivity

theorem Side.dist_hub_wall_le (side : Side) (h y : ℝ) :
    dist (side.hub h) (wall y) ≤ |h| + |y| := by
  calc dist (side.hub h) (wall y)
      ≤ dist (side.hub h) (side.hub 0) + dist (side.hub 0) (wall y) := dist_triangle ..
    _ = |h| + |y| := by rw [side.dist_hub, side.dist_hub_wall]; simp [Real.sqrt_sq_eq_abs]

theorem Side.width_hub_le (side : Side) (h : ℝ) (hs : s.Nonempty)
    {r : ℝ} (hr : ∀ y ∈ s, |y| ≤ r) :
    Tensor.Flat.width (insert (side.hub h) (s.image wall)) ≤ |h| + 2 * r := by
  rw [width_insert_wall hs]
  have a := hr _ (s.min'_mem hs)
  have b := hr _ (s.max'_mem hs)
  have hn := (abs_nonneg _).trans a
  linarith [side.dist_hub_wall_le h (s.min' hs), side.dist_hub_wall_le h (s.max' hs),
    width_wall_le_twice hn hr]

end

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius
section

/-!
# Geometry of port layouts
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PortLayout

theorem rad_emb {m n : PortLayout} (f : m.port → n.port)
    (hf : ∀ y a b, n.net.rel y (f a) (f b) → m.net.rel y a b) :
    m.rad ≤ n.rad := by
  rw [rad_le_iff]
  intro y hy
  apply n.le_rad
  rw [mem_sites] at hy ⊢
  refine hy.imp_right ?_
  rintro ⟨a,b,h⟩
  exact ⟨f a, f b, mt (hf y a b) h⟩

theorem rad_prod_l (m n : PortLayout) : m.rad ≤ (m.prod n).rad :=
  rad_emb (fun x => (x, Classical.ofNonempty)) (fun _ _ _ h => h.1)

theorem rad_prod_r (m n : PortLayout) : n.rad ≤ (m.prod n).rad :=
  rad_emb (fun x => (Classical.ofNonempty, x)) (fun _ _ _ h => h.2)

theorem rad_piece {I : Type} [Fintype I] [Nonempty I]
    (m : I → PortLayout) (i : I) : (m i).rad ≤ (sigma m).rad :=
  rad_emb (tag m i) (fun y a b => (tag_rel m i a b y).mp)

theorem tag_sites_le {I : Type} [Fintype I] [Nonempty I]
    (m : I → PortLayout) {y : ℝ} (hy : y ∈ tagSites m) : |y| ≤ (sigma m).rad := by
  obtain ⟨i,hi⟩ := (mem_tagSites m).mp hy
  exact ((m i).le_rad hi).trans (rad_piece m i)

end PortLayout

variable {X Y Z : Type}

namespace Gen

variable [Fintype X] [Nonempty X]

theorem pulse_prod [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (net : Layout ℝ X) (web : Layout ℝ Y) :
    (pulse net).prod (pulse web) = pulse (net.prod web) := by
  unfold pulse prod
  congr 1
  exact one_kronecker_one

theorem wire_pulse [DecidableEq X] (w : ℝ) :
    wire w X = pulse (.atom w X) := by
  unfold wire pulse
  congr!

end Gen

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
section

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor ThermalPrice Filter Topology
open scoped Classical

structure VolumeData where
  /-- λ, thermal parameter -/
  t : ℝ
  price : Thermal t
  side : Side

def VolumeData.flip (b : VolumeData) : VolumeData := { b with side := b.side.flip }
def VolumeData.hub (b : VolumeData) (h : ℝ) : Plane := b.side.hub h

theorem VolumeData.tpos (b : VolumeData) : 0 < b.t := b.price.tpos

@[simp] theorem VolumeData.flip_t (b : VolumeData) : b.flip.t = b.t := rfl
@[simp] theorem VolumeData.flip_price (b : VolumeData) : b.flip.price = b.price := rfl
@[simp] theorem VolumeData.flip_side (b : VolumeData) : b.flip.side = b.side.flip := rfl

@[simp] theorem VolumeData.flip_flip (b : VolumeData) : b.flip.flip = b := by simp [VolumeData.flip]

namespace PortLayout

def bank (m : PortLayout) : Layout Plane m.port := m.net.map wall

def scene (m : PortLayout) (p : Plane) (X : Type) : Layout Plane (X × m.port) :=
  (Layout.atom p X).prod m.bank

theorem bank_rel (m : PortLayout) (a : Plane) (x y : m.port) :
    m.bank.rel a x y ↔ ∀ r, wall r = a → m.net.rel r x y :=
  Layout.rel_map ..

theorem bank_rel_wall (m : PortLayout) (r : ℝ) (x y : m.port) :
    m.bank.rel (wall r) x y ↔ m.net.rel r x y :=
  Layout.rel_map_of_injective _ _ wall_injective ..

theorem scene_rel (m : PortLayout) (p : Plane) (X : Type) (a : Plane) (x y : X × m.port) :
    (m.scene p X).rel a x y ↔ (a = p → x.1 = y.1) ∧ m.bank.rel a x.2 y.2 := Iff.rfl

theorem bank_supp (m : PortLayout) :
    m.bank.supp ⊆ m.sites.image wall := by
  rw [bank, Layout.supp_map]
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.mem_image_of_mem _ ((m.mem_sites y).mpr (.inr hy))

theorem scene_supp (m : PortLayout) (p : Plane) (X : Type) :
    (m.scene p X).supp ⊆ (↑(insert p (m.sites.image wall)) : Set Plane) := by
  intro a ha
  rw [Finset.mem_coe, Finset.mem_insert]
  rcases Layout.supp_prod _ _ ha with h | h
  · exact Or.inl (Layout.supp_atom _ _ h)
  · exact Or.inr (m.bank_supp h)

theorem prod_bank (m n : PortLayout) : (m.prod n).bank = m.bank.prod n.bank :=
  Layout.map_prod ..

theorem atom_bank (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (atom y X).bank = Layout.atom (wall y) X :=
  Layout.map_atom ..

end PortLayout

namespace Gen

variable {X : Type}

/-- Exponential price at a finite hub. -/
def face (g : Gen X) [Finite X] (b : VolumeData) (h : ℝ) : ℝ :=
  if _ : Nonempty X then
    b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat)
  else 0

/-- Prelimit expression. -/
def fee (g : Gen X) [Fintype X] (b : VolumeData) (h : ℝ) : ℝ :=
  Real.log (g.face b h) - (h + b.t / 2) * Real.log (Fintype.card X)

/-- Volume per dimension, infimum along the hub line; zero for empty register. -/
def vol (g : Gen X) [Fintype X] (b : VolumeData) : ℝ :=
  ⨅ h, g.fee b h

/-- Total volume. -/
def total (g : Gen X) [Fintype X] (b : VolumeData) : ℝ :=
  Fintype.card X * g.vol b

variable (g : Gen X) (b : VolumeData) (h : ℝ)

theorem vec_ne [Nonempty X] : vec g.mat ≠ 0 := by
  intro he
  have hm : g.mat = 0 := Matrix.ext fun i j => congrFun he (i,j)
  rcases g.surj (fun _ => 1) with ⟨v, hv⟩
  rw [hm, Matrix.zero_mulVec] at hv
  exact zero_ne_one (congrFun hv Classical.ofNonempty)

theorem face_eq [Finite X] [Nonempty X] :
    g.face b h = b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat) :=
  dite_eq_left ‹_›

theorem face_pos [Finite X] [Nonempty X] : 0 < g.face b h := by
  rw [face_eq]
  exact b.price.pos _ g.vec_ne

theorem face_empty [Finite X] [IsEmpty X] : g.face b h = 0 := by
  rw [face, dite_eq_right (not_nonempty_iff.mpr ‹_›)]

variable [Fintype X]

theorem fee_empty [IsEmpty X] : g.fee b h = 0 := by
  simp [fee, face_empty]

theorem vol_empty [IsEmpty X] : g.vol b = 0 := by
  simp [vol, fee_empty]

theorem total_empty [IsEmpty X] : g.total b = 0 := by
  simp [total]

theorem fee_mass {w : ℝ} (hw : 0 < w) :
    SumAsymptotics.mass (Fintype.card X) (g.fee b h) w (h + b.t / 2) = g.face b h ^ w⁻¹ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [face_empty, Real.zero_rpow, hw.ne']
  · exact SumAsymptotics.mass_rpow (by positivity) (g.face_pos b h) hw

end Gen

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowSpace
section

/-!
# Orthonormal rows and row-space inclusion

Rectangular matrices with orthonormal rows, and row-space inclusions.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {A B C X Y Z I J : Type}

/-- The rows of M are orthonormal. -/
def OrthonormalRows [Fintype A] [Fintype X] (M : Matrix X A ℂ) : Prop :=
  ∀ v, M *ᵥ (Mᴴ *ᵥ v) = v

section

variable [Fintype A] [Fintype X] [Fintype Y]
variable {M : Matrix X A ℂ}

lemma fresh_iff [DecidableEq X] : OrthonormalRows M ↔ M * Mᴴ = 1 := by
  simp only [OrthonormalRows, mulVec_mulVec]
  exact ⟨fun h => Matrix.ext_of_mulVec_single (fun x => by rw [h, one_mulVec]),
    fun h v => by rw [h, one_mulVec]⟩

lemma OrthonormalRows.eq [DecidableEq X] (h : OrthonormalRows M) : M * Mᴴ = 1 := fresh_iff.mp h

lemma OrthonormalRows.surj (h : OrthonormalRows M) : Surj M := fun v => ⟨_, h v⟩

lemma OrthonormalRows.one [DecidableEq X] : OrthonormalRows (1 : Matrix X X ℂ) := by
  simp [fresh_iff]

lemma OrthonormalRows.mul {U : Matrix Y X ℂ} (hu : OrthonormalRows U) (hm : OrthonormalRows M) : OrthonormalRows (U * M) := by
  intro v
  rw [conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, hm, hu]

lemma OrthonormalRows.kron [Fintype B] {N : Matrix Y B ℂ} (hm : OrthonormalRows M) (hn : OrthonormalRows N) :
    OrthonormalRows (M ⊗ₖ N) := by
  rw [fresh_iff, conjTranspose_kronecker, ← mul_kronecker_mul, hm.eq, hn.eq, one_kronecker_one]

lemma OrthonormalRows.rows (hm : OrthonormalRows M) {f : Y → X} (hf : Injective f) :
    OrthonormalRows (M.submatrix f id) := by
  rw [fresh_iff]
  change (M * Mᴴ).submatrix f f = _
  ext a b
  simp [hm.eq, Matrix.one_apply, hf.eq_iff]

lemma OrthonormalRows.empty [IsEmpty X] : OrthonormalRows M := fun _ => funext isEmptyElim

end

/-- Row-space inclusion, bigger first. -/
def ContainsRows [Fintype A] (M : Matrix X A ℂ) (L : Matrix Y A ℂ) : Prop :=
  ∀ v, M *ᵥ v = 0 → L *ᵥ v = 0

section

variable [Fintype A] {M : Matrix X A ℂ} {L : Matrix Y A ℂ}

lemma ContainsRows.refl (M : Matrix X A ℂ) : ContainsRows M M := fun _ => id

lemma ContainsRows.mul [Fintype Y] (h : ContainsRows M L) (U : Matrix Z Y ℂ) : ContainsRows M (U * L) :=
  fun v hv => by rw [← mulVec_mulVec, h v hv, mulVec_zero]

lemma ContainsRows.rows (h : ContainsRows M L) (f : Z → Y) : ContainsRows M (L.submatrix f id) :=
  fun v hv => congrArg (· ∘ f) (h v hv)

lemma ContainsRows.factor [Fintype X] (h : ContainsRows M L) (hm : OrthonormalRows M) : L * Mᴴ * M = L := by
  have e (v) : (L * Mᴴ * M) *ᵥ v = L *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
    apply h
    rw [mulVec_sub, hm, sub_self]
  exact Matrix.ext_of_mulVec_single (fun _ => e _)

lemma ContainsRows.kron [Fintype X] [Fintype B] [Fintype I] {N : Matrix I B ℂ}
    {K : Matrix J B ℂ} (h : ContainsRows M L) (k : ContainsRows N K) (hm : OrthonormalRows M) (hn : OrthonormalRows N) :
    ContainsRows (M ⊗ₖ N) (L ⊗ₖ K) := by
  rw [← h.factor hm, ← k.factor hn, mul_kronecker_mul]
  exact (ContainsRows.refl _).mul _

end

section

variable [Fintype I] [Nonempty I] {X Y : I → Type} {m : I → PortLayout}
variable (M : ∀ i, Matrix (X i) (m i).port ℂ)
variable (hm : ∀ i, Surj (M i))

include hm in
abbrev stack : Gen (Sigma X) :=
  Gen.sigma fun i => ⟨m i, M i, hm i⟩

variable (L : ∀ i, Matrix (Y i) (m i).port ℂ) (hl : ∀ i, Surj (L i))

lemma ContainsRows.stack (h : ∀ i, ContainsRows (M i) (L i)) :
    ContainsRows (stack M hm).mat (stack L hl).mat := by
  let g : ∀ i, Gen (X i) := fun i => ⟨m i,M i,hm i⟩
  let f : ∀ i, Gen (Y i) := fun i => ⟨m i,L i,hl i⟩
  intro v hv
  ext ⟨i,y⟩
  refine (Gen.sigmaMat_mulVec f v i y).trans ?_
  exact congrFun (h i _ (funext fun a =>
    (Gen.sigmaMat_mulVec g v i a).symm.trans (congrFun hv ⟨i,a⟩))) y

end

section

variable [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Fintype (X i)]
variable (g : ∀ i, Gen (X i))

lemma restrict_conj (v : Sigma X → ℂ) (i : I) :
    (((Gen.sigma g).mat)ᴴ *ᵥ v) ∘ PortLayout.tag (fun i => (g i).portLayout) i
      = (g i).matᴴ *ᵥ (v ∘ Sigma.mk i) := by
  ext p
  simp only [mulVec, Function.comp_apply, dotProduct, conjTranspose_apply]
  symm
  apply Fintype.sum_of_injective (Sigma.mk i) sigma_mk_injective
  · rintro ⟨j,y⟩ h
    suffices a : PortLayout.tag (fun i => (g i).portLayout) i p ∉
        Set.range (PortLayout.tag (fun i => (g i).portLayout) j) by
      exact (congrArg (fun c : ℂ => star c * v ⟨j,y⟩)
        (Gen.sigma_mat_eq_zero g j y _ a)).trans (by simp)
    rintro ⟨q,e⟩
    have : i = j := congrArg Sigma.fst (PortLayout.tag_sigma_injective (fun i => (g i).portLayout)
      (a₁ := ⟨i,p⟩) (a₂ := ⟨j,q⟩) e.symm)
    subst j
    exact h ⟨_,rfl⟩
  · intro x
    exact congrArg (fun c : ℂ => star c * v ⟨i,x⟩) (Gen.sigma_mat_tag g i x p).symm

lemma OrthonormalRows.sigma (h : ∀ i, OrthonormalRows (g i).mat) : OrthonormalRows (Gen.sigma g).mat := by
  intro v
  ext ⟨i,x⟩
  refine (Gen.sigmaMat_mulVec g _ i x).trans ?_
  rw [restrict_conj, h i]
  rfl

end

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
section

/-!
# Interchange inequalities (finite version)
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Extensive PP output volume. -/
abbrev net (b : VolumeData) (p : PP X) : ℝ :=
  p.gen.total b - p.cond.total b

/-- Interchange defect on a pair of PP presentations. -/
def defect (b : VolumeData) (p : PP X) (q : PP Y) : ℝ :=
  net b (p.prod q) - Fintype.card Y * net b p - Fintype.card X * net b q

/-- Extensive estimates on all pairs. -/
structure Bounds (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) :
    -defect b p q ≤ C * (b.t + p.portLayout.rad + q.portLayout.rad) * p.size * q.size
  upper (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (q : PP Y)
      {s t d e : ℝ} (hp : p.gen.Small s d) (hq : q.gen.Small t e) :
    defect b p q ≤ C * (b.t + p.portLayout.rad + q.portLayout.rad + s + t) * d * e

end TensorBound
open TensorBound

/-- Finite interchange principle. The defect is nonnegative up to a
controlled error. And nonpositive too for small presentations, up to
an error controlled by their smallness certificates.

The exactness assertion is elementary (one factor has no equations).
Cf. MH §B5: there it is precisely the coherence version in the limit
that makes tensoring by PP useful. We can descend from this finite
Quantitative version. -/
class HasInterchange : Prop where
  bounds : ∃ C : ℝ, Bounds C
  exact_left (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (g : Gen X) (q : PP Y) :
    defect b g.pp q = 0
  exact_right (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (g : Gen Y) :
    defect b p g.pp = 0

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary
section

/-!
## Thermal hands

Multiplying a priced matrix on either side; invariance under split
isometries at a site. Explicit price on two sites via the LogSVD readings.
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Spectrum
open scoped Matrix Kronecker Classical

variable {X Y Z W : Type} [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype W]
  {LX : Layout Plane X} {LY : Layout Plane Y} {LZ : Layout Plane Z}
  {LW : Layout Plane W}
  {a b t : ℝ}

lemma tp_kron {M : Matrix X Y ℂ} {N : Matrix Z W ℂ}
    (h : TP (LX.prod LY) (vec M) a) (k : TP (LZ.prod LW) (vec N) b) :
    TP ((LX.prod LZ).prod (LY.prod LW)) (vec (M ⊗ₖ N)) (a+b) :=
  (h.tmul k).pull (f := Equiv.prodProdProdComm ..)
    (by rintro _ _ _ ⟨⟨r,s⟩,⟨t,u⟩⟩; exact ⟨⟨r,t⟩,⟨s,u⟩⟩)

lemma tp_transpose {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a) :
    TP (LY.prod LX) (vec Mᵀ) a :=
  h.pull (f := Prod.swap) (by rintro _ _ _ ⟨r,s⟩; exact ⟨s,r⟩)

lemma tp_one (LX : Layout Plane X) [DecidableEq X] :
    TP (LX.prod LX) (vec (1 : Matrix X X ℂ)) 0 := by
  have e : (1 : Matrix X X ℂ) = policy ℂ id := by
    ext; simp [policy, Matrix.one_apply]
  rw [e]
  exact (policy_pure (by intro _ _ _ h; exact h)).tp

lemma tp_site (p : Plane) (M : Matrix X Y ℂ) :
    TP ((Layout.atom p X).prod (.atom p Y)) (vec M) 0 := by
  apply Layout.At.tp (s := p)
  intro _ _ h
  exact congrArg (vec M) (Prod.ext (h.1 rfl) (h.2 rfl))

namespace Thermal

variable (P : Thermal t) [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a) (hop : Op M b)
    (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ (LX.prod LZ) (vec (M * A)) ≤ 2 ^ a * b ^ t * P.ρ (LY.prod LZ) (vec A) := by
  have k := P.kernel (tp_kron h (tp_one LZ)) hop.kronecker_one (vec A)
  rw [add_zero] at k
  have e : vec (M * A) = (M ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ vec A := by
    ext ⟨i,j⟩
    rw [kronecker_one_mulVec]; rfl
  rwa [e]

theorem transpose (LX : Layout Plane X) (LY : Layout Plane Y) (A : Matrix X Y ℂ) :
    P.ρ (LY.prod LX) (vec Aᵀ) = P.ρ (LX.prod LY) (vec A) :=
  P.equiv (e := Equiv.prodComm ..)
    (by rintro _ _ _ ⟨r,s⟩; exact ⟨s,r⟩) (vec A)

theorem kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a) (hop : Op M b)
    (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod LX) (vec (A * M)) ≤ 2 ^ a * b ^ t * P.ρ (LZ.prod LY) (vec A) := by
  rw [← transpose, Matrix.transpose_mul, ← P.transpose LZ LY]
  exact P.kernel_left (tp_transpose h) hop.transpose LZ Aᵀ

theorem iso_right [DecidableEq Y] {M : Matrix Y X ℂ} (h : M * Mᴴ = 1)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Z Y ℂ) :
    P.ρ (LZ.prod (.atom p X)) (vec (A * M)) = P.ρ (LZ.prod (.atom p Y)) (vec A) := by
  have hop : Op M 1 := (op_iff _ _).mpr (Spectrum.norm_le_one h)
  apply le_antisymm
  · simpa using P.kernel_right (tp_site p _) hop LZ A
  · simpa [Matrix.mul_assoc, h] using
      P.kernel_right (tp_site p _) hop.conjTranspose LZ (A * M)

theorem iso_left [DecidableEq Y] {M : Matrix X Y ℂ} (h : Mᴴ * M = 1)
    (p : Plane) (LZ : Layout Plane Z) (A : Matrix Y Z ℂ) :
    P.ρ ((Layout.atom p X).prod LZ) (vec (M * A)) = P.ρ ((Layout.atom p Y).prod LZ) (vec A) := by
  rw [← transpose, ← P.transpose (Layout.atom p Y) LZ, Matrix.transpose_mul]
  apply iso_right
  change Mᵀ * Mᴴᵀ = 1
  rw [← Matrix.transpose_mul, h, Matrix.transpose_one]

theorem diag_pair [DecidableEq X] (p q : Plane) (x : X → ℂ) :
    P.ρ ((Layout.atom p X).prod (.atom q X)) (vec (Matrix.diagonal x)) ^
      (dist p q + t / 2)⁻¹ =
      ∑ i, (‖x i‖ ^ t) ^ (dist p q + t / 2)⁻¹ := by
  let L := (Layout.atom p X).prod (.atom q X)
  let δ (i : X) : X × X → ℂ := Pi.single (i,i) (x i)
  have hd : vec (Matrix.diagonal x) = ∑ i, δ i := by
    ext ⟨j,k⟩
    simp [vec, Matrix.diagonal_apply, δ, Pi.single_apply, ite_and, eq_comm]
  have hn {i z} (h : δ i z ≠ 0) : z = (i,i) := by
    by_contra he
    simp [δ, he] at h
  have hb : Flat.Profile.Block {p,q} L δ := by
    intro r hr i j z z' h hz hz'
    obtain rfl := hn hz
    obtain rfl := hn hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  have hL : L.supp ⊆ (↑({p,q} : Finset Plane) : Set Plane) := by
    push_cast
    intro r hr
    rcases Layout.supp_prod _ _ hr with h | h
    · exact .inl (Layout.supp_atom _ _ h)
    · exact .inr (Layout.supp_atom _ _ h)
  rw [hd, ← Flat.Cap.width_pair]
  simpa only [δ, single] using P.direct hb (by simp) hL

theorem stave_pair [DecidableEq X] (p q : Plane) {M : Matrix X Y ℂ} (s : LogSVD M) :
    P.ρ ((Layout.atom p X).prod (.atom q Y)) (vec M) ^ (dist p q + t / 2)⁻¹ =
      ∑ i, Real.exp ((t * s.pitch i) / (dist p q + t / 2)) := by
  conv_lhs => rw [s.eq_mul]
  rw [P.iso_right s.right_mul, P.iso_left s.mul_left, keys, diag_pair]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_mul, ← Real.exp_mul, mul_comm _ t]
  simp only [div_eq_mul_inv]

theorem log_kernel_left {M : Matrix X Y ℂ} (h : TP (LX.prod LY) (vec M) a)
    (hop : Op M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Y Z ℂ}
    (hne : vec (M * A) ≠ 0) :
    P.log (LX.prod LZ) (vec (M * A)) ≤
      P.log (LY.prod LZ) (vec A) + (a * Real.log 2 + t * b) := by
  have hp := P.pos (LX.prod LZ) hne
  have hk := P.kernel_left h hop LZ A
  have hn := (hp.trans_le hk).ne'
  apply (Real.log_le_log hp hk).trans
  rw [Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_exp, add_comm (_ + _)]
  exact le_rfl

theorem log_kernel_right {M : Matrix Y X ℂ} (h : TP (LY.prod LX) (vec M) a)
    (hop : Op M (Real.exp b)) (LZ : Layout Plane Z) {A : Matrix Z Y ℂ}
    (hne : vec (A * M) ≠ 0) :
    P.log (LZ.prod LX) (vec (A * M)) ≤
      P.log (LZ.prod LY) (vec A) + (a * Real.log 2 + t * b) := by
  unfold log
  rw [← transpose, ← P.transpose LZ LY, Matrix.transpose_mul]
  apply P.log_kernel_left (tp_transpose h) hop.transpose LZ
  rw [← Matrix.transpose_mul]
  intro he
  exact hne (funext fun z => congrFun he z.swap)

theorem log_shift_left [DecidableEq X] {L K : Layout Plane X}
    (h : TP (L.prod K) (vec (1 : Matrix X X ℂ)) a)
    (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log (L.prod LZ) (vec A) - P.log (K.prod LZ) (vec A)| ≤ a * Real.log 2 := by
  have hop : Op (1 : Matrix X X ℂ) (Real.exp 0) := Real.exp_zero.symm ▸ Op.one
  have hn : vec ((1 : Matrix X X ℂ) * A) ≠ 0 := by rwa [Matrix.one_mul]
  have hk := tp_transpose h
  rw [Matrix.transpose_one] at hk
  have h₁ := P.log_kernel_left h hop LZ hn
  have h₂ := P.log_kernel_left hk hop LZ hn
  rw [Matrix.one_mul] at h₁ h₂
  rw [abs_le]; constructor <;> linarith

theorem log_shift_right [DecidableEq X] {L K : Layout Plane X}
    (h : TP (L.prod K) (vec (1 : Matrix X X ℂ)) a)
    (LZ : Layout Plane Z) {A : Matrix Z X ℂ} (hne : vec A ≠ 0) :
    |P.log (LZ.prod L) (vec A) - P.log (LZ.prod K) (vec A)| ≤ a * Real.log 2 := by
  unfold log
  rw [← transpose, ← P.transpose LZ K]
  exact P.log_shift_left h LZ (fun he => hne (funext fun z => congrFun he z.swap))

end Thermal

theorem tp_move (p q : Plane) (X : Type) [Fintype X] [DecidableEq X] :
    TP ((Layout.atom p X).prod (.atom q X)) (vec (1 : Matrix X X ℂ)) (dist p q * bits X) := by
  have e : vec (1 : Matrix X X ℂ) = wire X ℂ := by
    ext ⟨i,j⟩
    simp [vec, Matrix.one_apply, wire]
  rw [e]
  exact tp_wire p q X

theorem Thermal.log_hub [Nonempty X] [Nonempty Z]
    (P : Thermal t) (p q : Plane) (LZ : Layout Plane Z) {A : Matrix X Z ℂ} (hne : vec A ≠ 0) :
    |P.log ((Layout.atom p X).prod LZ) (vec A) -
      P.log ((Layout.atom q X).prod LZ) (vec A)| ≤ dist p q * Real.log (Fintype.card X) := by
  have h := P.log_shift_left (tp_move p q X) LZ hne
  rw [bits_eq, Real.logb, mul_assoc, div_mul_cancel₀] at h
  · exact h
  · exact (Real.log_pos (by norm_num)).ne'

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
section

/-!
## The volume limit

Finiteness and formal properties of volume for finite generators.
The thermal price and direction are held fixed while the hub recedes
continuously along a horizontal ray. Cost is monotone after subtracting
the natural slope; the lower bound comes by transporting the port layout to a
single site and evaluating the resulting matrix price explicitly there.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Spectrum ThermalPrice Filter Topology
open scoped Matrix Kronecker Classical

variable {X Y Z : Type}

def PortLayout.foldBits (m : PortLayout) : ℝ :=
  |(exists_tp_format (m.bank.prod (.atom (wall 0) m.port))).choose|

def PortLayout.foldCost (m : PortLayout) : ℝ := m.foldBits * Real.log 2

lemma PortLayout.foldBits_tp (m : PortLayout) [DecidableEq m.port] :
    TP (m.bank.prod (.atom (wall 0) m.port)) (vec (1 : Matrix m.port m.port ℂ)) m.foldBits :=
  ((exists_tp_format _).choose_spec _).mono (le_abs_self _)

lemma PortLayout.foldCost_nonneg (m : PortLayout) : 0 ≤ m.foldCost :=
  mul_nonneg (abs_nonneg _) (Real.log_nonneg (by norm_num))

namespace Gen

variable [Fintype X] [Fintype Y] (g : Gen X) (b : VolumeData) (h : ℝ)

theorem fee_eq [Nonempty X] :
    g.fee b h =
      b.price.log ((Layout.atom (b.hub h) X).prod g.portLayout.bank) (vec g.mat) -
      (h + b.t / 2) * Real.log (Fintype.card X) := by
  rw [fee, face_eq]; rfl

theorem fee_anti : Antitone (g.fee b) := by
  intro k h hle
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_empty, fee_empty]
  have h1 := (abs_le.mp
    (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  have ed : dist (b.hub h) (b.hub k) = h - k := by
    rw [VolumeData.hub, VolumeData.hub, Side.dist_hub, abs_of_nonneg (sub_nonneg.mpr hle)]
  rw [ed] at h1
  rw [fee_eq, fee_eq]
  linarith

section atom
variable [Nonempty X] [DecidableEq X] (s : LogSVD g.mat) (y : ℝ)
  (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port)
include ha

theorem mass_atom :
    SumAsymptotics.mass (Fintype.card X) (g.fee b h)
      (dist (b.hub h) (wall y) + b.t / 2) (h + b.t / 2)
      = ∑ i, Real.exp ((b.t * s.pitch i) / (dist (b.hub h) (wall y) + b.t / 2)) := by
  have := b.tpos
  rw [fee_mass _ _ _ (by positivity), face_eq, PortLayout.scene, ha]
  exact b.price.stave_pair _ _ s

theorem tends_atom :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.fee b h) atTop (𝓝 (b.t * depth g.mat)) := by
  let W (h : ℝ) := dist (b.hub h) (wall y) + b.t / 2
  let B (h : ℝ) := h + b.t / 2
  have ht : Tendsto (fun h => W h - B h) atTop (𝓝 0) := by
    simpa only [W, B, add_sub_add_right_eq_sub, VolumeData.hub] using b.side.tends_hub_wall y
  have hb : Tendsto B atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hw : Tendsto W atTop atTop := by
    simpa using ht.add_atTop hb
  let s := LogSVD.choose _ g.surj
  have t := SumAsymptotics.tends (d := fun _ : X => 1) (D := Fintype.card X) (g := g.fee b)
    (x := fun i => b.t * s.pitch i)
    (fun _ => zero_le_one) (by simp) (fun _ => tendsto_const_nhds) ht hw
    (.of_forall (fun h => by
      unfold W B
      rw [g.mass_atom b h s y ha]
      simp [SumAsymptotics.mass]))
  rw [s.depth_eq, Finset.mul_sum]
  simpa only [one_mul, zero_mul, add_zero] using t

end atom

/-- Same matrix, with port layout collapsed to the origin. -/
abbrev folded : Gen X where
  portLayout := .atom 0 g.portLayout.port
  mat := g.mat
  surj := g.surj

theorem fee_folded :
    |g.fee b h - g.folded.fee b h| ≤ g.portLayout.foldCost := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa only [fee_empty, sub_self, abs_zero] using g.portLayout.foldCost_nonneg
  rw [fee_eq, fee_eq, sub_sub_sub_cancel_right,
    show g.folded.portLayout.bank = Layout.atom (wall 0) g.portLayout.port from PortLayout.atom_bank ..]
  exact b.price.log_shift_right g.portLayout.foldBits_tp _ g.vec_ne

theorem depth_le_fee [DecidableEq X] :
    b.t * depth g.mat / Fintype.card X - g.portLayout.foldCost ≤ g.fee b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simpa [fee_empty] using g.portLayout.foldCost_nonneg
  have hlim : Tendsto (fun k => (Fintype.card X : ℝ) * g.folded.fee b k)
      atTop (𝓝 (b.t * depth g.mat)) :=
    g.folded.tends_atom b 0 (PortLayout.atom_bank ..)
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card X : ℝ)]
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop h] with k hk
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [g.fee_anti b hk, (abs_le.mp (g.fee_folded b k)).1]

theorem fee_le_depth [DecidableEq X] (s : LogSVD g.mat)
    {M : ℝ} (hx : ∀ i, |b.t * s.pitch i| ≤ M)
    (hh : 0 ≤ h) (hm : M ≤ h + b.t / 2) :
    g.fee b h ≤ b.t * depth g.mat / Fintype.card X +
      M ^ 2 / (h + b.t / 2) + g.portLayout.foldCost := by
  have := b.tpos
  rcases isEmpty_or_nonempty X with he | hn
  · rw [fee_empty, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    have := g.portLayout.foldCost_nonneg
    positivity
  have hp := g.folded.mass_atom b h s 0 (PortLayout.atom_bank ..)
  have ed : dist (b.hub h) (wall 0) = h := by
    rw [VolumeData.hub, Side.dist_hub_wall, zero_pow (by decide), add_zero,
      Real.sqrt_sq hh]
  rw [ed] at hp
  rw [s.depth_eq, Finset.mul_sum]
  have h1 := (SumAsymptotics.equal (by positivity) hx hm hp).2
  linarith [(abs_le.mp (g.fee_folded b h)).2]

theorem fee_bdd : BddBelow (Set.range (g.fee b)) :=
  ⟨_, Set.forall_mem_range.mpr (fun h => g.depth_le_fee b h)⟩

theorem vol_le : g.vol b ≤ g.fee b h := ciInf_le (g.fee_bdd b) h

theorem tends_fee : Tendsto (g.fee b) atTop (𝓝 (g.vol b)) :=
  tendsto_atTop_ciInf (g.fee_anti b) (g.fee_bdd b)

theorem tends_total :
    Tendsto (fun h => (Fintype.card X : ℝ) * g.fee b h) atTop (𝓝 (g.total b)) :=
  tendsto_const_nhds.mul (g.tends_fee b)

theorem total_atom [DecidableEq X] (y : ℝ)
    (ha : g.portLayout.bank = Layout.atom (wall y) g.portLayout.port) :
    g.total b = b.t * depth g.mat := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [(LogSVD.choose _ g.surj).depth_eq]; simp [total_empty]
  · exact tendsto_nhds_unique (g.tends_total b) (g.tends_atom b y ha)

theorem vol_eq : g.vol b = g.total b / Fintype.card X := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [vol_empty]
  · rw [total, mul_div_cancel_left₀ _ (by positivity)]

theorem total_wire [Nonempty X] (y : ℝ) : (wire y X).total b = 0 := by
  rw [total_atom _ _ y (PortLayout.atom_bank ..), wire_mat,
    depth_of_iso _ (by simp), mul_zero]

theorem vol_wire [Nonempty X] (y : ℝ) : (wire y X).vol b = 0 := by
  rw [vol_eq, total_wire, zero_div]

theorem vol_near_depth [DecidableEq X] :
    |g.vol b - b.t * depth g.mat / Fintype.card X| ≤ g.portLayout.foldCost := by
  have e : g.folded.vol b = b.t * depth g.mat / Fintype.card X := by
    rw [g.folded.vol_eq, g.folded.total_atom b 0 (PortLayout.atom_bank ..)]

  rw [← e]
  exact le_of_tendsto ((g.tends_fee b).sub (g.folded.tends_fee b)).abs
    (.of_forall (g.fee_folded b))

theorem face_reindex (e : Y ≃ X) :
    (g.rows e e.injective).face b h = g.face b h := by
  rcases isEmpty_or_nonempty Y with he | hn
  · have : IsEmpty X := ⟨fun x => isEmptyElim (e.symm x)⟩
    rw [face_empty, face_empty]
  have := hn.map e
  rw [face_eq, face_eq]
  refine b.price.equiv (e := e.prodCongr (Equiv.refl _)) ?_ (vec g.mat)
  rintro _ _ _ ⟨h,k⟩; exact ⟨fun r => congrArg e (h r),k⟩

theorem fee_reindex (e : Y ≃ X) :
    (g.rows e e.injective).fee b h = g.fee b h := by
  rw [fee, fee, face_reindex, Fintype.card_congr e]

theorem vol_reindex (e : Y ≃ X) :
    (g.rows e e.injective).vol b = g.vol b := by
  simp only [vol, fee_reindex]

theorem total_reindex (e : Y ≃ X) :
    (g.rows e e.injective).total b = g.total b := by
  rw [total, total, vol_reindex, Fintype.card_congr e]

theorem face_prod (g : Gen X) (g' : Gen Y) (b : VolumeData) (h : ℝ) :
    (g.prod g').face b h = g.face b h * g'.face b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_empty]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [face_empty]
  rw [face_eq, face_eq, face_eq, ← b.price.mul, PortLayout.scene,
    show (g.prod g').portLayout.bank = g.portLayout.bank.prod g'.portLayout.bank from PortLayout.prod_bank ..]
  refine b.price.equiv (e := Equiv.prodProdProdComm ..) ?_ (tmul (vec g.mat) (vec g'.mat))
  rintro _ _ _ ⟨h,⟨h1,h2⟩⟩
  exact ⟨⟨fun r => (congrArg (Prod.fst : X × Y → X) (h r)), h1⟩,
    ⟨fun r => (congrArg (Prod.snd : X × Y → Y) (h r)), h2⟩⟩

theorem fee_prod [Nonempty X] [Nonempty Y]
    (g : Gen X) (g' : Gen Y) (b : VolumeData) (h : ℝ) :
    (g.prod g').fee b h = g.fee b h + g'.fee b h := by
  rw [fee, fee, fee, face_prod, Real.log_mul (face_pos ..).ne' (face_pos ..).ne',
    Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

theorem vol_prod [Nonempty X] [Nonempty Y] (g : Gen X) (g' : Gen Y) (b : VolumeData) :
    (g.prod g').vol b = g.vol b + g'.vol b := by
  apply tendsto_nhds_unique ((g.prod g').tends_fee b)
  simpa only [Function.comp_def, funext (fee_prod g g' b)] using
    (g.tends_fee b).add (g'.tends_fee b)

theorem total_prod (g : Gen X) (g' : Gen Y) (b : VolumeData) :
    (g.prod g').total b =
      Fintype.card Y * g.total b + Fintype.card X * g'.total b := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_empty]
  rcases isEmpty_or_nonempty Y with he | hn
  · simp [total_empty]
  rw [total, total, total, vol_prod, Fintype.card_prod, Nat.cast_mul]
  ring

theorem face_le {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a) (hop : Op M c) :
    g.face b h ≤ 2 ^ a * c ^ b.t * g'.face b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [face_empty]
  rw [face_eq, face_eq, eq]
  exact b.price.kernel_right ht hop _ _

theorem fee_le [Nonempty X]
    {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : Op M (Real.exp c)) :
    g.fee b h ≤ g'.fee b h + (a * Real.log 2 + b.t * c) := by
  rw [fee_eq, fee_eq, eq, sub_add_eq_add_sub]
  apply sub_le_sub_right
  exact b.price.log_kernel_right ht hop _ (by rw [← eq]; exact g.vec_ne)

theorem total_le {g g' : Gen X} {M : Matrix g'.portLayout.port g.portLayout.port ℂ}
    (eq : g.mat = g'.mat * M)
    {a c : ℝ} (ht : TP (g'.portLayout.bank.prod g.portLayout.bank) (vec M) a)
    (hop : Op M (Real.exp c)) :
    g.total b ≤ g'.total b + Fintype.card X * (a * Real.log 2 + b.t * c) := by
  rcases isEmpty_or_nonempty X with he | hn
  · simp [total_empty]
  rw [total, total, ← mul_add]
  exact mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto'
    (g.tends_fee b) ((g'.tends_fee b).add_const _) (fun h => fee_le b h eq ht hop)) (by positivity)

section Shift
variable [Nonempty X]

def offset (g : Gen X) (b : VolumeData) (h y : ℝ) : ℝ :=
  b.price.log (g.portLayout.scene (loc (b.side.sign * h) y) X) (vec g.mat) -
    (h + b.t / 2) * Real.log (Fintype.card X)

theorem vol_le_offset (y : ℝ) :
    g.vol b ≤ g.offset b h y := by
  let q := loc (b.side.sign * h) y
  have ht : Tendsto (fun k => g.offset b h y +
      (dist (b.hub k) q - (k-h)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.offset b h y)) := by
    simpa only [zero_mul, add_zero, VolumeData.hub, q] using
      (b.side.tends_hub_loc h y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.offset b h y)
  apply le_of_tendsto_of_tendsto' (g.tends_fee b) ht
  intro k
  have hle := (abs_le.mp (b.price.log_hub (b.hub k) q g.portLayout.bank g.vec_ne)).2
  rw [fee_eq, offset, PortLayout.scene]
  unfold q at *
  linarith

theorem tends_offset (y : ℝ) :
    Tendsto (fun h => g.offset b h y) atTop (𝓝 (g.vol b)) := by
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun h =>
    ha.trans_le (g.vol_le_offset b h y), ?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := ((g.tends_fee b).eventually (gt_mem_nhds ha)).exists
  change g.fee b k < a at hk
  have ht : Tendsto (fun h => g.fee b k +
      (dist (loc (b.side.sign * h) y) (b.hub k) - (h-k)) * Real.log (Fintype.card X))
      atTop (𝓝 (g.fee b k)) := by
    have e (h : ℝ) : dist (loc (b.side.sign * h) y) (b.hub k) =
        dist (b.side.hub h) (loc (b.side.sign * k) y) := by
      rw [dist_comm, VolumeData.hub, Side.dist_hub_loc, Side.dist_hub_loc, sub_sq_comm]
    simpa only [e, zero_mul, add_zero] using
      (b.side.tends_hub_loc k y).mul_const (Real.log (Fintype.card X))
        |>.const_add (g.fee b k)
  filter_upwards [ht.eventually (gt_mem_nhds hk)] with h hh
  apply lt_of_le_of_lt _ (show _ < a from hh)
  rw [offset, fee_eq, PortLayout.scene]
  have := (abs_le.mp (b.price.log_hub (loc (b.side.sign * h) y)
    (b.hub k) g.portLayout.bank g.vec_ne)).2
  linarith

end Shift
end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end
