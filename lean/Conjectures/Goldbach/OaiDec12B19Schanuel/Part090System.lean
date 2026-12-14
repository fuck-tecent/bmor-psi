import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part060FourthMoment
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic
section

/-!
# Windows on polynomial gates

Linear algebra for the mode innovations in arithmetic specialization
(Schanuel K4–5), with nilpotent shifts on the arithmetic side.

* `wind` acts by a polynomial gate on nilpotent modes (=via `jetMat`).
* `cycle` acts on cyclic modes (=FFT on circle samples).
* Winding norm bound and the cyclic/nilpotent seam.

The analytic rotation uses the cyclic calculation; the arithmetic
calculation respects the radius scores mode by mode thanks to the
nilpotent truncation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open OAI.Analysis.MatrixNorm

open Matrix Window
open scoped Polynomial Kronecker Matrix.Norms.L2Operator

variable {X Y Z : Type*}

/-- Polynomial matrix evaluated on a truncated shift of `n` modes scaled by `r`. -/
def wind (r : ℝ) (n : ℕ) (g : Matrix X Y (Polynomial ℂ)) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then
    (g i.2 j.2).coeff (i.1.val - j.1.val) * (r:ℂ) ^ (i.1.val - j.1.val) else 0

variable (r : ℝ) (n : ℕ)

lemma wind_apply (g : Matrix X Y (Polynomial ℂ)) (i j) :
    wind r n g i j = if j.1.val ≤ i.1.val then
      (g i.2 j.2).coeff (i.1.val - j.1.val) * (r:ℂ) ^ (i.1.val - j.1.val) else 0 := rfl

lemma wind_jetMat (g : Matrix X Y (Polynomial ℂ)) :
    wind r n g = (jetMat n (g.map ((PowerSeries.rescale (r:ℂ)).comp
      Polynomial.coeToPowerSeries.ringHom))).submatrix
      (Equiv.prodComm ..) (Equiv.prodComm ..) := by
  ext i j
  simp [wind_apply, jetMat_apply, PowerSeries.coeff_rescale, mul_comm]

lemma wind_mul [Fintype Y] (g : Matrix X Y (Polynomial ℂ))
    (h : Matrix Y Z (Polynomial ℂ)) :
    wind r n (g * h) = wind r n g * wind r n h := by
  simp only [wind_jetMat, Matrix.map_mul, jetMat_mul, submatrix_mul_equiv]

lemma wind_one [DecidableEq X] :
    wind r n (1 : Matrix X X (Polynomial ℂ)) = 1 := by
  rw [wind_jetMat, Matrix.map_one _ (map_zero _) (map_one _), jetMat_one, submatrix_one_equiv]

lemma l2_dft_le : ‖dft n‖ ≤ 1 := by
  have := l2_opNorm_conjTranspose_mul_self (dft n)
  rw [dft_conjTranspose_mul] at this
  nlinarith only [this, (l2_opNorm_one_le (n:=Fin n) (K:=ℂ))]

section
variable [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- Cyclic mode matrix for blocks in sample space. -/
def spin (f : Fin n → Matrix X Y ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  (dft n ⊗ₖ 1) * rowBlockDiagonal f * ((dft n)ᴴ ⊗ₖ 1)

lemma spin_mul (f : Fin n → Matrix X Y ℂ) (g : Fin n → Matrix Y Z ℂ) :
    spin n (fun j => f j * g j) = spin n f * spin n g := by
  unfold spin
  rw [rowBlockDiagonal_mul, Matrix.mul_assoc, Matrix.mul_assoc (_ * _), ← Matrix.mul_assoc
    ((dft n)ᴴ ⊗ₖ 1), ← Matrix.mul_assoc ((dft n)ᴴ ⊗ₖ 1), ← mul_kronecker_mul,
    dft_conjTranspose_mul, Matrix.mul_one, one_kronecker_one, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc]

lemma spin_one :
    spin n (fun _ => (1 : Matrix X X ℂ)) = 1 := by
  rw [spin, rowBlockDiagonal_one, Matrix.mul_one, ← mul_kronecker_mul,
    dft_mul_conjTranspose, Matrix.mul_one, one_kronecker_one]

lemma spin_norm_le (f : Fin n → Matrix X Y ℂ) : ‖spin n f‖ ≤ ‖f‖ := by
  rw [spin]
  apply (l2_opNorm_mul ..).trans
  nth_rw 1 [← mul_one ‖f‖]
  apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
  · apply (l2_opNorm_mul ..).trans
    rw [l2_opNorm_kronecker, l2_norm_rowBlockDiagonal]
    exact mul_le_of_le_one_left (norm_nonneg _) <|
      (mul_le_of_le_one_left (norm_nonneg _) (l2_dft_le _)).trans l2_opNorm_one_le
  · rw [l2_opNorm_kronecker, l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l2_dft_le _)).trans l2_opNorm_one_le

lemma spin_apply (f : Fin n → Matrix X Y ℂ) (i j) :
    spin n f i j = (dft n * diagonal (fun k => f k i.2 j.2) * (dft n)ᴴ) i.1 j.1 := by
  rw [spin, Matrix.mul_apply, Matrix.mul_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, rowBlockDiagonal_apply,
    Matrix.one_apply, diagonal_apply]

/-- Cyclic mode matrix for a polynomial matrix. -/
def loop (g : Matrix X Y (Polynomial ℂ)) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  spin n fun j => g.map (Polynomial.evalRingHom (r * (sample j : ℂ)))

lemma loop_mul (g : Matrix X Y (Polynomial ℂ)) (h : Matrix Y Z (Polynomial ℂ)) :
    loop r n (g * h) = loop r n g * loop r n h := by
  simp only [loop, Matrix.map_mul, spin_mul]

lemma loop_one : loop r n (1 : Matrix X X (Polynomial ℂ)) = 1 := by
  simp only [loop, Matrix.map_one _ (map_zero _) (map_one _), spin_one]

lemma loop_norm_le (g : Matrix X Y (Polynomial ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z : Circle, ‖g.map (Polynomial.evalRingHom (r * (z : ℂ)))‖ ≤ b) :
    ‖loop r n g‖ ≤ b :=
  (spin_norm_le ..).trans <| (pi_norm_le_iff_of_nonneg hb).mpr fun _ => h _

lemma loop_apply (g : Matrix X Y (Polynomial ℂ)) (i j)
    (h : (g i.2 j.2).natDegree < n) :
    loop r n g i j = (g i.2 j.2).coeff (i.1 - j.1 : Fin n).val *
      (r:ℂ) ^ (i.1 - j.1 : Fin n).val := by
  let : NeZero n := ⟨i.1.pos.ne'⟩
  have hd :
      diagonal (fun l : Fin n => g.map (Polynomial.evalRingHom (r * (sample l : ℂ))) i.2 j.2)
      = ∑ k : Fin n, ((g i.2 j.2).coeff k.val * (r:ℂ) ^ k.val) •
        diagonal (fun l => (sample l : ℂ) ^ k.val) := by
    ext a b
    by_cases e : a=b
    · subst b
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.map_apply,
        Polynomial.coe_evalRingHom, smul_eq_mul, Polynomial.eval_eq_sum_range' h]
      simp_rw [mul_pow, ← mul_assoc]
      exact (Fin.sum_univ_eq_sum_range (fun k => _ * (sample a : ℂ) ^ k) n).symm
    · simp [Matrix.sum_apply, e]
  have hv (k : Fin n) : i.1 - k = j.1 ↔ k = i.1 - j.1 := by
    rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, eq_comm, add_comm]
  rw [loop, spin_apply, hd]
  simp [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, dft_mul_diag_pow_mul_conjTranspose, hv]

lemma off_seam (g : Matrix X Y (Polynomial ℂ)) (i j) (h :
    (g i.2 j.2).natDegree ≤ i.1.val ∨
    j.1.val + (g i.2 j.2).natDegree < n) :
    loop r n g i j = wind r n g i j := by
  have d : (g i.2 j.2).natDegree < n := by omega
  rw [loop_apply _ _ _ _ _ d, wind_apply]
  split
  next hij => rw [Fin.sub_val_of_le hij]
  next hij =>
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt
      (show (g i.2 j.2).natDegree < n - j.1.val + i.1.val by omega), zero_mul]

/-- Compress a larger loop. -/
lemma wind_norm_le (g : Matrix X Y (Polynomial ℂ)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z : Circle, ‖g.map (Polynomial.evalRingHom (r * (z : ℂ)))‖ ≤ b) :
    ‖wind r n g‖ ≤ b := by
  let d := Finset.univ.sup (fun a : X × Y => (g a.1 a.2).natDegree)
  let f : Fin n → Fin (n+d) := Fin.castAdd d
  have hf : Function.Injective f := fun i j h => Fin.ext (congrArg (@Fin.val (n+d)) h)
  suffices wind r n g = (loop r (n+d) g).submatrix (Prod.map f id) (Prod.map f id) by
    rw [this]
    exact (l2_opNorm_submatrix_le (hf.prodMap Function.injective_id)
        (hf.prodMap Function.injective_id) _).trans (loop_norm_le r _ g hb h)
  ext i j
  symm
  have hd : (g i.2 j.2).natDegree ≤ d :=
    Finset.le_sup (f := fun a : X × Y => (g a.1 a.2).natDegree) (Finset.mem_univ (i.2,j.2))
  exact off_seam r (n+d) g (Prod.map f id i) (Prod.map f id j)
    (Or.inr (Nat.add_lt_add_of_lt_of_le j.1.isLt hd))

end

/-- Relative gate is identity off seam strip, in either set of indices. -/
lemma off_seam_relative [Fintype X] [DecidableEq X] (g h : Matrix X X (Polynomial ℂ))
    (gh : g * h = 1) (d : ℕ)
    (hg : ∀ x y, (g x y).natDegree ≤ d)
    (hh : ∀ x y, (h x y).natDegree ≤ d)
    (i j : Fin n × X)
    (hs : d ≤ i.1.val ∨ j.1.val + d < n) :
    (loop r n g * wind r n h) i j = (1 : Matrix _ _ ℂ) i j := by
  rcases hs with row|col
  · rw [← wind_one r n, ← gh, wind_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [off_seam r n g i k (Or.inl ((hg ..).trans row))]
  · rw [← loop_one r n, ← gh, loop_mul, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [off_seam r n h k j (Or.inr ((Nat.add_le_add_left (hh ..) _).trans_lt col))]

/-- Winding commutes with forward nilpotent mode translation. -/
lemma slide_mul_wind [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    (p : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, M i j = if i.val = j.val + p then 1 else 0)
    (g : Matrix X Y (Polynomial ℂ)) :
    (M ⊗ₖ 1) * wind r n g = wind r n g * (M ⊗ₖ 1) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, h, wind_apply]
  by_cases hle : j.val + p ≤ i.val
  · rw [Finset.sum_eq_single_of_mem (⟨i.val - p, by omega⟩ : Fin n) (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem (⟨j.val + p, by omega⟩ : Fin n) (Finset.mem_univ _)]
    · simp only [Fin.le_iff_val_le_val]
      split_ifs <;> try omega
      rw [show i.val - p - j.val = i.val - (j.val+p) by omega]
    · intro k _ hk
      simp only [Ne, Fin.ext_iff] at hk
      rw [ite_eq_right hk]
    · intro k _ hk
      simp only [Ne, Fin.ext_iff] at hk
      split_ifs <;> first | rfl | omega
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro k _ <;>
      split_ifs <;> first | rfl | omega

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Triangle
section

/-!
# Analytic triangular decomposition

For complex holomorphic matrix samples in mode coordinates, the usual
negative-power diagonal rescaling extends holomorphically across zero,
at which it gives a lower-triangular Toeplitz matrix. The remaining terms
have degree at least the number of samples.

This is the linear algebra for the two-radii comparison (§K4.3 of Schanuel).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Matrix Window Metric
open scoped Kronecker

variable {n : ℕ} {X Y : Type}

def tail (k : ℕ) (f : ℂ → ℂ) : ℂ → ℂ :=
  (Function.swap dslope 0)^[k] f

lemma tail_succ (k) (f : ℂ → ℂ) :
    tail (k+1) f = dslope (tail k f) 0 :=
  Function.iterate_succ_apply' ..

lemma tail_hol {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (k) :
    DiffContOnCl ℂ (tail k f) (ball 0 1) := by
  induction k with
  | zero => exact hf
  | succ k h =>
    have h0 := ball_mem_nhds (0 : ℂ) zero_lt_one
    rw [tail_succ]
    exact ⟨(Complex.differentiableOn_dslope h0).mpr h.1,
      (continuousOn_dslope (Filter.mem_of_superset h0 subset_closure)).mpr
        ⟨h.2, h.1.differentiableAt h0⟩⟩

lemma tail_sum (f : ℂ → ℂ) (z) (k) :
    f z = (∑ q ∈ Finset.range k, tail q f 0 * z^q) + z^k * tail k f z := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul]
    rfl
  | succ k h =>
    have h' := sub_smul_dslope (tail k f) 0 z
    rw [h, Finset.sum_range_succ, tail_succ, pow_succ]
    rw [sub_zero, smul_eq_mul] at h'
    rw [mul_assoc, h']
    ring

def restMat (f : ℂ → ℂ) (z : ℂ) (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  dft n * diagonal (fun i => (sample i : ℂ)^k * tail k f (z * sample i)) * (dft n)ᴴ

private lemma rest_split (f : ℂ → ℂ) (z : ℂ) (n k : ℕ) :
    dft n * diagonal (fun i => f (z * sample i)) * (dft n)ᴴ =
    (∑ q ∈ Finset.range k,
      (tail q f 0 * z ^ q) •
        (dft n * diagonal (fun i => (sample i : ℂ)^q) * (dft n)ᴴ)) +
      z^k • restMat f z n k := by
  simp_rw [restMat, ← Matrix.smul_mul _ _ (dft n)ᴴ, ← Matrix.mul_smul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases e : i = j
  · subst j
    simp only [diagonal_apply_eq]
    nth_rw 1 [tail_sum f _ k]
    simp_rw [mul_pow, mul_assoc]
  · simp [e]

private lemma rest_alias (f : ℂ → ℂ) (z : ℂ) (i j : Fin n) :
    (dft n * diagonal (fun l : Fin n => f (z * sample l)) * (dft n)ᴴ) i j =
    (if j.val ≤ i.val then tail (i.val - j.val) f 0 * z ^ (i.val - j.val) else 0) +
      z ^ (n + i.val - j.val) * restMat f z n (n + i.val - j.val) i j := by
  let : NeZero n := ⟨i.pos.ne'⟩
  rw [rest_split _ _ n (n + i.val - j.val)]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    dft_mul_diag_pow_mul_conjTranspose, of_apply, add_left_inj]
  have unique (q : ℕ) (hq : q ∈ Finset.range (n + i.val - j.val))
      (h : i - (Fin.ofNat n q) = j) : i.val = j.val + q := by
    rw [Finset.mem_range] at hq
    rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_ofNat,
      Nat.add_mod_mod] at h
    by_cases h' : j.val + q < n
    · rwa [Nat.mod_eq_of_lt h'] at h
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem (i.val - j.val) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left, mul_one]
      rw [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_ofNat,
        Nat.add_mod_mod, Nat.add_sub_of_le h, Nat.mod_eq_of_lt i.isLt]
    · intro q hq hne
      rw [ite_eq_right, mul_zero]
      intro e
      have := unique q hq e
      omega
  next h =>
    apply Finset.sum_eq_zero
    intro q hq
    rw [ite_eq_right, mul_zero]
    intro e
    have := unique q hq e
    omega

private lemma rest_hol {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (ball 0 1)) (i j : Fin n) (k : ℕ) :
    DiffContOnCl ℂ (fun z => restMat f z n k i j) (ball 0 1) := by
  have hf' (l : Fin n) : DiffContOnCl ℂ (fun z : ℂ => tail k f (z * sample l)) (ball 0 1) :=
    (tail_hol hf k).comp (g := fun z : ℂ => z * sample l)
      ⟨by fun_prop, by fun_prop⟩ (fun z hz => by simpa using hz)
  simp_rw [restMat, Matrix.mul_apply (N := (dft n)ᴴ), Matrix.mul_diagonal]
  constructor
  · have h := fun l => (hf' l).1
    fun_prop
  · have h := fun l => (hf' l).2
    fun_prop

/-- The mode roll-up on circles of holomorphic samples. -/
def bank [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (J : ℂ → Matrix X Y ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Winding.spin n fun j => J (z * sample j)

variable (J : ℂ → Matrix X Y ℂ)

/-- The triangular part. -/
def triangle (n : ℕ) (z : ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j => if j.1.val ≤ i.1.val then
    tail (i.1.val - j.1.val) (fun w => J w i.2 j.2) 0 * z ^ (i.1.val - j.1.val) else 0

lemma triangle_apply (z : ℂ) (i : Fin n × X) (j) :
    triangle J n z i j = if j.1.val ≤ i.1.val then
      tail (i.1.val - j.1.val) (fun w => J w i.2 j.2) 0 * z ^ (i.1.val - j.1.val) else 0 := rfl

/-- The wrapped tail. -/
def spill (n : ℕ) (z : ℂ) : Matrix (Fin n × X) (Fin n × Y) ℂ :=
  Matrix.of fun i j =>
    restMat (fun w => J w i.2 j.2) z n (n + i.1.val - j.1.val) i.1 j.1

/-- Holomorphic extension of the diagonally corrected bank. -/
def core (n : ℕ) (z : ℂ) :=
  triangle J n 1 + z ^ n • spill J n z

lemma triangle_zero : triangle J n 0 = 1 ⊗ₖ J 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [triangle_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp only [le_refl, ite_true, tsub_self, pow_zero, one_mul, mul_one]
    rfl
  · rw [ite_eq_right h, zero_mul]
    split
    · rw [zero_pow (by omega), mul_zero]
    rfl

lemma core_zero [NeZero n] : core J n 0 = triangle J n 1 := by
  simp [core, NeZero.ne n]

lemma triangle_hol (i j) :
    DiffContOnCl ℂ (fun z => triangle J n z i j) (ball 0 1) := by
  unfold triangle
  simp only [of_apply]
  split <;> exact ⟨by fun_prop, by fun_prop⟩

lemma spill_hol (h : ∀ x y, DiffContOnCl ℂ (fun z => J z x y) (ball 0 1)) (i j) :
    DiffContOnCl ℂ (fun z => spill J n z i j) (ball 0 1) :=
  rest_hol (h ..) _ _ _

lemma core_hol (h : ∀ x y, DiffContOnCl ℂ (fun z => J z x y) (ball 0 1)) (i j) :
    DiffContOnCl ℂ (fun z => core J n z i j) (ball 0 1) := by
  simp only [core, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rcases spill_hol J h i j with ⟨h₁, h₂⟩
  exact ⟨by fun_prop, by fun_prop⟩

/-- Mode scale and complementary mode scale. -/
def twist (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => z ^ i.val

def curl (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i => z ^ (n - i.val)

lemma twist_one (n) : twist n 1 = 1 := by
  ext i j
  simp [twist, diagonal_apply, Matrix.one_apply]

lemma twist_mul (n) (z w) : twist n z * twist n w = twist n (z*w) := by
  simp [twist, mul_pow]

lemma curl_mul_twist (z : ℂ) :
    curl n z * twist n z = z ^ n • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [curl, twist, diagonal_apply, Matrix.one_apply, ← pow_add]
  split
  · subst j
    rw [Nat.sub_add_cancel i.isLt.le]
  · rfl

lemma diagonal_kronecker_one [DecidableEq X] [DecidableEq Y] (a : X → ℂ) :
    diagonal a ⊗ₖ (1 : Matrix Y Y ℂ) = diagonal (fun p => a p.1) := by
  simpa using diagonal_kronecker_diagonal a (fun _ : Y => 1)

section
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma triangle_twist (z : ℂ) :
    triangle J n z * (twist n z ⊗ₖ 1) = (twist n z ⊗ₖ 1) * triangle J n 1 := by
  ext i j
  simp only [twist, diagonal_kronecker_one, Matrix.mul_diagonal, Matrix.diagonal_mul,
    triangle_apply, one_pow, mul_one]
  split
  · next h => rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  simp

lemma bank_eq (z : ℂ) :
    bank J n z = triangle J n z +
      ((twist n z ⊗ₖ 1) * spill J n z * (curl n z ⊗ₖ 1)) := by
  ext i j
  simp only [bank, spin_apply, Matrix.add_apply, twist, curl, diagonal_kronecker_one,
    Matrix.mul_diagonal, Matrix.diagonal_mul, triangle_apply, spill, of_apply]
  rw [rest_alias (fun w => J w i.2 j.2), show n + i.1.val - j.1.val = i.1.val + (n - j.1.val) by omega,
    pow_add]
  ring

lemma bank_twist (z : ℂ) :
    bank J n z * (twist n z ⊗ₖ 1) = (twist n z ⊗ₖ 1) * core J n z := by
  rw [bank_eq, Matrix.add_mul, triangle_twist, core, Matrix.mul_add, Matrix.mul_assoc,
    ← mul_kronecker_mul, curl_mul_twist, smul_kronecker, Matrix.mul_one, one_kronecker_one,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

lemma core_eq (z : ℂ) (hz : z ≠ 0) :
    core J n z = (twist n z⁻¹ ⊗ₖ 1) * (bank J n z * (twist n z ⊗ₖ 1)) := by
  rw [bank_twist, ← Matrix.mul_assoc, ← mul_kronecker_mul, twist_mul, inv_mul_cancel₀ hz,
    twist_one, Matrix.mul_one, one_kronecker_one, Matrix.one_mul]

end

open scoped Matrix.Norms.L2Operator

lemma norm_twist_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖twist n z‖ ≤ 1 := by
  rw [twist, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg z) hz

lemma norm_twist_le_exp {z : ℂ} {u : ℝ} (hz : ‖z‖ = Real.exp u) (hu : 0 ≤ u) :
    ‖twist n z‖ ≤ Real.exp (n*u) := by
  rw [twist, l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  rw [norm_pow, hz, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hu

variable {P : ℕ} (p : Fin P) (m : ℕ)

/-- Window inclusion. -/
def into : Matrix (Fin (P*m)) (Fin m) ℂ := (rd (port p m))ᴴ

lemma norm_into : ‖into p m‖ ≤ 1 := by
  rw [into, l2_opNorm_conjTranspose]
  exact (l2_opNorm_submatrix_le (port_inj p m) Function.injective_id (1 : Matrix _ _ ℂ)).trans
    l2_opNorm_one_le

lemma norm_curl_into {z : ℂ} {u : ℝ} (hz : ‖z‖ = Real.exp (-u)) (hu : 0 ≤ u) :
    ‖curl (P*m) z * into p m‖ ≤ Real.exp (-((P - (p.val:ℝ) - 1) * m * u)) := by
  rw [curl, into, diagonal_rd_adj]
  apply (l2_opNorm_mul ..).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (norm_into p m)).trans
  rw [l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
  intro i
  rw [Function.comp_apply, norm_pow, hz, ← Real.exp_nat_mul, Real.exp_le_exp,
    Nat.cast_sub (port p m i).isLt.le, val_port]
  push_cast
  have h : (i.val:ℝ) ≤ m := by exact_mod_cast i.isLt.le
  linarith only [mul_le_mul_of_nonneg_right h hu]

section
variable [DecidableEq Y]

lemma into_kronecker :
    into p m ⊗ₖ (1 : Matrix Y Y ℂ) = (rd (Prod.map (port p m) (id : Y → Y)))ᴴ := by
  rw [into, ← rd_tensor, conjTranspose_kronecker, conjTranspose_one]

variable [Fintype Y]

lemma triangle_into_prior (z : ℂ) (i : Fin (P*m)) (x) (j) (hi : i.val < p.val*m) :
    (triangle J (P*m) z * (into p m ⊗ₖ (1 : Matrix Y Y ℂ))) (i, x) j = 0 := by
  rw [into_kronecker, mul_rd_adj, triangle_apply, ite_eq_right]
  simp only [Prod.map_fst, val_port]
  omega

lemma triangle_into (z : ℂ) :
    (triangle J (P*m) z * (into p m ⊗ₖ 1)).submatrix (Prod.map (port p m) id) id =
      triangle J m z := by
  ext i j
  rw [submatrix_apply, id_eq, into_kronecker, mul_rd_adj, triangle_apply, triangle_apply]
  simp [Nat.add_sub_add_left]

lemma triangle_into_eq [Fintype X] [DecidableEq X] (z : ℂ) :
    triangle J (P*m) z * (into p m ⊗ₖ (1 : Matrix Y Y ℂ)) =
      bank J (P*m) z * (into p m ⊗ₖ 1) -
        (twist (P*m) z ⊗ₖ 1) * (spill J (P*m) z * ((curl (P*m) z * into p m) ⊗ₖ 1)) := by
  rw [bank_eq, Matrix.add_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc, add_sub_cancel_right]

end

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.Gauge
section

/-!
# The holomorphic gauge inequality

Condition on a metric state space with doors and circle interpolation.
No metric compatibility hypotheses needed to formulate this.
-/

section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Circuit Presentation CAT
open scoped Matrix.Norms.L2Operator
open MeasureTheory Filter Topology Metric

variable {ι : Type} {w : ThermalScale ι}

/-- Gauge interpolation law: the usual distance mean inequality on loops
continues to hold after changing basis holomorphically at each raw coordinate
on one side. Instead of any limit-measure setup, allow any continuous majorant
of the boundary discrepancies. No need for any regularity of the run data
or even nonsingularity of matrices at other disk points. -/
class Gauge (X : ThermalReg w → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)] : Prop where
  major {A : ThermalReg w} (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) (closedBall 0 1) ∧
      AnalyticOnNhd ℂ (f i) (ball 0 1))
    (g : (ι → ℂ) → ((GateSystem.Gate A A)))
    (hg : ∀ z, z = 0 ∨ (∀ i, ‖z i‖ = 1) → ∀ᶠ i in w.U, (g z).mat i = f i (z i))
    (x y : C(Circle, X A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      dist (run (g (fun i => (z i : ℂ))) (x p)) (y p) ≤ c p) :
    dist (run (g 0) (wCenter x)) (wCenter y) ≤ ∫ z, c z ∂circleMeasure

variable {X : ThermalReg w → Type*} [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]
variable {Y : ThermalReg w → Type*} [Wires Y] [∀ A, MetricSpace (Y A)] [∀ A, WSpace (Y A)]

theorem Gauge.of_map [Gauge Y] (e : ∀ A, X A → Y A)
    (hd : ∀ A, Isometry (e A))
    (hw : ∀ A, WMap (e A))
    (hr : ∀ A (g : (GateSystem.Gate A A)) (x : X A), e A (run g x) = run g (e A x)) : Gauge X where
  major {A} f hf g hg x y c h := by
    let v : C(Circle, Y A) := ⟨_, (hd A).continuous.comp x.continuous⟩
    let u : C(Circle, Y A) := ⟨_, (hd A).continuous.comp y.continuous⟩
    rw [← (hd A).dist_eq, hr, (hw A).map x v (fun _ => rfl), (hw A).map y u (fun _ => rfl)]
    refine Gauge.major f hf g hg v u c fun z p hp => ?_
    change dist (run _ (e A (x p))) (e A (y p)) ≤ _
    rw [← hr, (hd A).dist_eq]
    exact h z p hp

end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Traces
section

/-! # Arithmetic traces on PP presentations (§K5)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical

/-- RowTest over conditioning and output rows. -/
structure Trace (X : Type) where
  K : Type
  [fintype : Fintype K]
  rows : RowTest (K ⊕ X)

instance fieldsch19404p0 : OAI.schProjectionType (@Trace.fintype) := @Trace.fintype

variable {X Y : Type}

namespace Trace

abbrev eval (t : Trace X) (σ : Places.Arch) : PP X where
  K := t.K
  gen := t.rows.eval σ

abbrev leaf (r : RowTest X) : Trace X where
  K := Empty
  rows := r.rows _ (Equiv.emptySum _ _).injective

lemma eval_leaf (r : RowTest X) (σ : Places.Arch) :
    (leaf r).eval σ = (r.eval σ).pp := rfl

abbrev cond (t : Trace X) : RowTest t.K :=
  t.rows.rows _ Sum.inl_injective

lemma eval_cond (t : Trace X) (σ : Places.Arch) :
    t.cond.eval σ = (t.eval σ).cond := rfl

abbrev reindex (t : Trace X) (e : X ≃ Y) : Trace Y where
  K := t.K
  rows := t.rows.rows _ ((Equiv.refl _).sumCongr e.symm).injective

lemma eval_reindex (t : Trace X) (e : X ≃ Y) (σ : Places.Arch) :
    (t.reindex e).eval σ = (t.eval σ).reindex e := rfl

variable {R : Bool → Type}

abbrev sigma (ts : ∀ i, Trace (R i)) : Trace (Sigma R) where
  K := Σ i, (ts i).K
  rows := (RowTest.sigma (fun i => (ts i).rows)).rows _ (Equiv.sigmaSumDistrib _ _).symm.injective

lemma eval_sigma (ts : ∀ i, Trace (R i)) (σ : Places.Arch) :
    (sigma ts).eval σ = PP.sigma (fun i => (ts i).eval σ) := by
  simp only [sigma, eval, RowTest.eval_rows, RowTest.eval_sigma]


abbrev sides (t : Trace X) (s : Trace Y) (i : Bool) : Trace (bif i then Y else X) :=
  Bool.rec (motive := fun i => Trace (bif i then Y else X)) t s i

abbrev sum (t : Trace X) (s : Trace Y) : Trace (X ⊕ Y) :=
  (sigma (sides t s)).reindex (Equiv.sumEquivSigmaBool X Y).symm

lemma eval_sum (t : Trace X) (s : Trace Y) (σ : Places.Arch) :
    (t.sum s).eval σ = (t.eval σ).sum (s.eval σ) := by
  rw [sum, eval_reindex, eval_sigma,
    show (fun i => (sides t s i).eval σ) = PP.sides (t.eval σ) (s.eval σ) from by
      funext i; cases i <;> rfl]


abbrev fiber [Fintype X] (t : Trace (X ⊕ Y)) : Trace Y where
  K := t.K ⊕ X
  rows := t.rows.rows _ (Equiv.sumAssoc ..).injective

lemma eval_fiber [Fintype X] (t : Trace (X ⊕ Y)) (σ : Places.Arch) :
    t.fiber.eval σ = (t.eval σ).fiber := rfl

abbrev push [Fintype X] (t : Trace X) (M : Matrix Y X ℂ) (h : Surj M) : Trace Y where
  K := t.K
  rows := t.rows.push (fromBlocks 1 0 0 M) (Surj.one.blocks h)

end Trace

def Fixed (M : Matrix Y X ℂ) : Prop := ∀ σ : Places.Arch, ∀ i j, σ (M i j) = M i j

lemma Fixed.blocks {M : Matrix Y X ℂ} (h : Fixed M) (A : Type) [DecidableEq A] :
    Fixed (fromBlocks (1 : Matrix A A ℂ) 0 0 M) := by
  rintro σ (i|i) (j|j) <;> simp [Matrix.one_apply, h σ]

namespace Trace

lemma eval_push [Fintype X] (t : Trace X) {M : Matrix Y X ℂ} (h : Surj M)
    (hf : Fixed M) (σ : Places.Arch) :
    (t.push M h).eval σ = (t.eval σ).push M h := by
  simp only [eval, push, RowTest.eval_push _ _ _ σ (hf.blocks _ σ)]


variable [Fintype X] [Fintype Y]

/-- Trace validity, including site count cap N. -/
structure OK (t : Trace X) (μ : Places.Law) (N : ℕ) (d e c : ℝ) : Prop where
  valid : t.rows.Valid μ d e c
  sites : t.rows.g.portLayout.sites.card ≤ N

variable {μ : Places.Law} {N : ℕ} {d e c : ℝ}

lemma ok_leaf {r : RowTest X} (hr : r.Valid μ d e c) (hn : r.g.portLayout.sites.card ≤ N) :
    (leaf r).OK μ N d e c :=
  ⟨hr.rows .., hn⟩

namespace OK

variable {t : Trace X}

lemma mono (h : t.OK μ N d e c) {N' d' e' c'} (hn : N ≤ N') (hd : d ≤ d') (he : e ≤ e')
    (hc : c ≤ c') : t.OK μ N' d' e' c' :=
  ⟨h.valid.mono hd he hc, h.sites.trans hn⟩

lemma cond (h : t.OK μ N d e c) : t.cond.Valid μ d e c := h.valid.rows ..

lemma reindex (h : t.OK μ N d e c) (f : X ≃ Y) : (t.reindex f).OK μ N d e c :=
  ⟨h.valid.rows .., h.sites⟩

lemma fiber {t : Trace (X ⊕ Y)} (h : t.OK μ N d e c) : t.fiber.OK μ N d e c :=
  ⟨h.valid.rows .., h.sites⟩

lemma push (h : t.OK μ N d e c) {M : Matrix Y X ℂ} (hM : Surj M)
    (hf : Fixed M) {b} (hm : HeightBound μ b M) :
    (t.push M hM).OK μ N d e ((1+b)+c) := by
  refine ⟨?_, h.sites⟩
  simpa only [Trace.push,zero_add] using
    h.valid.push _ (Surj.one.blocks hM) (hf.blocks _) (HeightBound.one.blocks hm)

lemma sigma {R : Bool → Type} [∀ i, Fintype (R i)] (ts : ∀ i, Trace (R i))
    (h : ∀ i, (ts i).OK μ N d e c) :
    (sigma ts).OK μ (2*N) (RowTest.overhead N*d) (5*e) (1+(c+c)) :=
  ⟨(RowTest.valid_sigma (fun i => (ts i).rows) (fun i => (h i).valid)
    (fun i => (h i).sites)).rows ..,
    RowTest.sites_sigma _ (fun i => (h i).sites)⟩

lemma sum {s : Trace Y} (h : t.OK μ N d e c) (k : s.OK μ N d e c) :
    (t.sum s).OK μ (2*N) (RowTest.overhead N*d) (5*e) (1+(c+c)) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => inferInstanceAs (Fintype X)
    | true => inferInstanceAs (Fintype Y)
  exact (sigma (sides t s) (by rintro (_|_); exact h; exact k)).reindex _

end OK

end Trace

/-! ## Elementary paid row operations -/

variable [Fintype X] [Fintype Y]

lemma HeightBound.zero {μ} : HeightBound μ 0 (0 : Matrix Y X ℂ) := MatrixHeight.MeanBound.zero

lemma HeightBound.mono {μ b c} {M : Matrix Y X ℂ} (h : HeightBound μ b M) (hle : b ≤ c) :
    HeightBound μ c M := MatrixHeight.MeanBound.mono h hle

structure CanPush (M : Matrix Y X ℂ) : Prop where
  fixed : Fixed M
  cash (μ) : HeightBound μ 3 M

def CanPull (M : Matrix Y X ℂ) : Prop := ∃ s : Split M, CanPush s.mat

lemma CanPush.codiag (X : Type) [Fintype X] [DecidableEq X] :
    CanPush (fromCols (1 : Matrix X X ℂ) (1 : Matrix X X ℂ)) where
  fixed := by rintro σ i (j|j) <;> simp [Matrix.one_apply]
  cash _ := (HeightBound.one.cols HeightBound.one).mono (by norm_num)

lemma CanPush.rows [DecidableEq X] {f : Y → X} (hf : Function.Injective f) :
    CanPush ((1 : Matrix X X ℂ).submatrix f id) where
  fixed := by intro σ i j; simp [Matrix.one_apply]
  cash _ := (HeightBound.one.submatrix hf Function.injective_id).mono (by norm_num)

lemma CanPull.diag (X : Type) [Fintype X] [DecidableEq X] :
    CanPull (fromRows (1 : Matrix X X ℂ) (1 : Matrix X X ℂ)) := by
  let A : Matrix (X ⊕ X) (X ⊕ X) ℂ := fromBlocks (-1) 1 0 1
  have h : Function.Involutive A.mulVec := by
    intro v
    rw [mulVec_mulVec, show A * A = 1 from by simp [A, fromBlocks_multiply], one_mulVec]
  have hc : CanPush A := by
    constructor
    · rintro σ (i|i) (j|j) <;> simp [A,Matrix.one_apply]
    · intro μ
      rw [show A = fromRows (fromCols (-1) 1) (fromCols 0 1) from by
        ext (i|i) (j|j) <;> rfl]
      exact ((HeightBound.one.neg.cols HeightBound.one).rows (HeightBound.zero.cols HeightBound.one)).mono (by norm_num)
  refine ⟨⟨X,A,h.surjective,h.injective,?_⟩,hc⟩
  intro v
  rw [fromRows_mulVec, one_mulVec, show A = fromBlocks (-1) 1 0 1 from rfl,
    fromBlocks_mulVec]
  simp [PP.pad,neg_mulVec]

lemma CanPull.cols [DecidableEq Y] {f : X → Y} (hf : Function.Injective f) :
    CanPull ((1 : Matrix Y Y ℂ).submatrix id f) := by
  let J := {y // y ∉ Set.range f}
  let e : J ⊕ X ≃ Y := (Equiv.sumComm ..).trans <|
    ((Equiv.ofInjective f hf).sumCongr (.refl J)).trans (Equiv.Set.sumCompl _)
  have q (x) : e (.inr x) = f x := rfl

  let A := (1 : Matrix Y Y ℂ).submatrix e id
  have act (v) (j) : (A *ᵥ v) j = v (e j) := by simp [A, mulVec, dotProduct, Matrix.one_apply]
  refine ⟨⟨J,A,Surj.one.rows e.injective,?_,?_⟩,CanPush.rows e.injective⟩
  · intro v w eq
    ext y
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [← act v j, ← act w j, eq]
  · intro v
    ext (j|x) <;> rw [act] <;>
      simp [mulVec, dotProduct, Matrix.one_apply, PP.pad, ← q]

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.TemperaturePair
section

/-!
# Transvection estimate at two temperatures

An ThermalSystem-scale estimate for three bits, the input for activating a
Ghost MatrixAction. Only needed when temp = eps.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace ThermalSystem

open Presentation Circuit MatrixAction

variable {ι : Type} {w : ThermalScale ι}

/-- Thermal bit estimate, raw additive gate between two temperatures. -/
structure TwoTempBound (E : ThermalSystem w) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  bound (te : w.temp = w.eps) (P : Pattern w)
    {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j)
    (d : (GateSystem.Gate (GateSystem.pair (P.block Quart) (P.block (Fin 2))) (GateSystem.pair (P.block Quart) (P.block (Fin 2))))) :
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    let g := ComplexGL.additive h (Real.exp (-a * P.k))
    let x := (Wiring.pack (P.ghz E Quart u u) (P.ghz E (Fin 2) t t))
    (∀ b r s, d.mat b r s =
      ∏ l, g.val (r.1 l, r.2 l) (s.1 l, s.2 l)) →
    dist (run d x) x * √(Real.log P.k) ≤ C * Real.exp (-a / C)

end ThermalSystem
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Bounded
section

/-!
# Boundedness of winding and batches

`Valid` is the condition on polynomial gates at a radius for the
center recovery estimate: bounded thermal cost of the gate and its
inverse around the circle. This will ensure pushes stay in cell
components, whether evaluated at phases or at a shift.

Also: pointwise floating implies a cross-block batch boundedSurj.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open OAI.Analysis.MatrixNorm

open Presentation Pairing Matrix Window Filter
open scoped Polynomial Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

/-- Gate and inverse have thermal cost (fare) at most B around the circle. -/
def Valid (w : ThermalScale ι) (X : Reg ι) (r : ℝ) (g : ∀ i, PolyGate (X i)) (B : ℝ) : Prop :=
  ∀ θ : ι → Circle, BoundedSurj w X X (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B

variable {w : ThermalScale ι} {X Y : Reg ι} {r B : ℝ}

/-- Uniformize by selecting a counterexample pointwise. -/
lemma throughout {J : ι → Type*} [∀ i, Nonempty (J i)] {U : Filter ι}
    {p : ∀ i, J i → Prop} (h : ∀ s : ∀ i, J i, ∀ᶠ i in U, p i (s i)) :
    ∀ᶠ i in U, ∀ j, p i j := by
  have this (i) : ∃ j₀, p i j₀ → ∀ j, p i j := by
    by_cases g : ∀ j, p i j
    · exact ⟨Classical.ofNonempty, fun _ => g⟩
    push Not at g
    exact g.imp (fun _ hj k => (hj k).elim)
  choose s hs using this
  filter_upwards [h s] with i hi
  exact hs i hi

lemma boundedSurj_iff {M N : Mats X.toFrame X} (h : ∀ i, M i * N i = 1) :
    BoundedSurj w X X M B ↔ Fare w M B ∧ Fare w N B := by
  constructor
  · rintro ⟨-, f, N', h', f'⟩
    refine ⟨f, ?_⟩
    have : N = N' := funext fun i => left_inv_eq_right_inv
      (mul_eq_one_comm.mpr (h i)) (h' i)
    rwa [this]
  · rintro ⟨f,k⟩
    exact ⟨.refl _, f, N, h, k⟩

lemma boundedSurj_swap {M N : Mats X.toFrame X} (h : ∀ i, M i * N i = 1)
    (f : BoundedSurj w X X M B) : BoundedSurj w X X N B :=
  (boundedSurj_iff fun i => mul_eq_one_comm.mpr (h i)).mpr ((boundedSurj_iff h).mp f).symm

namespace Valid

variable {g : ∀ i, PolyGate (X i)}

lemma turn (h : Valid w X r g B) (θ : ι → Circle) :
    BoundedSurj w X X (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B := h θ

lemma iff_fare :
    Valid w X r g B ↔ ∀ θ : ι → Circle,
      Fare w (fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val) B ∧
      Fare w (fun i => (Pairing.eval (r * (θ i : ℂ)) ((g i)⁻¹)).val) B :=
  forall_congr' fun θ => boundedSurj_iff fun i => by simp

lemma inv (h : Valid w X r g B) : Valid w X r (fun i => (g i)⁻¹) B :=
  fun θ => boundedSurj_swap (fun i => by simp) (h θ)

lemma mono {B' : ℝ} (h : Valid w X r g B) (e : B ≤ B') : Valid w X r g B' :=
  fun θ => (h θ).mono e

lemma bound (h : Valid w X r g B) {s : ℝ} (hs : B < s) :
    ∀ᶠ i in w.U, ∀ z : Circle,
      ‖(Pairing.eval (r * (z : ℂ)) (g i)).val‖ ≤ Real.exp (s / w.temp i) :=
  throughout fun θ => (h θ).fare s hs

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

omit [∀ i, NeZero (n i)] in
lemma fare_wind (h : Valid w X r g B) : Fare w (fun i => wind r (n i) (g i).val) B := by
  intro s hs
  filter_upwards [h.bound hs] with i hi
  exact wind_norm_le _ _ _ (Real.exp_pos _).le hi

omit [∀ i, NeZero (n i)] in
lemma fare_loop (h : Valid w X r g B) : Fare w (fun i => loop r (n i) (g i).val) B := by
  intro s hs
  filter_upwards [h.bound hs] with i hi
  exact loop_norm_le _ _ _ (Real.exp_pos _).le hi

lemma boundedSurj_wind (h : Valid w X r g B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X) (fun i => wind r (n i) (g i).val) B :=
  ⟨.refl _, h.fare_wind n, _, fun i => by rw [← wind_mul, Units.mul_inv, wind_one],
    h.inv.fare_wind n⟩

lemma boundedSurj_loop (h : Valid w X r g B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X) (fun i => loop r (n i) (g i).val) B :=
  ⟨.refl _, h.fare_loop n, _, fun i => by rw [← loop_mul, Units.mul_inv, loop_one],
    h.inv.fare_loop n⟩

end Valid

section Batches

private lemma exists_minimal_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℂ) (h : ∃ N : Matrix A B ℂ, M * N = 1) :
    ∃ N : Matrix A B ℂ, M * N = 1 ∧ ∀ N' : Matrix A B ℂ, M * N' = 1 → ‖N‖ ≤ ‖N'‖ := by
  have := FiniteDimensional.proper ℂ (Matrix A B ℂ)
  have c : IsClosed {N : Matrix A B ℂ | M * N = 1} :=
    isClosed_eq (continuous_const.matrix_mul continuous_id) continuous_const
  obtain ⟨N, hN, e⟩ := c.exists_infDist_eq_dist h 0
  refine ⟨N, hN, fun N' hN' => ?_⟩
  rw [← dist_zero_left, ← e, ← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hN'

variable {J : Reg ι}

lemma fare_block {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    {M : ∀ i, J i → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, J i, Fare w (fun i => M i (j i)) B) :
    Fare w (fun i => rowBlockDiagonal (M i)) B := by
  intro s hs
  have all : ∀ᶠ i in w.U, ∀ j, ‖M i j‖ ≤ Real.exp (s / w.temp i) :=
    throughout fun j => h j s hs
  filter_upwards [all] with i hi
  rw [l2_norm_rowBlockDiagonal]
  exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr hi

lemma boundedSurj_block {M : ∀ i, J i → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, J i, BoundedSurj w X Y (fun i => M i (j i)) B) :
    BoundedSurj w (J.prod X) (J.prod Y) (fun i => rowBlockDiagonal (M i)) B := by
  classical
  let u : ∀ i, J i := fun i => Classical.ofNonempty
  refine ⟨(ComparableDims.refl _).prod (h u).peer, fare_block (J := J) (fun j => (h j).fare), ?_⟩
  have good (i) (j : J i) : ∃ N : Matrix (X i) (Y i) ℂ, M i j * N = 1 := by
    obtain ⟨N, hN, -⟩ := (h (Function.update u i j)).has_right
    exact ⟨N i, by simpa using hN i⟩
  choose N hN minimal using fun i j => exists_minimal_right (M i j) (good i j)
  refine ⟨(fun i => rowBlockDiagonal (N i)), fun i => ?_, fare_block (J := J) (fun j => ?_)⟩
  · rw [← rowBlockDiagonal_mul]
    simp only [hN, rowBlockDiagonal_one]
  · obtain ⟨N', hN', k⟩ := (h j).has_right
    exact k.toll.of_le fun i => minimal _ _ _ (hN' i)

lemma boundedSurj_dft (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w (rack n) (rack n) (fun i => dft (n i)) 0 :=
  .orth (.refl _) fun _ => dft_mul_conjTranspose _

lemma boundedSurj_dft_adjoint (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w (rack n) (rack n) (fun i => (dft (n i))ᴴ) 0 :=
  boundedSurj_swap (fun _ => dft_mul_conjTranspose _) (boundedSurj_dft n)

lemma boundedSurj_spin {n : ι → ℕ} [∀ i, NeZero (n i)]
    {M : ∀ i, Fin (n i) → Matrix (Y i) (X i) ℂ}
    (h : ∀ j : ∀ i, Fin (n i), BoundedSurj w X Y (fun i => M i (j i)) B) :
    BoundedSurj w ((rack n).prod X) ((rack n).prod Y) (fun i => spin (n i) (M i)) B :=
  (((boundedSurj_dft_adjoint n).kron_one X).trans
    ((boundedSurj_block (J := rack n) h).trans ((boundedSurj_dft n).kron_one Y))).mono (by simp)

end Batches

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Local
section

/-!
# Localizing the seam discrepancy

If the gate degree (and that of its inverse) costs at most fraction α of
the mode count, the relative gate `loop⁻¹ * wind` acts trivially off a seam
of asymptotic width fraction 2α. See `seam`.

Bookkeeping uses an orthogonal projection onto a smaller register.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Matrix Window Presentation Pairing Filter Topology
open scoped Polynomial Kronecker

/-! ### Localized operators -/

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Projector onto bulk when p projects onto seam. -/
def bulk (p : Matrix Y X ℂ) : Matrix X X ℂ :=
  1 - pᴴ * p

/-- The matrix is trivial on bulk, on both sides. -/
def Localized (p : Matrix Y X ℂ) (M : Matrix X X ℂ) : Prop :=
  bulk p * M = bulk p ∧ M * bulk p = bulk p

/-- Compression to seam. -/
def compress (p : Matrix Y X ℂ) (M : Matrix X X ℂ) : Matrix Y Y ℂ :=
  p * M * pᴴ

variable {p : Matrix Y X ℂ} {M : Matrix X X ℂ}

lemma Localized.commutes (h : Localized p M) : (pᴴ * p) * M = M * (pᴴ * p) := by
  have e := h.1.trans h.2.symm
  simpa [bulk, Matrix.mul_sub, Matrix.sub_mul] using e

lemma Localized.inverse {N : Matrix X X ℂ} (h : Localized p M)
    (hi : M * N = 1) : Localized p N := by
  constructor
  · calc
      _ = (bulk p * M) * N := by rw [h.1]
      _ = _ := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
  · calc
      _ = N * (M * bulk p) := by rw [h.2]
      _ = _ := by rw [← Matrix.mul_assoc, mul_eq_one_comm.mp hi, Matrix.one_mul]

variable [DecidableEq Y]

lemma Localized.drop (h : Localized p M) (hp : p * pᴴ = 1) :
    p * M = compress p M * p := by
  rw [compress, Matrix.mul_assoc, Matrix.mul_assoc, ← h.commutes,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp, Matrix.one_mul]

lemma Localized.includeMat (h : Localized p M) (hp : p * pᴴ = 1) :
    M * pᴴ = pᴴ * compress p M := by
  rw [compress, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.commutes,
    Matrix.mul_assoc, Matrix.mul_assoc, hp, Matrix.mul_one]

lemma Localized.compress_inverse (h : Localized p M) (hp : p * pᴴ = 1)
    {N : Matrix X X ℂ} (hi : M * N = 1) :
    compress p M * compress p N = 1 := by
  rw [show compress p N = p * N * pᴴ from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.drop hp,
    Matrix.mul_assoc p, hi, Matrix.mul_one, hp]

end

variable {ι : Type} {w : ThermalScale ι}

lemma boundedSurj_compress {X Y : Reg ι} {p : Mats Y.toFrame X} {M} {b}
    (hp : ∀ i, p i * (p i)ᴴ = 1) (hloc : ∀ i, Localized (p i) (M i))
    (hf : BoundedSurj w X X M b) : BoundedSurj w Y Y (fun i => compress (p i) (M i)) b := by
  obtain ⟨N,hN,hF⟩ := hf.has_right
  have e : Fare w p 0 := .orth hp
  exact ⟨.refl _,
    ((e.mul hf.fare).mul e.conjTranspose).mono (by simp), _,
    fun i => (hloc i).compress_inverse (hp i) (hN i),
    ((e.mul hF).mul e.conjTranspose).mono (by simp)⟩

section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

omit [Fintype X] in
open Classical in
lemma bulk_rd (f : Y → X) (hf : Function.Injective f) :
    bulk (rd f) = diagonal (fun x => if x ∈ Set.range f then 0 else 1) := by
  ext i j
  by_cases h : i ∈ Set.range f
  · obtain ⟨a, rfl⟩ := h
    simp only [bulk, Matrix.sub_apply, Matrix.mul_apply, rd_adjoint_apply, hf.eq_iff, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [rd_apply, Matrix.one_apply, diagonal_apply]
  · simp [bulk, Matrix.mul_apply, rd_apply, show ∀ k, f k ≠ i from fun _ e => h ⟨_,e⟩,
      Matrix.one_apply, diagonal_apply]

lemma localized_rd (f : Y → X) (hf : Function.Injective f) {M : Matrix X X ℂ}
    (h : ∀ i j, i ∉ Set.range f ∨ j ∉ Set.range f →
      M i j = (1 : Matrix X X ℂ) i j) :
    Localized (rd f) M := by
  constructor
  · conv_rhs => rw [← Matrix.mul_one (bulk (rd f))]
    ext i j
    rw [bulk_rd f hf, diagonal_mul, diagonal_mul]
    by_cases hi : i ∈ Set.range f
    · simp [hi]
    rw [h _ _ (Or.inl hi)]
  · conv_rhs => rw [← Matrix.one_mul (bulk (rd f))]
    ext i j
    rw [bulk_rd f hf, mul_diagonal, mul_diagonal]
    by_cases hj : j ∈ Set.range f
    · simp [hj]
    rw [h _ _ (Or.inr hj)]

end

/-! ### Relative gate and seam -/

section
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Relative gate carrying the seam operator, so that
`loop * relative = wind`. -/
def relative (r : ℝ) (n : ℕ) (g : PolyGate X) : Matrix (Fin n × X) (Fin n × X) ℂ :=
  loop r n (g⁻¹).val * wind r n g.val

lemma loop_relative (r : ℝ) (n : ℕ) (g : PolyGate X) :
    loop r n g.val * relative r n g = wind r n g.val := by
  rw [relative, ← Matrix.mul_assoc, ← loop_mul, Units.mul_inv, loop_one, Matrix.one_mul]

variable {n d : ℕ}

/-- Read first and last d positions. -/
def edge (h : 2*d ≤ n) (i : Fin (2*d)) : Fin n :=
  ⟨if i.val < d then i.val else i.val + (n - 2*d), by split <;> omega⟩

lemma edge_inj (h : 2*d ≤ n) : Function.Injective (edge h) := by
  intro i j he
  simp only [Fin.ext_iff, edge] at he ⊢
  split_ifs at he <;> omega

omit [Fintype X] [DecidableEq X] in
lemma outside_edge (h : 2*d ≤ n) (i : Fin n × X)
    (hi : i ∉ Set.range (Prod.map (edge h) id)) :
    d ≤ i.1.val ∧ i.1.val + d < n := by
  constructor
  · by_contra! e
    exact hi ⟨(⟨i.1.val, by omega⟩, i.2),
      Prod.ext (Fin.ext (ite_eq_left e)) rfl⟩
  · by_contra! e
    apply hi
    refine ⟨(⟨i.1.val - (n - 2*d), by omega⟩, i.2), Prod.ext (Fin.ext ?_) rfl⟩
    simp only [Prod.map_fst, edge]
    split <;> omega

lemma localized_relative (r : ℝ) (h : 2*d ≤ n) (g : PolyGate X)
    (hg : ∀ x y, (g.val x y).natDegree ≤ d)
    (hg' : ∀ x y, ((g⁻¹).val x y).natDegree ≤ d) :
    Localized (rd (edge h) ⊗ₖ (1 : Matrix X X ℂ)) (relative r n g) := by
  rw [rd_tensor]
  apply localized_rd _ ((edge_inj h).prodMap Function.injective_id)
  intro i j e
  exact off_seam_relative r n _ _ g.inv_mul d hg' hg _ _
    (e.imp (fun hi => (outside_edge h _ hi).1) (fun hj => (outside_edge h _ hj).2))

end

lemma localized_one {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ) :
    Localized (1 : Matrix X X ℂ) M := by simp [Localized, bulk]

variable {X : Reg ι} {g : ∀ i, PolyGate (X i)} {r B : ℝ}

lemma Valid.boundedSurj_relative (h : Valid w X r g B) (n : ι → ℕ) [∀ i, NeZero (n i)] :
    BoundedSurj w ((rack n).prod X) ((rack n).prod X)
      (fun i => relative r (n i) (g i)) (B+B) :=
  (h.boundedSurj_wind n).trans (h.inv.boundedSurj_loop n)

/-- The small degree hypothesis. -/
def Thin (w : ThermalScale ι) (X : Reg ι) (g : ∀ i, PolyGate (X i))
    (n : ι → ℕ) (a : ℝ) : Prop :=
  ∀ᶠ i in w.U, ∀ x y,
    ((g i).val x y).natDegree ≤ a * (n i : ℝ) ∧
    (((g i)⁻¹).val x y).natDegree ≤ a * (n i : ℝ)

/-- Localization to a seam of relative size twice the degree fraction. -/
lemma seam {n : ι → ℕ} [∀ i, NeZero (n i)] {a : ℝ}
    (h : Thin w X g n a) (ha : 0 < a) (ha' : 2*a ≤ 1)
    (hn : Tendsto n w.U atTop) (r : ℝ) :
    ∃ (J : Reg ι) (p : Mats J.toFrame (rack n)),
      Tendsto (fun i => J.dim i / (rack n).dim i) w.U (𝓝 (2*a)) ∧
      (∀ i, p i * (p i)ᴴ = 1) ∧
      (∀ i, Localized (p i ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (relative r (n i) (g i))) := by
  let d i := ⌊a * (n i : ℝ)⌋₊
  have hd (i) : 2*d i ≤ n i := by
    have hd : (d i : ℝ) ≤ a * (n i : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show 2*(d i : ℝ) ≤ n i by
      linarith only [hd, mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (n i))])
  let good (i) := 0 < d i ∧
    (∀ x y, ((g i).val x y).natDegree ≤ d i) ∧
    (∀ x y, (((g i)⁻¹).val x y).natDegree ≤ d i)
  have hn' : Tendsto (fun i => (n i : ℝ)) w.U atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hgood : ∀ᶠ i in w.U, good i := by
    filter_upwards [h, (hn'.const_mul_atTop ha).eventually (eventually_ge_atTop 1)] with i hi h1
    exact ⟨Nat.floor_pos.mpr h1, fun x y => Nat.le_floor (hi x y).1,
      fun x y => Nat.le_floor (hi x y).2⟩
  have main (i) : ∃ m : ℕ, ∃ p : Matrix (Fin m) (Fin (n i)) ℂ,
      NeZero m ∧ (good i → m = 2*d i) ∧ p * pᴴ = 1 ∧
      Localized (p ⊗ₖ (1 : Matrix (X i) (X i) ℂ)) (relative r (n i) (g i)) := by
    by_cases hi : good i
    · exact ⟨_, rd (edge (hd i)), ⟨(Nat.mul_pos (by decide) hi.1).ne'⟩, fun _ => rfl,
        rd_epi _ (edge_inj (hd i)), localized_relative _ _ (g i) hi.2.1 hi.2.2⟩
    · refine ⟨n i, 1, inferInstance, fun h => (hi h).elim, by simp, ?_⟩
      rw [one_kronecker_one]
      exact localized_one _
  choose m p hm hq hpp hp using main
  refine ⟨rack m, p, ?_, hpp, hp⟩
  apply (((tendsto_nat_floor_mul_div_atTop ha.le).comp hn').const_mul (2 : ℝ)).congr'
  filter_upwards [hgood] with i hi
  rw [rack_dim, rack_dim, hq i hi, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Calibration
section

/-!
# Extra equipment

For our main application of thermal calibration we will need various
extra properties and structures on all the engines. Bundle them here
for convenience.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem

open CAT Presentation Leakage

variable {ι : Type} {w : ThermalScale ι}

class Kit (E : ThermalSystem w) where
  [buffered : Buffered E]
  [gauge : Disk.Gauge E]
  [tightFix : TightFix E]
  unitCtrl : E.UnitCtrl
  dialLaw : MatrixIso.DiagonalLaw E
  flame : E.TwoTempBound peak
  pal : RowMaps E.cold
  tailed : pal.Tailed tailNorm

instance fieldsch19645p1 : OAI.schProjectionType (@Kit.buffered) := @Kit.buffered
instance fieldsch19645p2 : OAI.schProjectionType (@Kit.gauge) := @Kit.gauge
instance fieldsch19645p3 : OAI.schProjectionType (@Kit.tightFix) := @Kit.tightFix

variable (E : ThermalSystem w)

lemma hasHol_of_gauge [Disk.Gauge E] : HasHol E where
  major f hf g hg x y c h := by
    refine Disk.Gauge.major f hf g ?_ x y c h
    rintro z (rfl|hz)
    · exact hg _ fun i => by simp
    · exact hg _ fun i => (hz i).le

variable [E.Kit]

instance Kit.hasHol : HasHol E := hasHol_of_gauge E

abbrev pal : RowMaps E.cold := Kit.pal

lemma tailed : E.pal.Tailed tailNorm := Kit.tailed

lemma unitCtrl : E.UnitCtrl := Kit.unitCtrl

lemma dialLaw : MatrixIso.DiagonalLaw E := Kit.dialLaw

lemma flame : E.TwoTempBound peak := Kit.flame

end OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.TraceMaps
section

/-! # Arithmetic operations on traces (§K5)

This file enforces bounds on prescribed traces (`Funded`) and separately
tracks their semantics in a single cloud (`Decode`). The two predicates
will be coupled after packet selection.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Matrix Filter

variable {X Y : ℕ → Frame ℕ}

abbrev Dim := ℕ → ℕ → ℝ

abbrev Program (X : ℕ → Frame ℕ) := ∀ n b, Trace (X n b)

/-- Funded program with nominal dimension D. Its actual validity
dimension is a constant multiple of nominal. -/
def Funded (p : Plan) (D : Dim) {X : ℕ → Frame ℕ} (r : Program X) : Prop :=
  ∃ (C : ℝ) (N : ℕ) (e c : Dim), 1 ≤ C ∧ p.Budget e ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      (r n b).OK (p.μ n) N (C * D n b) (e n b) (c n b)

namespace Funded

variable {p : Plan} {D : Dim} {r : Program X} {s : Program Y}

lemma leaf (X : ℕ → Frame ℕ) (t : ∀ n b, RowTest (X n b))
    (hr : p.Budget (fun n b => (t n b).g.portLayout.rad))
    (hn : p.Bounded (fun n b => (t n b).g.portLayout.sites.card))
    {c : Dim} (hc : p.Cheap c)
    (hs : ∀ n b, (t n b).g.portLayout.net.At 0 (t n b).score)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, HeightBound (p.μ n) (c n b) (t n b).g.mat)
    (hd : ∀ n b, ↑(Fintype.card (t n b).g.portLayout.port) ≤ D n b) :
    Funded p D (X := X) (fun n b => .leaf (t n b)) := by
  obtain ⟨M,hM⟩ := hn
  obtain ⟨N,hN⟩ := exists_nat_ge M
  refine ⟨1,N,_,_,le_rfl,hr,hc,?_⟩
  filter_upwards [h,hM] with n hn hM
  filter_upwards [hn,hM] with b hb hm
  rw [one_mul]
  exact Trace.ok_leaf
    (((t n b).valid_port (hs n b) hb).mono (hd ..) le_rfl le_rfl)
    (Nat.cast_le.mp (hm.trans hN))

lemma fiber {r : Program (fun n => (X n).sum (Y n))} (hr : Funded p D r) :
    Funded p D (X := Y) (fun n b => (r n b).fiber) :=
  let ⟨_,_,_,_,ha,he,hc,h⟩ := hr
  ⟨_,_,_,_,ha,he,hc,h.mono fun _ hn => hn.mono fun _ hb => hb.fiber⟩

lemma push (hr : Funded p D r) (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Surj (M n b)) (hf : ∀ n b, CanPush (M n b)) :
    Funded p D (X := Y) (fun n b => (r n b).push _ (hm n b)) :=
  let ⟨_,_,_,_,ha,he,hc,h⟩ := hr
  ⟨_,_,_,_,ha,he,(Plan.Cheap.const (1+3)).add hc,
    h.mono fun n hn => hn.mono fun b hb =>
      hb.push (hm n b) (hf n b).fixed ((hf n b).cash _)⟩

lemma sum (hr : Funded p D r) (hs : Funded p D s) :
    Funded p D (X := fun n => (X n).sum (Y n)) (fun n b => (r n b).sum (s n b)) := by
  obtain ⟨A,N,e,c,hA,he,hc,hr⟩ := hr
  obtain ⟨B,M,f,v,hB,hf,hv,hs⟩ := hs
  refine ⟨RowTest.overhead (max N M) * max A B,2*max N M,_,_,
    one_le_mul_of_one_le_of_one_le (one_le_two.trans (RowTest.overhead_two _))
      (le_max_of_le_left hA),
    (he.add hf).const_mul (by norm_num : (0:ℝ) ≤ 5),
    (Plan.Cheap.const 1).add ((hc.add hv).add (hc.add hv)),?_⟩
  filter_upwards [hr,hs] with n hr hs
  filter_upwards [hr,hs] with b hr hs

  have hD : 0 ≤ D n b := nonneg_of_mul_nonneg_right
    (zero_le_one.trans hr.valid.one) (zero_lt_one.trans_le hA)
  rw [mul_assoc]
  exact Trace.OK.sum
    (hr.mono (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_left ..) hD)
      (le_add_of_nonneg_right hs.valid.e0) (le_add_of_nonneg_right hs.valid.c0))
    (hs.mono (le_max_right ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hD)
      (le_add_of_nonneg_left hr.valid.e0) (le_add_of_nonneg_left hr.valid.c0))

end Funded

section Semantics

variable {W : Env ℕ} {d e : Bulk ℕ} {X Y : Frame ℕ}

def Decode (σ : ℕ → Places.Arch) (r : ∀ b, Trace (X b)) (x : Lat W d X) : Prop :=
  ∃ p : Rep W d X, p.lat = x ∧ ∀ b, p.pp b = (r b).eval (σ b)

namespace Decode

variable [Sound] {σ : ℕ → Places.Arch} {r : ∀ b, Trace (X b)} {s : ∀ b, Trace (Y b)}
  {x : Lat W d X} {y : Lat W d Y}

lemma vol (h : Decode σ r x) :
    ShiftedLattice.vol x = OAI.Analysis.trim W.U (fun b => ((r b).eval (σ b)).total (W.bell b) / d b) := by
  obtain ⟨p,rfl,hp⟩ := h
  simp only [Rep.vol_lat, Rep.vol, hp]

lemma rescale (h : Decode σ r x) (hf : W.Fits d e) :
    Decode σ r (x.rescale hf) := by
  obtain ⟨p,rfl,hp⟩ := h
  exact ⟨p.rescale hf, p.rescale_lat _, hp⟩

lemma push (h : Decode σ r x) (M : Mats Y X) (hm : ∀ b, Surj (M b))
    (hf : ∀ b, CanPush (M b)) :
    Decode σ (fun b => (r b).push _ (hm b)) (x.push Y M hm) := by
  obtain ⟨p,rfl,hp⟩ := h
  refine ⟨p.push Y M hm, p.push_lat .., fun b => ?_⟩
  rw [Rep.push_pp, hp, Trace.eval_push _ _ (hf b).fixed]

lemma sum (h : Decode σ r x) (k : Decode σ s y) :
    Decode σ (fun b => (r b).sum (s b)) (x.sum y) := by
  obtain ⟨p,rfl,hp⟩ := h
  obtain ⟨q,rfl,hq⟩ := k
  refine ⟨p.sum q, p.sum_lat _, fun b => ?_⟩
  rw [Rep.sum_pp, hp,hq, Trace.eval_sum]

end Decode

end Semantics

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Realization
section

/-!
# Realization of matrix actions by transmission

An assembly node for exploiting holomorphic gates on the classical
ancient arena. GradedScaling the ThermalSystem module, four additional properties
of that engine (bit bound with constant C, unitary control on
temperature intervals, diagonal drift law, Gauge), a replication
pattern, and the embeddings of the arena states into a suitable
ultralimit (transmission).

Returns a MatrixAction at the replication parameter k with constant C.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open Presentation

class Realization : Prop where
  actionFamily {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w} {C : ℝ}
    {B : Broadcast} {A : StateSpace} :
    w.temp = w.eps → E.TwoTempBound C → E.UnitCtrl → MatrixIso.DiagonalLaw E → Disk.Gauge E →
    Transmission E P B A → Nonempty (MatrixAction A P.k C)

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Arrays
section

/-! # Array indices for mode tests (§K5)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation

variable [Sound] {p : Plan}

/-- A family of points on a given rack over the selected foam. -/
abbrev On (f : SelectedScales p) (X : Rack) :=
  ∀ i s, Cell (f.env i s) (X.post p (f.n i))

/-- Adjoin modes. -/
abbrev Modes (X : Rack) (width : ℕ → ℕ → ℕ) [∀ n b, NeZero (width n b)] :
    Rack := fun n => (Window.rack (width n)).prod (X n)

abbrev full (P : ℕ → ℕ) (m : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ := fun n b => P n * m n b

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Volume
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Filter

variable {p : Plan}

/-- Points in different clouds, with bulk and output register
at prescribed coordinates. -/
abbrev Wave (f : SelectedScales p) (d : ℕ → Bulk ℕ) (X : ℕ → Frame ℕ) :=
  ∀ i s, Lat (f.env i s) (d (f.n i)) (X (f.n i))

def Reads (f : SelectedScales p) (D : Dim) (d : ℕ → Bulk ℕ) (X : ℕ → Frame ℕ)
    (x : Wave f d X) : Prop :=
  ∃ r : Program X, Funded p D r ∧
    ∀ᶠ i in f.V, ∀ s, Decode (f.σ i s) (r (f.n i)) (x i s)

structure Signal (f : SelectedScales p) (D : Dim) (d : ℕ → Bulk ℕ) : Prop where
  matched : Matched f
  fits : p.Fits D
  ratio : ∀ᶠ n in p.U, ∀ᶠ b in cloud, D n b ≤ 2 * p.h n ^ 3 * d n b

variable {f : SelectedScales p} {D : Dim} {d d' : ℕ → Bulk ℕ} {X Y : ℕ → Frame ℕ}

private lemma row (hf : Signal f D d)
    (A : ℕ → ℕ → Type) [∀ n b, Fintype (A n b)]
    (R : ∀ n b, RowTest (A n b))
    {C : ℝ} (hC : 1 ≤ C) {e c : Dim} (he : p.Budget e) (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      (R n b).Valid (p.μ n) (C * D n b) (e n b) (c n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s s', ∀ᶠ b in cloud,
      |((R (f.n i) b).eval (f.σ i s b)).total ((f.env i s).bell b) -
        ((R (f.n i) b).eval (f.σ i s' b)).total ((f.env i s').bell b)|
        ≤ ε * d (f.n i) b := by
  filter_upwards [
    hf.matched A R _ _ _ ((Plan.Fits.const C).mul hf.fits) he hc h,
    f.eventually hf.ratio, f.h_grows.eventually (eventually_ge_atTop (2*C/ε))]
    with i g r large s s'
  filter_upwards [g s s',r] with b gg rr
  refine gg.trans ((div_le_iff₀ (pow_pos (p.h_pos _) _)).mpr ?_)
  apply (mul_le_mul_of_nonneg_left rr (zero_le_one.trans hC)).trans
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp large)
    (mul_nonneg (pow_pos (p.h_pos (f.n i)) 3).le ((d (f.n i)).pos b).le)
  linarith only [l]

namespace Reads

variable {x x' : Wave f d X} {y : Wave f d Y}

lemma congr (hx : Reads f D d X x) (h : ∀ᶠ i in f.V, ∀ s, x i s = x' i s) :
    Reads f D d X x' := by
  obtain ⟨r,hr,m⟩ := hx
  refine ⟨r,hr,?_⟩
  filter_upwards [m,h] with i k eq s
  rw [←eq s]
  exact k s

variable [Sound]

lemma vol (hx : Reads f D d X x) (hf : Signal f D d)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ s s',
      |(ShiftedLattice.vol (x i s) : RealGerm cloud) - ShiftedLattice.vol (x i s')| ≤ algebraMap ℝ _ ε := by
  obtain ⟨r,⟨_,_,_,_,hC,he,hc,h⟩,k⟩ := hx
  have a := row hf _ (fun n b => (r n b).rows) hC he hc
    (h.mono fun _ hn => hn.mono fun _ hb => hb.valid) (half_pos hε)
  have c := row hf _ (fun n b => (r n b).cond) hC he hc
    (h.mono fun _ hn => hn.mono fun _ hb => hb.cond) (half_pos hε)
  filter_upwards [k,a,c] with i m ai ci s s'
  rw [(m s).vol,(m s').vol, ←trim_sub, ←trim_abs, ←trim_const]
  refine trim_mono ?_
  filter_upwards [ai s s', ci s s'] with b pa pc
  rw [←sub_div, abs_div, abs_of_pos ((d _).pos _), div_le_iff₀ ((d _).pos _)]

  have hh {x y z w d : ℝ} (u : |x-z| ≤ ε/2*d) (v : |y-w| ≤ ε/2*d) :
      |(x-y)-(z-w)| ≤ ε*d := by
    rw [show (x-y)-(z-w) = (x-z)-(y-w) by ring]
    exact (abs_sub _ _).trans ((add_le_add u v).trans_eq (by ring))
  exact hh pa pc

lemma rescale (hx : Reads f D d X x)
    (hf : ∀ i s, (f.env i s).Fits (d (f.n i)) (d' (f.n i))) :
    Reads f D d' X (fun i s => (x i s).rescale (hf i s)) :=
  let ⟨r,hr,h⟩ := hx
  ⟨r,hr,h.mono fun _ k s => (k s).rescale _⟩

lemma push (hx : Reads f D d X x) (Y : ℕ → Frame ℕ)
    (M : ∀ n, Mats (Y n) (X n))
    (hm : ∀ n b, Surj (M n b)) (hf : ∀ n b, CanPush (M n b)) :
    Reads f D d Y (fun i s => (x i s).push _ (M _) (hm _)) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr.push M hm hf, h.mono fun _ k s => (k s).push _ _ (hf _)⟩

lemma sum (hx : Reads f D d X x) (hy : Reads f D d Y y) :
    Reads f D d (fun n => (X n).sum (Y n)) (fun i s => (x i s).sum (y i s)) :=
  let ⟨_,hr,h⟩ := hx
  let ⟨_,hs,k⟩ := hy
  ⟨_, hr.sum hs, (h.and k).mono fun _ a s => (a.1 s).sum (a.2 s)⟩

lemma sup (hx : Reads f D d X x) (hy : Reads f D d X x') :
    Reads f D d X (fun i s => x i s ⊔ x' i s) :=
  (hx.sum hy).push X _ (fun _ _ => Surj.codiag 1) (fun _ _ => CanPush.codiag _)

end Reads

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Winding.Parameters
section

/-!
# Readings and parameters for the center recovery estimate

`turn` and `wound`: ordinary (phase) and nilpotent reading of a gate
over a cell. `orbit` uses the cyclic shift in place of nilpotent.
These are total functions, arbitrary if the matrix cannot be used;
see Spec for use on `Valid` inputs.

`WidthOK`: elementary parameter conditions ensuring adequate guard for
discarding the upper spill, on most windows; and enough (but not too
many) samples.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Winding

open Window Presentation Filter Topology

variable {ι : Type}

abbrev length (P : ℕ) (m : ι → ℕ) (i : ι) : ℕ := P * m i

/-- Width conditions for center recovery. `u` and `v` are negative logarithms
of two radii. `ε` is the error unit; `L` a strip bound. `P` windows, each of
width `m`. Also require positive widths (NeZero). -/
structure WidthOK (w : ThermalScale ι) (P : ℕ) (m : ι → ℕ) (u v L ε : ℝ) : Prop where
  u_pos : 0 < u
  uv : u ≤ v
  one_L : 1 ≤ L
  pos : 0 < ε
  small : ε ≤ 1
  short : ∀ᶠ i in w.U, w.temp i * m i * v ≤ ε^2/L
  long : ∀ᶠ i in w.U, 1000 * L^3/ε^2 ≤ w.temp i * length P m i * u

variable {w : ThermalScale ι} {P : ℕ} {m : ι → ℕ} {u v L ε : ℝ}

/-- Windows with adequate spill guard. -/
def Good (L ε : ℝ) (p : Fin P) : Prop :=
  ε^2 * P ≤ 200 * L^2 * (P - (p.val : ℝ))

namespace WidthOK

variable (h : WidthOK w P m u v L ε)
include h

lemma L_pos : 0 < L := one_pos.trans_le h.one_L
lemma v_pos : 0 < v := h.u_pos.trans_le h.uv
lemma fee_pos : 0 < ε^2/L := div_pos (sq_pos_of_pos h.pos) h.L_pos
lemma fee_le : ε^2/L ≤ ε :=
  (div_le_iff₀ h.L_pos).mpr (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (h.small.trans h.one_L) h.pos.le)

lemma length_tendsto : Tendsto (length P m) w.U atTop := by
  have ht : Tendsto w.temp w.U (𝓝 0) :=
    squeeze_zero (fun i => (w.temp_pos i).le) w.temp_le w.eps_lim
  apply tendsto_atTop.2
  intro n
  have ht' : Tendsto (fun i => w.temp i * n * u) w.U (𝓝 0) := by
    simpa using (ht.mul_const (n : ℝ)).mul_const u
  have hb : 0 < 1000 * L^3/ε^2 :=
    div_pos (mul_pos (by norm_num) (pow_pos h.L_pos _)) (sq_pos_of_pos h.pos)
  filter_upwards [h.long, ht'.eventually (ge_mem_nhds hb)] with i hi hn
  exact_mod_cast le_of_mul_le_mul_left
    (le_of_mul_le_mul_right (hn.trans hi) h.u_pos) (w.temp_pos i)

lemma mild_belt [NeZero P] [∀ i, NeZero (m i)] (heat : w.temp = w.eps) :
    w.pace.Mild (fun i => Real.log ((belt P m).dim i)) := by
  apply Pace.mild_log_of_poly (r := 1) (C := P * (ε^2/L/v)) zero_le_one
  filter_upwards [h.short] with i hi
  refine ⟨(belt P m).dim_pos i, ?_⟩
  rw [Real.rpow_neg (w.eps_pos i).le, Real.rpow_one, mul_assoc, ← div_eq_mul_inv]
  have q : (m i : ℝ) ≤ ε^2/L/v/w.eps i :=
    (le_div_iff₀' (w.eps_pos i)).mpr ((le_div_iff₀ h.v_pos).mpr (by rwa [← heat]))
  rw [rack_dim (length P m), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left q (by positivity)

private lemma guard_calc {n d t : ℝ}
    (gp : ε^2 * n ≤ 200 * L^2 * d)
    (hl : 1000 * L^3/ε^2 ≤ t * n)
    (ht : 0 ≤ t) :
    5*L ≤ t*d := by
  have q := mul_pos (show (0:ℝ) < 200 by norm_num) (sq_pos_of_pos h.L_pos)
  apply le_of_mul_le_mul_left _ q
  calc
    _ = 1000 * L^3 := by ring
    _ ≤ t * n * ε^2 := (div_le_iff₀ (sq_pos_of_pos h.pos)).mp hl
    _ = t * (ε^2 * n) := by ring
    _ ≤ t * _ := mul_le_mul_of_nonneg_left gp ht
    _ = _ := by ring

lemma guard {p : Fin P} (gp : Good L ε p) {v' : ℝ} (hv : u ≤ v') :
    ∀ᶠ i in w.U, 4*L ≤ w.temp i * ((P - (p.val:ℝ) - 1) * m i * v') := by
  filter_upwards [h.short, h.long] with i hi hi'
  have gt := h.guard_calc (t := w.temp i * m i * u) gp (by
    convert hi' using 1
    unfold length
    push_cast
    ring) (mul_nonneg (mul_nonneg (w.temp_pos i).le (by positivity)) h.u_pos.le)
  have nn : 0 ≤ P - (p.val:ℝ) - 1 :=
    sub_nonneg.mpr (le_sub_iff_add_le'.mpr (by exact_mod_cast p.isLt))
  have jt : w.temp i * m i * u ≤ L :=
    (mul_le_mul_of_nonneg_left h.uv (mul_nonneg (w.temp_pos i).le (by positivity))).trans
      (hi.trans (h.fee_le.trans (h.small.trans h.one_L)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (mul_nonneg nn (Nat.cast_nonneg (m i)))) (w.temp_pos i).le)
  linear_combination gt + jt

omit h in
open Classical in
lemma bad_card :
    200 * L^2 * (({p : Fin P | ¬Good L ε p} : Finset _).card : ℝ) ≤ ε^2 * P := by
  let s : Finset (Fin P) := {p : Fin P | ¬Good L ε p}
  change 200 * L^2 * (s.card : ℝ) ≤ ε^2 * P
  rcases s.eq_empty_or_nonempty with h0 | hs
  · rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity
  let p := s.min' hs
  have ne := (Finset.mem_filter.mp (s.min'_mem hs)).2
  apply le_trans _ (not_le.mp ne).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_sub p.isLt.le, ← Fin.card_Ici]
  exact Nat.cast_le.mpr <| Finset.card_le_card fun _ hp =>
    Finset.mem_Ici.mpr (Finset.min'_le _ _ hp)

/-- A deficit costing at most 10 L per window, and nonpositive on
good windows, costs at most ε²/L per window on average. -/
lemma deficit_sum (d : Fin P → ℝ) (b : ∀ p, d p ≤ 10*L)
    (k : ∀ p, Good L ε p → d p ≤ 0) :
    ∑ p, d p ≤ P * (ε^2/L) := by
  classical
  have q : (∑ p, d p) ≤ ∑ p : Fin P, if ¬Good L ε p then 10*L else 0 := by
    apply Finset.sum_le_sum
    intro p _
    split
    · exact b p
    · exact k p (not_not.mp ‹_›)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at q
  apply q.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ h.L_pos).mpr
  have t := bad_card (P := P) (L := L) (ε := ε)
  have nn : 0 ≤ (ε^2 * P) := by positivity
  linear_combination t/20 + nn*19/20

end WidthOK

open ShiftedLattice Circuit Pairing

variable {W : Env ι} {X Y : ThermalReg W.thermalScale} [Sound]

/-- Cell push when it exists (else arbitrary). -/
def takeImage (Y : ThermalReg W.thermalScale) (x : Cell W X) (M : Mats Y.toFrame X) : Cell W Y :=
  Classical.epsilon fun y => Pushes x y M

/-- Read at the given phase. -/
def turn (r : ℝ) (θ : ι → Circle) (g : ∀ i, PolyGate (X i))
    (x : Cell W X) : Cell W X :=
  takeImage X x fun i => (Pairing.eval (r * (θ i : ℂ)) (g i)).val

variable [HasCellAction]

/-- Modes register. -/
abbrev modes (W : Env ι) (n : ι → ℕ) [∀ i, NeZero (n i)] : ThermalReg W.thermalScale :=
  (rack n).post W

/-- Repeat over the modes. -/
abbrev motif (n : ι → ℕ) [∀ i, NeZero (n i)] (x : Cell W X) :
    Cell W ((GateSystem.pair (modes W n) X)) :=
  (Wiring.pack (cellO W (modes W n)) x)

variable (n : ι → ℕ) [∀ i, NeZero (n i)]

lemma vol_motif (x : Cell W X) : vol (motif n x) = vol x := by
  rw [motif, LatticeAction.vol_pack, vol_cellO, zero_add]

/-- Adjoin a spectator on the right. -/
abbrev adjoin {A : ThermalReg W.thermalScale} (z : Cell W ((GateSystem.pair A X))) (b : Cell W Y) :
    Cell W ((GateSystem.pair A (GateSystem.pair X Y))) :=
  run assocG ((Wiring.pack z b))

lemma adjoin_motif (x : Cell W X) (b : Cell W Y) :
    adjoin (motif n x) b = motif n ((Wiring.pack x b)) :=
  run_assoc ..

lemma dist_adjoin {A : ThermalReg W.thermalScale} (x y : Cell W ((GateSystem.pair A X))) (b : Cell W Y) :
    dist (adjoin x b) (adjoin y b) = dist x y := by simp [adjoin]

/-- Nilpotent reading. -/
def wound (r : ℝ) (n : ι → ℕ) [∀ i, NeZero (n i)]
    (g : ∀ i, PolyGate (X i)) (x : Cell W X) : Cell W ((GateSystem.pair (modes W n) X)) :=
  takeImage _ (motif n x) fun i => wind r (n i) (g i).val

/-- Cyclic reading. -/
def orbit (r : ℝ) (n : ι → ℕ) [∀ i, NeZero (n i)]
    (g : ∀ i, PolyGate (X i)) (x : Cell W X) : Cell W ((GateSystem.pair (modes W n) X)) :=
  takeImage _ (motif n x) fun i => loop r (n i) (g i).val

/-- Inputs to a reading. No bounds yet. Same term, states, gates and
radius will be used in all three readings. -/
structure ModeSeries (W : Env ι) [Sound] (X : ThermalReg W.thermalScale) where
  α : Type*
  r : ℝ
  x : α → Cell W X
  g : α → ∀ i, PolyGate (X i)
  term : Term α

namespace ModeSeries

variable (S : ModeSeries W X)

/-- Circle reading. -/
abbrev point (θ : ι → Circle) : Cell W X :=
  S.term.read fun i => turn S.r θ (S.g i) (S.x i)

/-- Nilpotent reading. -/
abbrev nil (S : ModeSeries W X) (n : ι → ℕ) [∀ i, NeZero (n i)] : Cell W ((GateSystem.pair (modes W n) X)) :=
  S.term.read fun i => wound S.r n (S.g i) (S.x i)

/-- Cyclic reading. -/
abbrev cyclic (S : ModeSeries W X) (n : ι → ℕ) [∀ i, NeZero (n i)] : Cell W ((GateSystem.pair (modes W n) X)) :=
  S.term.read fun i => orbit S.r n (S.g i) (S.x i)

/-- Bound conditions on the reading.

* Uniform cost bound B on the phase gates and inverses; state distances
  bounded by B.
* Fractional degree at most a.
* Error budget ε covers these times the term size. -/
structure Tuned (n : ι → ℕ) (ε B a : ℝ) : Prop where
  one_B : 1 ≤ B
  a_pos : 0 < a
  budget : a * S.term.size * B^2 ≤ ε^2/16
  bounded : ∀ i ∈ S.term.support, dist (S.x i) (cellO W X) ≤ B
  valid : ∀ i ∈ S.term.support, Valid W.thermalScale X S.r (S.g i) B
  thin : ∀ i ∈ S.term.support, Thin W.thermalScale X (S.g i) n a

end ModeSeries
end OAI.NumberTheory.Transcendence.Schanuel.Winding

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Distances
section

/-! # From volume to distance (§K5)

A *tuned* family of points is readable even with arbitrary shifts
(after a prescribed change of rows). Volumes agree to o(1) because
the row determinant correction is common. Thus calls between tuned
families agree to o(1) (a call is a volume difference). Finally in
fixed strips, tail-square differences compare by mean value, and
the distances also agree.

For distance comparison the change-of-rows needn't even preserve Cell.
Extreme condition numbers, for example coming from the output mode
weights, are not an issue.

-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Filter ShiftedLattice Topology

variable [Sound] {p : Plan}

/-- A prescribed row change. -/
structure DistanceTest (X : Rack) where
  mat (n : ℕ) : Mats (X n).toFrame (X n)
  surj (n b) : Surj (mat n b)

/-- Pushing the shifted lattices through the given dial yields a
readable wave. -/
def Tuned (f : SelectedScales p) (D : Dim) (X : Rack) (m : DistanceTest X) (x : On f X) : Prop :=
  ∀ t : ℝ, Reads f D (fun n => (X n).bulk) (fun n => X n)
    (fun i s => (shift (x i s).val t).push (X _) _ (m.surj _))

namespace Tuned

variable {f : SelectedScales p} {D : Dim} {X : Rack} {m : DistanceTest X} {x y : On f X}

theorem congr (h : Tuned f D X m x) (e : ∀ᶠ i in f.V, ∀ s, x i s = y i s) :
    Tuned f D X m y :=
  fun t => (h t).congr (e.mono fun _ hi s => by rw [hi s])

theorem raised (h : Tuned f D X m x) (a : ℝ) :
    Tuned f D X m (fun i s => shift (x i s) a) :=
  fun t => (h (a+t)).congr (.of_forall fun i s => by rw [←shift_shift]; rfl)

theorem sup (h : Tuned f D X m x) (k : Tuned f D X m y) :
    Tuned f D X m (fun i s => x i s ⊔ y i s) := by
  intro t
  apply ((h t).sup (k t)).congr
  refine .of_forall fun i s => eq_of_forall_ge_iff fun _ => ?_
  rw [sup_le_iff, Lat.push_le, Lat.push_le, Lat.push_le, ← Lat.sup_arrow, ← shift_sup]
  rfl

theorem volume (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (s s' : p.P) :
    Tendsto (fun i => vol (x i s) - vol (x i s')) f.V (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(h 0).vol hf (half_pos hε)] with i hi
  specialize hi s s'
  rw [shift_zero, shift_zero, Lat.vol_gl, Lat.vol_gl] at hi

  rw [add_sub_add_right_eq_sub, ← Cell.liftH_vol, ← Cell.liftH_vol, liftH_ht,
    liftH_ht, ← map_sub] at hi
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [abs_le]
  have hh : StrictMono (algebraMap ℝ (RealGerm cloud)) := algebraMap_strictMono _
  refine ⟨hh.le_iff_le.mp ?_, hh.le_iff_le.mp (abs_le.mp hi).2⟩
  rw [map_neg]
  exact (abs_le.mp hi).1

theorem calls (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    (s s' : p.P) (t : ℝ) :
    Tendsto (fun i => call (x i s) (y i s) t - call (x i s') (y i s') t)
      f.V (𝓝 0) := by
  have q := ((k.sup (h.raised t)).volume hf s s').sub ((h.raised t).volume hf s s')
  rw [sub_self] at q
  exact q.congr fun i => sub_sub_sub_comm ..

theorem calls_at (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    (s s' : p.P)
    (t : f.I → ℝ) (M : ℝ) (ht : ∀ᶠ i in f.V, t i ∈ Set.Icc 0 M) :
    Tendsto (fun i => call (x i s) (y i s) (t i) - call (x i s') (y i s') (t i))
      f.V (𝓝 0) := by
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (f.V.map t) ht
  change Tendsto t f.V (𝓝 c) at hc
  apply (calls hf h k s s' c).congr_dist
  have r := (tendsto_iff_dist_tendsto_zero.mp hc).const_mul 2
  rw [mul_zero] at r
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) r
  rw [dist_comm, two_mul]
  apply (dist_sub_sub_le ..).trans
  exact add_le_add
    (by simpa using (lipschitz_call (x i s) (y i s)).dist_le_mul (t i) c)
    (by simpa using (lipschitz_call (x i s') (y i s')).dist_le_mul (t i) c)

theorem tails (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    {M : ℝ} (hM : 0 < M) (hs : ∀ᶠ i in f.V, ∀ s, Strip (x i s) (y i s) M)
    (s s' : p.P) :
    Tendsto (fun i => tail (x i s) (y i s) 0 ^ 2 - tail (x i s') (y i s') 0 ^ 2)
      f.V (𝓝 0) := by
  let A i t := tail (x i s) (y i s) t ^ 2 - tail (x i s') (y i s') t ^ 2
  let B i t := call (x i s) (y i s) t - call (x i s') (y i s') t
  have der i t : HasDerivAt (A i) (-2 * B i t) t := by
    unfold B
    rw [mul_sub,neg_mul,neg_mul]
    exact (tail_sq_hasDerivAt ..).sub (tail_sq_hasDerivAt ..)
  choose t ht he using fun i =>
    exists_hasDerivAt_eq_slope (A i) (fun t => -2 * B i t) hM
      (fun z _ => (der i z).continuousAt.continuousWithinAt)
      (fun z _ => der i z)

  have q : Tendsto (fun i => 2 * M * B i (t i)) f.V (𝓝 (2 * M * 0)) :=
    (calls_at hf h k s s' t M (.of_forall fun i => Set.Ioo_subset_Icc_self (ht i))).const_mul _
  rw [mul_zero] at q
  apply q.congr'
  filter_upwards [hs] with i hi
  have van (r) : tail (x i r) (y i r) M = 0 := by
    simpa only [tail_shift_left,zero_add] using tail_zero_of_le (hi r).2
  have ha : A i M = 0 := by simp [A,van]
  specialize he i
  rw [ha, sub_zero, eq_div_iff hM.ne'] at he
  change 2 * M * B i (t i) = A i 0
  linarith only [he]

theorem distance (hf : Signal f D (fun n => (X n).bulk))
    (h : Tuned f D X m x) (k : Tuned f D X m y)
    {M : ℝ} (hs : ∀ᶠ i in f.V, ∀ s, Strip (x i s) (y i s) M)
    (s s' : p.P) :
    Tendsto (fun i => dist (x i s) (y i s) - dist (x i s') (y i s'))
      f.V (𝓝 0) := by
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hh := hs.mono fun _ hi s => (hi s).mono (le_max_left M 1)

  have q := (tails hf h k hm hh s s').add
    (tails hf k h hm (hh.mono fun _ hi s => (hi s).symm) s s')
  rw [add_zero] at q
  have q' : Tendsto (fun i => dist (x i s) (y i s) ^ 2 - dist (x i s') (y i s') ^ 2)
      f.V (𝓝 0) :=
    q.congr fun i => by rw [dist_sq_tail, dist_sq_tail]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have lim := q'.abs.sqrt
  rw [abs_zero,Real.sqrt_zero] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) lim
  have cut {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ‖a-b‖ ≤ √|a^2-b^2| := by
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha hb), sq]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith))
      (abs_nonneg _)
  exact cut dist_nonneg dist_nonneg

end Tuned

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.PlaceSystem
section

/-!
# Stabilized disk interpolation (assembly specification)

For Schanuel's conjecture.

Assert that on stabilized states in any hot cloud (`AtHeat`) we have:

* W interpolation (`WSpace` and `DiskSpace`);
* monoidal compatibility (`PreservesInterpolation`);
* order compatibility (`WOrder`);
* gauge inequality (`Gauge`);
* disk supports by holomorphic outputs (`HasPads`).

`HasSystem` below, the existence proposition, is an assembly node. Import this

    [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem] [AtHeat W]

to get the structure and properties as instances.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Presentation Circuit CAT ShiftedLattice
open Filter Topology Metric

variable {ι : Type}

/-- We construct disk interpolation for envs where temperature is the
vanishing scale. -/
class AtHeat (W : Env ι) : Prop where
  temp_eq : W.t = W.eps

section
variable [Sound] [HasCellAction] [Stabilize.{1,1}]

/-- Support property for a W disk `g` bounded by shifts ±`L` of `d`.
Given any positive tolerance, get a pad `S` on a register with a spectator.

1. Pad is bounded by shifts ±`2L` of a fixed cell.
2. At center it approximates volume from below.
3. On the interior, the squared-distance error is controlled by volume
   defect times `8L`, plus tolerance. This estimate holds also for variable
   arguments if their limit is interior. -/
class HasPads (W : Env ι) [∀ A, WSpace (Stable (Cell W) A)] : Prop where
  obtain_pad {A : ThermalReg W.thermalScale} {g : ℂ → Stable (Cell W) A} (hg : WHolo g (closedBall (0 : ℂ) 1))
    {d : Stable (Cell W) A} {L : ℝ} (hL : 1 ≤ L) (hd : ∀ z ∈ (closedBall (0 : ℂ) 1), Strip (g z) d L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (S : Pad W ((GateSystem.pair A B))) (F : Cell W ((GateSystem.pair A B))),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Strip (S z) F (2 * L)) ∧
      vol ((Wiring.pack (g 0) (Stable.pure b))) - ε ≤ vol (S 0) ∧
      ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → ∀ ζ : ℂ, ‖ζ‖ < 1 → Tendsto z W.U (𝓝 ζ) →
        dist (Stable.pure (S z)) ((Wiring.pack (g ζ) (Stable.pure b))) ^ 2 ≤
          8 * L * (vol ((Wiring.pack (g ζ) (Stable.pure b))) - vol (S z)) + ε

export HasPads (obtain_pad)

/-- Interpolation structure on the stabilization. -/
structure PlaceSystem (W : Env ι) where
  [space : ∀ A, WSpace (Stable (Cell W) A)]
  disk : ∀ A, DiskSpace (Stable (Cell W) A)
  order : ∀ A, WOrder (Stable (Cell W) A)
  wet : PreservesInterpolation (Stable (Cell W))
  gauge : Gauge (Stable (Cell W))
  pads : HasPads W

end

/-- Assembly node for disk interpolation. -/
class HasSystem : Prop where
  exists_system [Sound] [HasCellAction] [Stabilize.{1,1}]
    {ι : Type} (W : Env ι) [AtHeat W] : Nonempty (PlaceSystem W)

section
variable [Sound] [HasCellAction] [Stabilize.{1,1}] [HasSystem]

def system (W : Env ι) [AtHeat W] : PlaceSystem W :=
  (HasSystem.exists_system W).some

variable {W : Env ι} [AtHeat W] {A : ThermalReg W.thermalScale}
instance : WSpace (Stable (Cell W) A) := (system W).space A
instance : DiskSpace (Stable (Cell W) A) := (system W).disk A
instance : WOrder (Stable (Cell W) A) := (system W).order A
instance : PreservesInterpolation (Stable (Cell W)) := (system W).wet
instance : Gauge (Stable (Cell W)) := (system W).gauge
instance : HasPads W := (system W).pads
end

instance {w : ThermalScale ι} {X : ThermalReg w → Type*}
    [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [∀ A, CAT.Space (X A)]
    [Anchor X] [∀ A, WSpace (X A)] [PreservesInterpolation X] [Gauge X] :
    Gauge (CoreState X) :=
  Gauge.of_map (fun _ => CoreState.val) (fun _ => CoreState.isometry_val)
    (fun _ => CoreState.wMap_val) (by intros; rfl)

/-! ## Volume harmonicity

An immediate accompaniment to the API. This does not use the support or
gauge properties. In fact even just `WSpace` suffices for the result about
`fill`.
-/

open InnerProductSpace MeasureTheory
variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] [WSpace X]

private theorem harmonic_vol_of_eq {u : C(Circle, X)} {g : ℂ → X}
    (hg : Set.EqOn g (fill u) (Metric.closedBall (0 : ℂ) 1)) :
    HarmonicContOnCl (fun z => vol (g z)) (ball 0 1) := by
  let f (z : ℂ) := vol (g z)
  have hc : ContinuousOn f (sphere 0 1) := continuous_vol.comp_continuousOn
    (((continuousOn_fill u).congr hg).mono sphere_subset_closedBall)
  have h : poisson f 0 1 = f := by
    funext z
    by_cases hz : z ∈ ball 0 1
    · rw [poisson_eq_move_avg hz hc, avg_eq_integral_one]
      unfold f
      rw [hg (ball_subset_closedBall hz), fill_eq hz, vol_wCenter]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change vol (g (discMove.circle z hz p)) = _
      rw [hg (sphere_subset_closedBall (discMove.circle z hz p).property), fill_circle]
      rfl
    · exact ite_eq_right hz
  exact show HarmonicContOnCl f _ from h ▸ poisson.harmonicContOnCl hc

theorem harmonic_fill (u : C(Circle, X)) :
    HarmonicContOnCl (fun z => vol (fill u z)) (ball 0 1) :=
  harmonic_vol_of_eq (u := u) (fun _ _ => rfl)

theorem harmonic_vol {g : ℂ → X} (hg : WHolo g (Metric.closedBall (0 : ℂ) 1)) :
    HarmonicContOnCl (fun z => vol (g z)) (ball 0 1) :=
  let u : C(Circle, X) := ⟨_, hg.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩
  harmonic_vol_of_eq (hg.eq_fill u (fun _ => rfl))

end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end
