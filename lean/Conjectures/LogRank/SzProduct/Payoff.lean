import Conjectures.LogRank.SzProduct.Expand

/- Determinant bounds for the regularized moment under rescaling. -/

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

variable {A B : Matrix I I ℝ}

lemma diag_det (H : A.IsHermitian) (t : ℝ) :
    (1 + t • A).det = ∏ i, (1+t * H.eigenvalues i) := by
  let U := H.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have ha : A = g (diagonal H.eigenvalues) := H.spectral_theorem
  have hb : 1 + t • A = g (diagonal fun i => 1 + t * H.eigenvalues i) := by
    change _ = g (diagonal fun i => 1 + (t • H.eigenvalues) i)
    rw [← diagonal_add,diagonal_one,diagonal_smul,map_add,map_one,map_smul,← ha]
  have hu : (U.val * star U.val).det = 1 := by rw [U.property.2,det_one]
  rw [det_mul] at hu
  rw [hb,show g = Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U from rfl,
    Unitary.conjStarAlgAut_apply,det_mul,det_mul,mul_right_comm,hu,one_mul,det_diagonal]

lemma diag_trace (H : A.IsHermitian) : trace A = ∑ i, H.eigenvalues i :=
  H.trace_eq_sum_eigenvalues

lemma diag_square (H : A.IsHermitian) : trace (A*A) = ∑ i, H.eigenvalues i ^ 2 := by
  let U := H.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U
  have ha : A = g (diagonal H.eigenvalues) := H.spectral_theorem
  have hb : A * A = g (diagonal fun i => H.eigenvalues i ^ 2) := by
    simp only [sq, ← diagonal_mul_diagonal,map_mul,← ha]
  rw [hb,show g = Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) U from rfl,
    Unitary.conjStarAlgAut_apply,trace_mul_cycle, U.property.1,one_mul,trace_diagonal]

lemma root (H : A.PosDef) : ∃ R : Matrix I I ℝ, R.PosDef ∧ R*R = A := by
  let R := CFC.sqrt A
  have hr : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hrr : R*R = A := CFC.sqrt_mul_sqrt_self A H.posSemidef.nonneg
  have h : (R*R).PosDef := hrr.symm ▸ H
  exact ⟨R,hr.posDef_iff_isUnit.mpr (isUnit_mul_self_iff.mp h.isUnit),hrr⟩

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

variable {A B R : Matrix I I ℝ}

lemma transform (hr : R.PosDef) (hrr : R*R = A) (B : Matrix I I ℝ) (t : ℝ) :
    (A + t • B).det = A.det * (1 + t • (R⁻¹ * B * R⁻¹)).det := by
  have hu := Matrix.isUnit_iff_isUnit_det R |>.mp hr.isUnit
  have h : A + t • B = R * (1 + t • (R⁻¹ * B * R⁻¹)) * R := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hrr,Matrix.mul_smul,
      Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv R hu,
      Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul R hu,Matrix.mul_one]
  rw [h,det_mul,det_mul,mul_right_comm,← det_mul,hrr]

lemma mono_det (ha : A.PosDef) (hab : A ≤ B) : A.det ≤ B.det := by
  obtain ⟨R,hr,hrr⟩ := root ha
  have h : (R⁻¹ * (B-A) * R⁻¹).PosSemidef := by
    simpa only [hr.inv.isHermitian.eq] using
      (Matrix.le_iff.mp hab).mul_mul_conjTranspose_same R⁻¹
  have hd := transform hr hrr (B-A) 1
  rw [one_smul,add_sub_cancel,diag_det h.isHermitian] at hd
  rw [hd]
  exact le_mul_of_one_le_right ha.det_pos.le
    (one_le_prod₀ fun i _ => by simpa using h.eigenvalues_nonneg i)

lemma mono_logdet (ha : A.PosDef) (hab : A ≤ B) : Real.log A.det ≤ Real.log B.det :=
  Real.log_le_log ha.det_pos (mono_det ha hab)

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def outer (a : I → ℝ) := vecMulVec a a

def moment (p : X → ℝ) (z : X → I → ℝ) := ∑ i, p i • outer (z i)

def ridge (ε : ℝ) (p : X → ℝ) (z : X → I → ℝ) :=
  ε • (1 : Matrix I I ℝ) + moment p z

variable {p q : X → ℝ} {z : X → I → ℝ} {ε : ℝ}

omit [Fintype I] [DecidableEq I] in
lemma outer_psd (a : I → ℝ) : (outer a).PosSemidef := by
  simpa only [outer,star_trivial] using posSemidef_vecMulVec_self_star a

omit [Fintype I] [DecidableEq I] in
lemma moment_psd (hp : Law p) (z : X → I → ℝ) : (moment p z).PosSemidef :=
  posSemidef_sum _ fun i _ => (outer_psd _).smul (hp.1 i)

omit [Fintype I] in
lemma ridge_pos (hε : 0 < ε) (hp : Law p) (z : X → I → ℝ) :
    (ridge ε p z).PosDef :=
  (PosDef.one.smul hε).add_posSemidef (moment_psd hp z)

omit [DecidableEq I] in
lemma outer_eval (a w : I → ℝ) : w ⬝ᵥ (outer a *ᵥ w) = (w ⬝ᵥ a)^2 := by
  rw [outer,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm a w]
  simp [sq]

omit [DecidableEq I] in
lemma moment_eval (p : X → ℝ) (z : X → I → ℝ) (w : I → ℝ) :
    w ⬝ᵥ (moment p z *ᵥ w) = ∑ i, p i * (w ⬝ᵥ z i)^2 := by
  simp only [moment,sum_mulVec,dotProduct_sum,smul_mulVec,dotProduct_smul,
    smul_eq_mul,outer_eval]

lemma ridge_eval (ε : ℝ) (p : X → ℝ) (z : X → I → ℝ) (w : I → ℝ) :
    w ⬝ᵥ (ridge ε p z *ᵥ w) = ε * (w ⬝ᵥ w) + ∑ i, p i * (w ⬝ᵥ z i)^2 := by
  rw [ridge,add_mulVec,dotProduct_add,smul_mulVec,one_mulVec,dotProduct_smul,
    smul_eq_mul,moment_eval]

omit [DecidableEq I] in
lemma qle {A B : Matrix I I ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ w : I → ℝ, w ⬝ᵥ (A *ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w)) : A ≤ B := by
  refine Matrix.le_iff.mpr (posSemidef_iff_dotProduct_mulVec.mpr ⟨hb.sub ha,fun w => ?_⟩)
  rw [star_trivial,sub_mulVec,dotProduct_sub]
  exact sub_nonneg.mpr (h w)

lemma ridge_le (hε : 0 < ε) (hp : Law p) (h : ∀ i, z i ⬝ᵥ z i ≤ 1) :
    ridge ε p z ≤ (ε+1) • (1 : Matrix I I ℝ) := by
  apply qle (ridge_pos hε hp _).isHermitian (PosDef.one.smul (by positivity)).isHermitian
  intro w
  rw [ridge_eval,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,add_mul,one_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ i, p i * (w ⬝ᵥ w) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((cs _ _).trans (mul_le_of_le_one_right (nn _) (h i))) (hp.1 _)
    _ = _ := by rw [← sum_mul,hp.2,one_mul]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

variable {p q : X → ℝ} {z y : X → I → ℝ} {ε n : ℝ} {e : I → ℝ}

def inflate (n : ℝ) := 1 + 1/(2*n)

lemma inflate_scale (hn : 1 ≤ n) : 1 ≤ inflate n * scale n ^ 2 := by
  have hn' : 0 < n := by linarith
  have h : 1 - 1/(8*n) ≤ scale n ^ 2 := by
    unfold scale
    field_simp
    nlinarith
  have hi : 0 < inflate n := by unfold inflate; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hi.le)
  unfold inflate
  field_simp
  nlinarith

omit [Fintype I] in
lemma stretch_symm (e : I → ℝ) (n : ℝ) : (stretch n e e)ᵀ = stretch n e e := by
  simp [stretch]

lemma inflate_action (hn : 1 ≤ n) (he : e ⬝ᵥ e = 1) (w : I → ℝ) :
    w ⬝ᵥ w ≤ inflate n * ((stretch n e e *ᵥ w) ⬝ᵥ (stretch n e e *ᵥ w)) := by
  have hn' : 0 < n := by linarith
  have hi : 0 < inflate n := by unfold inflate; positivity
  have ht : 0 ≤ 6 * scale n + 9 := by linarith [(scale_bound hn).1]
  rw [stretch_sq he rfl,mul_add,← mul_assoc]
  exact (le_mul_of_one_le_left (nn _) (inflate_scale hn)).trans
    (le_add_of_nonneg_right (by positivity))

lemma ridge_stretch (hn : 1 ≤ n) (hε : 0 < ε) (he : e ⬝ᵥ e = 1)
    (hp : Law p) (hq : Law q) (hb : ∀ i, q i ≤ inflate n * p i)
    (hz : ∀ i, 0 < q i → y i = stretch n e e *ᵥ z i) :
    ridge ε q y ≤ inflate n • (stretch n e e * ridge ε p z * stretch n e e) := by
  let A := stretch n e e
  have hn' : 0 < n := by linarith
  have hi : 0 < inflate n := by unfold inflate; positivity
  have hs : Aᴴ = A := by rw [conjTranspose_eq_transpose_of_trivial,stretch_symm]
  have hh := ((ridge_pos hε hp z).posSemidef.mul_mul_conjTranspose_same A).smul hi.le
  rw [hs] at hh
  apply qle (ridge_pos hε hq y).isHermitian hh.isHermitian
  intro w
  have ht : w ᵥ* A = A *ᵥ w := by rw [← vecMul_transpose,stretch_symm]
  rw [ridge_eval,smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,
    ← mulVec_mulVec,dotProduct_mulVec,ht,ridge_eval,mul_add,mul_left_comm (inflate n),
    Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (inflate_action hn he _) hε.le) ?_
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  rcases (hq.1 i).eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact mul_nonneg (mul_nonneg hi.le (hp.1 _)) (sq_nonneg _)
  · rw [hz i h,dotProduct_mulVec,ht]
    exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

variable {p q : X → ℝ} {z y : X → I → ℝ} {ε n : ℝ} {e : I → ℝ}

lemma pay (hn : 1 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hε : 0 < ε) (he : e ⬝ᵥ e = 1)
    (hp : Law p) (hq : Law q) (hb : ∀ i, q i ≤ inflate n * p i)
    (hz : ∀ i, 0 < q i → y i = stretch n e e *ᵥ z i) :
    Real.log (ridge ε q y).det + 1 ≤ Real.log (ridge ε p z).det +
        4 * Real.log (stretch n e e).det := by
  have hn' : 0 < n := by linarith
  have hi : 0 < inflate n := by unfold inflate; positivity
  have ha : 0 < (stretch n e e).det := lt_of_lt_of_le (by norm_num) (stretch_lower hn hd he)
  have ha' : 1 ≤ Real.log (stretch n e e).det :=
    (Real.le_log_iff_exp_le ha).mpr (le_trans (by linarith [Real.exp_one_lt_d9])
      (stretch_lower hn hd he))
  have ho : (Fintype.card I:ℝ) * Real.log (inflate n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hi) (Nat.cast_nonneg _)).trans ?_
    rw [inflate,add_sub_cancel_left]
    field_simp
    linarith
  have hm := (ridge_pos hε hp z).det_pos
  have h := mono_logdet (ridge_pos hε hq y) (ridge_stretch hn hε he hp hq hb hz)
  rw [det_smul,det_mul,det_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_mul (by positivity) ha.ne',Real.log_mul ha.ne' hm.ne'] at h
  linarith

end
end SZC.Reg
