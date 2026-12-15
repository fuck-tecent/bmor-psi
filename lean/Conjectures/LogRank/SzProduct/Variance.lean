import Conjectures.LogRank.SzProduct.Variations

/- Transfer of the quadratic variance bound to orthonormal coordinates. -/

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {J K : Type} [Fintype J] [Fintype K]
  {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {R : Matrix I I ℝ} {W : Matrix J I ℝ}

omit [DecidableEq I] in
lemma Stable.lower (hn : 0 < n) (h : Stable n p z)
    {a : I → ℝ} (ha : a ∈ Submodule.span ℝ (z '' {i | 0 < p i})) :
    a ⬝ᵥ a ≤ n^16 * (a ⬝ᵥ (moment p z *ᵥ a)) := by
  by_cases he : a ⬝ᵥ a = 0
  · have h0 : a = 0 := by
      ext i
      have hi : a i * a i ≤ a ⬝ᵥ a := single_le_sum (f := fun j => a j * a j)
        (fun j _ => mul_self_nonneg _) (mem_univ i)
      change a i = 0
      nlinarith
    simp [h0]
  have hp := (nn a).lt_of_ne (Ne.symm he)
  let c := (Real.sqrt (a ⬝ᵥ a))⁻¹
  have hc : c^2 * (a ⬝ᵥ a) = 1 := by
    rw [show c = _ from rfl,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ he]
  have hs : (c • a) ⬝ᵥ (c • a) = 1 := by
    rwa [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  have hg := h _ (Submodule.smul_mem _ c ha) hs
  rw [← moment_eval, mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at hg
  apply le_of_mul_le_mul_left _ (show 0 < c^2 by unfold c; positivity)
  rw [hc,mul_left_comm]
  exact (mul_inv_cancel₀ (by positivity : n^16 ≠ 0)).ge.trans (mul_le_mul_of_nonneg_left hg (by positivity))

def boundOp (C : ℝ) (A : Matrix J I ℝ) :=
  ∀ a, (A *ᵥ a) ⬝ᵥ (A *ᵥ a) ≤ C * (a ⬝ᵥ a)

omit [DecidableEq I] in
lemma dual {C : ℝ} (hC : 0 ≤ C) (h : boundOp C Wᵀ) : boundOp C W := by
  intro a
  let u := W *ᵥ a
  have h₁ : u ⬝ᵥ u = (Wᵀ *ᵥ u) ⬝ᵥ a := by rw [mulVec_transpose,← dotProduct_mulVec]
  have h₂ : (u ⬝ᵥ u)^2 ≤ C * (u ⬝ᵥ u) * (a ⬝ᵥ a) :=
    (congrArg (fun r : ℝ => r^2) h₁).le.trans
      ((cs _ _).trans (mul_le_mul_of_nonneg_right (h u) (nn a)))
  rcases (nn u).eq_or_lt with hu|hu
  · exact hu.ge.trans (mul_nonneg hC (nn _))
  · rw [sq,mul_right_comm] at h₂
    exact le_of_mul_le_mul_right h₂ hu

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {J K : Type} [Fintype J] [Fintype K]
  {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {R : Matrix I I ℝ} {W : Matrix J I ℝ}

structure CoordinateFamily (p : X → ℝ) (z : X → I → ℝ) (W : Matrix J I ℝ) : Prop where
  mem : ∀ i, W i ∈ Submodule.span ℝ (z '' {x | 0 < p x})
  gram : ∀ i j, ∑ x, p x * (W *ᵥ z x) i * (W *ᵥ z x) j = if i=j then 1 else 0

omit [DecidableEq I] in
lemma CoordinateFamily.adj (h : CoordinateFamily p z W) (u : J → ℝ) :
    Wᵀ *ᵥ u ∈ Submodule.span ℝ (z '' {x | 0 < p x}) := by
  rw [mulVec_transpose,vecMul_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.mem i)

omit [DecidableEq I] in
lemma CoordinateFamily.iso (h : CoordinateFamily p z W) (u : J → ℝ) :
    (Wᵀ *ᵥ u) ⬝ᵥ (moment p z *ᵥ (Wᵀ *ᵥ u)) = u ⬝ᵥ u := by
  rw [moment_eval,mulVec_transpose]
  simp only [← dotProduct_mulVec]
  calc
    _ = ∑ i, ∑ j, u i * u j * ∑ x, p x * (W *ᵥ z x) i * (W *ᵥ z x) j := by
      simp only [dotProduct,sq,Finset.mul_sum,Finset.sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
      ring
    _ = _ := by simp [h.gram,dotProduct]

omit [DecidableEq I] in
lemma CoordinateFamily.bound (hn : 0 < n) (h : CoordinateFamily p z W) (hs : Stable n p z) :
    boundOp (n^16) Wᵀ := by
  intro a
  exact (hs.lower hn (h.adj a)).trans_eq (by rw [h.iso])

lemma CoordinateFamily.ridge_bound (hn : 4 ≤ n) (h : CoordinateFamily p z W) (hs : Stable n p z)
    (hr : R.PosDef) (hrr : R*R = ridge (n^32)⁻¹ p z) : boundOp (5/4) (W*R) := by
  have hn' : 0 < n := by linarith
  apply dual (by norm_num)
  intro u
  let a := Wᵀ *ᵥ u
  have he (x : I → ℝ) : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ (ridge (n^32)⁻¹ p z *ᵥ x) := by
    symm
    rw [← hrr,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,pd_sym hr]
  rw [transpose_mul,pd_sym hr,← mulVec_mulVec,he,ridge,add_mulVec,
    dotProduct_add,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,h.iso]
  have hh : (n^32)⁻¹ * n^16 ≤ 1/4 := by
    field_simp
    exact hn.trans (le_self_pow₀ (by linarith) (by decide))
  have h1 := mul_le_mul_of_nonneg_left (h.bound hn' hs u) (by positivity : 0 ≤ (n^32)⁻¹)
  linarith only [h1,mul_le_mul_of_nonneg_right hh (nn u)]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {J K : Type} [Fintype J] [Fintype K]
  {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {R : Matrix I I ℝ} {W : Matrix J I ℝ}

def frob (A : Matrix J I ℝ) := ∑ i, A i ⬝ᵥ A i

omit [DecidableEq I] in
lemma frob_transpose (A : Matrix J I ℝ) : frob Aᵀ = frob A := by
  simp only [frob,dotProduct,transpose_apply]
  rw [sum_comm]

omit [DecidableEq I] in
lemma frob_symm {A : Matrix I I ℝ} (ha : Aᵀ = A) :
    frob A = trace (A*A) := by
  have h : frob A = trace (A*Aᵀ) := by
    simp only [frob,dotProduct,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  rwa [ha] at h

omit [DecidableEq I] in
lemma boundOp.left {c : ℝ} (h : boundOp c W) (B : Matrix I K ℝ) :
    frob (W*B) ≤ c*frob B := by
  rw [← frob_transpose,← frob_transpose B,transpose_mul,frob,frob,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_apply_eq_vecMul,vecMul_transpose]
  exact h _

omit [DecidableEq I] in
lemma boundOp.conj (h : boundOp (5/4) W) (A : Matrix I I ℝ) :
    frob (W*A*Wᵀ) ≤ 2 * frob A := by
  rw [← frob_transpose,transpose_mul,transpose_transpose]
  refine (h.left _).trans ?_
  rw [frob_transpose]
  have ha : 0 ≤ frob A := sum_nonneg fun i _ => nn _
  linarith only [ha,h.left A]

lemma CoordinateFamily.perturb (hn : 4 ≤ n) (hv : 0 < V) (hp : Law p) (hb : Full b)
    (h : CoordinateFamily p z W) (ho : Opt n V b z p) (hs : Stable n p z)
    (hf : ∑ i, p i * f i = 0) :
    frob (moment (fun i => p i*f i) (fun i => W *ᵥ z i)) ≤
      4*V * (∑ i, p i * f i^2) := by
  have hn' : 0 < n := by linarith
  obtain ⟨R,hr,hrr⟩ := root (ridge_pos (by positivity : 0 < (n^32)⁻¹) hp z)
  let H := changeMat R⁻¹ p f z
  have hh : Hᵀ = H := by
    unfold H
    rw [changeMat,moment_conj _ _ (pd_sym hr.inv)]
    simpa only [conjTranspose_eq_transpose_of_trivial] using (moment_herm (fun i => p i*f i) (coords R⁻¹ z)).eq
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hr.isUnit
  have he : (W*R)*H*(W*R)ᵀ = moment (fun i => p i*f i) (fun i => W *ᵥ z i) := by
    unfold H
    rw [changeMat,transpose_mul,pd_sym hr,Matrix.mul_assoc W R,← Matrix.mul_assoc R,
      ← Matrix.mul_assoc R,mul_nonsing_inv _ hu,Matrix.one_mul,Matrix.mul_assoc W,
      Matrix.mul_assoc,← Matrix.mul_assoc R⁻¹,nonsing_inv_mul _ hu,Matrix.one_mul]
    simp only [moment,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      outer, mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
  rw [← he]
  refine ((h.ridge_bound hn hs hr hrr).conj H).trans ?_
  rw [frob_symm hh]
  have hl : trace (H*H) ≤ _ := (ho.diff hn' hv hb hp hr hrr hf).2
  linarith only [hl]

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

open Post
variable {J K : Type} [Fintype J] [Fintype K]
  {n V : ℝ} {p b f : X → ℝ} {z : X → I → ℝ} {R : Matrix I I ℝ} {W : Matrix J I ℝ}

lemma CoordinateFamily.var (hn : 4 ≤ n) (hv : 0 < V) (hp : Law p) (hb : Full b)
    (h : CoordinateFamily p z W) (ho : Opt n V b z p) (hs : Stable n p z) (A : Matrix J J ℝ) :
    (∑ i, p i * (Tensor.qf A (W *ᵥ z i) - trace A)^2) ≤ 4*V * Tensor.hs A := by
  let u (i : X) := W *ᵥ z i
  let f (i : X) := Tensor.qf A (u i) - trace A
  let M := moment (fun i => p i*f i) u
  let b₂ := ∑ i, p i * f i^2
  have hf : ∑ i, p i * f i = 0 := by
    simp only [f,Tensor.qf,u,mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,
      SZC.Trace.expected h.gram,sub_self]
  have h1 : trace (A*M) = b₂ := by
    calc
      _ = ∑ i, p i * f i * Tensor.qf A (u i) := by
        simp only [M,moment,outer,Finset.mul_sum,Matrix.mul_smul,mul_vecMulVec,trace_sum,
          trace_smul,smul_eq_mul,trace_vecMulVec,Tensor.qf]
        exact sum_congr rfl fun i _ => by rw [dotProduct_comm]
      _ = b₂ + (∑ i,p i * f i) * trace A := by
        rw [sum_mul]
        unfold b₂
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        unfold f
        ring
      _ = b₂ := by rw [hf,zero_mul,add_zero]
  have h2 : SZC.Trace.hs M ≤ 4*V*b₂ := by
    have he : SZC.Trace.hs M = frob M := by
      simp only [SZC.Trace.hs_sum,frob,dotProduct,sq]
    rw [he]
    exact h.perturb hn hv hp hb ho hs hf
  have h3 := SZC.Trace.trace_mul_sq A M
  rw [h1] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left h2 (SZC.Trace.hs_nonneg _))
  rw [SZC.Trace.hs_sum A] at h4
  change b₂ ^ 2 ≤ Tensor.hs A * (4*V*b₂) at h4
  change b₂ ≤ 4*V*Tensor.hs A
  by_cases hb' : 0 < b₂
  · apply le_of_mul_le_mul_right _ hb'
    linarith only [h4]
  · have hh : 0 ≤ Tensor.hs A := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
    exact (le_of_not_gt hb').trans (by positivity)

omit [DecidableEq I] in
lemma CoordinateFamily.pointwise (hn : 1 ≤ n) (h : CoordinateFamily p z W) (hs : Stable n p z)
    {i : X} (hi : z i ⬝ᵥ z i ≤ 1) : Tensor.ns (W *ᵥ z i) ≤ n^20 := by
  have ht : 0 < n := by linarith
  have hh := dual (by positivity) (h.bound ht hs) (z i)
  simp only [Tensor.ns,dotProduct,sq] at *
  exact hh.trans ((mul_le_of_le_one_right (by positivity) hi).trans
    (pow_le_pow_right₀ hn (by decide)))

end
end SZC.Reg
