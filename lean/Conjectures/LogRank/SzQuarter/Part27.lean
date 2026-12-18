import Conjectures.LogRank.SzQuarter.Part26

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentQuantum.Coherent
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def contract (s : S → ℝ) (q : Y × S → ℝ) (y : Y) : ℝ := ∑ k, s k * q (y,k)

lemma contract_append [DecidableEq Y] (s : S → ℝ) (q : Y × S → ℝ) :
    contract s q = (appendVec s)ᵀ *ᵥ q := by
  ext i
  simp [contract, appendVec, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]

lemma contract_dot (s : S → ℝ) (q : Y × S → ℝ) (a : Y → ℝ) :
    a ⬝ᵥ contract s q = prodVec a s ⬝ᵥ q := by
  simp [dotProduct,contract,prodVec,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

lemma contract_norm (s : S → ℝ) (q : Y × S → ℝ) :
    vnorm (contract s q) ≤ vnorm s * vnorm q := by
  have ha : Op (appendVec (ι := Y) s) (vnorm s) := by
    refine ⟨vnorm_nn _, fun v => ?_⟩
    rw [appendVec_mul]
    change vnorm (prodVec v s) ≤ _
    rw [vnorm_prod,mul_comm]
  rw [contract_append]
  exact ha.transpose.apply q

omit [Fintype Z] in
lemma contract_map [DecidableEq S] (s : S → ℝ) (q : Y × S → ℝ) (B : Matrix Z Y ℝ) :
    contract s ((B ⊗ₖ (1 : Mat S)) *ᵥ q) = B *ᵥ contract s q := by
  ext i
  simp [contract, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply, Finset.mul_sum, ite_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def endSwap (Y S : Type) : (Y × S) × S ≃ (Y × S) × S where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma contract_cross (s : S → ℝ) (q r : Y × S → ℝ) :
    contract s q ⬝ᵥ contract s r =
    prodVec q s ⬝ᵥ (push (endSwap Y S) *ᵥ prodVec r s) := by
  simp only [dotProduct, contract, prodVec, Fintype.sum_prod_type, push_apply, endSwap,
    Equiv.coe_fn_symm_mk, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def coherent (A : Matrix (Y × S) E ℝ) (s : X → S → ℝ) (f : X → E → ℝ) (x : X) : Y → ℝ :=
  contract (s x) (A *ᵥ f x)

lemma coherent_bdd {s : Signal μ S} {f : X → E → ℝ} (hf : Bdd μ f 1)
    {A : Matrix (Y × S) E ℝ} {L : ℝ} (ha : Op A L) :
    Bdd μ (coherent A s.v f) L := by
  intro x hx
  refine (contract_norm _ _).trans ?_
  rw [signal_norm s hx, one_mul]
  simpa only [mul_one] using ha.eval (hf x hx)

lemma coherent_scalar {s : X → S → ℝ} {f : X → E → ℝ} {K e : ℝ}
    (hs : Scalar μ K e (fun x => prodVec (f x) (s x)))
    {A : Matrix (Y × S) E ℝ} (ha : Op A 1) : Scalar μ K e (coherent A s f) := by
  intro B hb
  let T := A ⊗ₖ (1 : Mat S)
  let Q := (B ⊗ₖ (1 : Mat S)) ⊗ₖ (1 : Mat S)
  let Z := push (endSwap Y S)
  have hT : Op T 1 := by simpa only [one_mul] using ha.kron (Op.one S)
  have hQ : Op Q 1 := by
    simpa only [one_mul] using ((Op.of_small hb).kron (Op.one S)).kron (Op.one S)
  have hZ : Op Z 1 := Op.push (endSwap Y S).injective
  have ht := hs _ ((hT.transpose.on_left (hZ.on_left hQ)).on_right hT).small
  simp only [quad_compress,T,Q,kron_prodVec,one_mulVec] at ht
  simp only [PowersEntropy.quad, ← mulVec_mulVec,kron_prodVec,one_mulVec] at ht
  change Tails μ K e (fun x => contract (s x) (A *ᵥ f x) ⬝ᵥ
    B *ᵥ contract (s x) (A *ᵥ f x))
  simp only [← contract_map,contract_cross]
  exact ht

lemma coherent_first {s : X → S → ℝ} {f : X → E → ℝ} {K e : ℝ}
    (hs : Mixed μ K e f s)
    {A : Matrix (Y × S) E ℝ} (ha : Op A 1) : First μ K e (coherent A s f) := by
  intro y hy
  have hi := (Op.inject y S).mono hy
  have ht := hs _ (ha.transpose.on_left hi).small
  have h (x : X) : f x ⬝ᵥ ((Aᵀ * inject y (1 : Mat S)) *ᵥ s x) =
      coherent A s f x ⬝ᵥ y := by
    rw [← mulVec_mulVec, mv_dot Aᵀ, transpose_transpose, dotProduct_comm _ y,
      coherent, contract_dot, dotProduct_comm]
    have he : inject y (1 : Mat S) *ᵥ s x = prodVec y (s x) := by
      ext i
      simp [inject,prodVec,mulVec,dotProduct,Matrix.one_apply,ite_mul]
    rw [he]
  simp only [h] at ht
  exact ht

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Partial
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def marg (A : Mat (U × Y)) : Mat Y :=
  ∑ i, A.submatrix (Prod.mk i) (Prod.mk i)

omit [Fintype Y] in
lemma marg_entry (A : Mat (U × Y)) (i j : Y) :
    marg A i j = ∑ u, A (u,i) (u,j) := by simp [marg, Matrix.sum_apply]

lemma marg_trace (A : Mat (U × Y)) : (marg A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, marg_entry, Fintype.sum_prod_type]
  exact sum_comm

omit [Fintype Y] in
lemma marg_smul (a : ℝ) (A : Mat (U × Y)) : marg (a • A) = a • marg A := by
  ext
  simp only [marg_entry, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [Fintype Y] in
lemma marg_add (A B : Mat (U × Y)) : marg (A+B) = marg A + marg B := by
  ext
  simp only [marg_entry, Matrix.add_apply, sum_add_distrib]

omit [Fintype Y] in
lemma marg_psd {A : Mat (U × Y)} (h : A.PosSemidef) : (marg A).PosSemidef :=
  Matrix.posSemidef_sum _ (fun _ _ => h.submatrix _)

lemma marg_dom {A B : Mat (U × Y)} (h : Dom A B) : Dom (marg A) (marg B) := by
  refine Dom.sum _ fun u _ => ?_
  let D := push (Prod.mk u : Y → U × Y)
  have he (C : Mat (U × Y)) :
      C.submatrix (Prod.mk u) (Prod.mk u) = Dᵀ * C * D := by
    ext i j
    simp [D, push, Matrix.mul_apply, eq_comm]
  rw [he, he]
  exact h.compress D

lemma marg_right [DecidableEq U] (A : Mat (U × Y)) (D : Mat Y) :
    marg (A * ((1 : Mat U) ⊗ₖ D)) = marg A * D := by
  ext i j
  simp only [marg_entry, Matrix.mul_apply, Fintype.sum_prod_type, kron_entry, Matrix.one_apply]
  simp [Finset.sum_mul, ite_mul]
  exact sum_comm

lemma marg_left [DecidableEq U] (A : Mat (U × Y)) (D : Mat Y) :
    marg (((1 : Mat U) ⊗ₖ D) * A) = D * marg A := by
  ext i j
  simp only [marg_entry, Matrix.mul_apply, Fintype.sum_prod_type, kron_entry, Matrix.one_apply]
  simp [Finset.mul_sum, ite_mul]
  exact sum_comm

omit [Fintype Y] in
lemma marg_tilt (A : Matrix (U × Y) E ℝ) :
    marg (A * Aᵀ) = tilt A * (tilt A)ᵀ := by
  ext
  simp [marg_entry, Matrix.mul_apply, tilt, Fintype.sum_prod_type]

omit [Fintype Y] in
lemma tilt_gram (A : Matrix (U × Y) E ℝ) :
    (√(Fintype.card U : ℝ) • tilt A) * (√(Fintype.card U : ℝ) • tilt A)ᵀ =
      (Fintype.card U : ℝ) • marg (A * Aᵀ) := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), marg_tilt]

lemma tilt_of_marg [DecidableEq Y] {A : Matrix (U × Y) E ℝ} {T : ℝ} (ht : 0 ≤ T)
    (h : Dom ((Fintype.card U : ℝ) • marg (A * Aᵀ)) (T^2 • (1 : Mat Y))) :
    Op (√(Fintype.card U : ℝ) • tilt A) T := by
  rw [← tilt_gram] at h
  rw [← transpose_transpose (√(Fintype.card U : ℝ) • tilt A)]
  apply Op.transpose
  refine ⟨ht,fun v => (vnorm_iff (mul_nonneg ht (vnorm_nn v))).mpr ?_⟩
  rw [← quad_gram, transpose_transpose, mul_pow, vnorm_sq, ← quad_one, ← quad_smul]
  exact h v

lemma marg_of_tilt [DecidableEq Y] {A : Matrix (U × Y) E ℝ} {T : ℝ}
    (h : Op (√(Fintype.card U : ℝ) • tilt A) T) :
    Dom ((Fintype.card U : ℝ) • marg (A * Aᵀ)) (T^2 • (1 : Mat Y)) := by
  rw [← tilt_gram]
  intro v
  simpa only [← quad_gram, transpose_transpose, quad_smul, quad_one] using h.transpose.quad v

lemma trace_marg [DecidableEq U] (A : Mat (U × Y)) (D : Mat Y) :
    (A * ((1 : Mat U) ⊗ₖ D)).trace = (marg A * D).trace := by
  rw [← marg_trace, marg_right]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Sylvester
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma pd_quad {D : Mat Y} (hd : D.PosDef) {v : Y → ℝ} (hv : v ≠ 0) :
    0 < PowersEntropy.quad D v := by
  simpa only [PowersEntropy.quad, star_trivial] using hd.dotProduct_mulVec_pos hv

lemma sylvester [DecidableEq Y] {F D : Mat Y} {b : ℝ} (hf : F.PosSemidef) (hd : D.PosDef)
    (h : Dom (F*D+D*F) (b • D)) : Dom F ((b/2) • (1 : Mat Y)) := by
  let e := frame hf.isHermitian
  let f := hf.isHermitian.eigenvalues
  have he : e.op f = F := spectral _
  rw [← he, ← e.op_one, e.op_scale]
  refine e.op_dom fun i => ?_
  have hp := pd_quad hd (v := e.U.col i) (fun h0 => by
    have hh := e.col_unit i
    rw [h0, zero_dotProduct] at hh
    exact zero_ne_one hh)
  have hh := (h.compress e.U).entry i
  have hl : e.Uᵀ * (F * D) * e.U = diagonal f * (e.Uᵀ * D * e.U) := by
    rw [← he, ← Matrix.mul_assoc, e.act_op]
    simp only [Matrix.mul_assoc]
  have hr : e.Uᵀ * (D * F) * e.U = e.Uᵀ * D * e.U * diagonal f := by
    rw [← he, Matrix.mul_assoc e.Uᵀ (D * _), Matrix.mul_assoc, e.op_act]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, hl, hr, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, gram_entry] at hh
  rw [mul_one]
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hh]

lemma op_effect [DecidableEq Y] {C : Mat Y} (hc : Contractive C) : Op C 1 := by
  apply Op.of_small
  intro v
  rw [← quad_gram, ← quad_one]
  exact ((effect_sq hc).trans (Dom.of_psd hc.2)) v

lemma geometric_clip [DecidableEq Y] {A R : Mat Y} {r : ℝ} (ha : A.PosDef)
    (hr : R.PosSemidef) (hp : 0 < r) :
    ∃ C F : Mat Y, Contractive C ∧ F.PosSemidef ∧
      Dom (r • (C * R * Cᵀ)) A ∧ Dom ((1-C)*(1-C)ᵀ) F ∧ Dom (F*A+A*F) (r • R) := by
  have hd := ha.add_posSemidef (hr.smul hp.le)
  obtain ⟨C,hc,h⟩ := TangentStates.solve hd ha.posSemidef
  have hpd : C.PosDef := by
    apply hc.posDef_iff_isUnit.mpr
    have hh := ha.isUnit
    rw [← h, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hh
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact right_ne_zero_of_mul (isUnit_iff_ne_zero.mp hh)
  have he : Contractive C := by
    refine TangentStates.solve_small hd hc ?_
    rw [h]
    apply Dom.of_psd
    rw [add_sub_cancel_left]
    exact hr.smul hp.le
  let F := C⁻¹ - 1
  have hf : F.PosSemidef := by
    have hh := (Dom.of_psd he.2).inverse hpd PosDef.one
    rw [inv_one] at hh
    exact hh.psd (transpose_one) (inv_symm hpd)
  refine ⟨C,F,he,hf,?_,?_,?_⟩
  · rw [pd_symm hpd]
    have heq := h
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at heq
    apply Dom.of_psd
    rw [← heq, add_sub_cancel_right]
    simpa only [pd_symm hpd] using psd_compress ha.posSemidef C
  · have hh := effect_sq (TangentStates.complement he)
    rw [symm_of_psd (TangentStates.complement he).1] at hh ⊢
    refine hh.trans (fun v => ?_)
    rw [quad_sub, quad_one, show F = C⁻¹ - 1 from rfl, quad_sub, quad_one]
    linarith only [quad_inv_max hpd v v]
  · have hi : (F+1)*A*(F+1) = A+r • R := by
      rw [show F+1 = C⁻¹ from sub_add_cancel _ _]
      conv_lhs => rw [← h]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, left_inv hpd, Matrix.one_mul,
        Matrix.mul_assoc, right_inv hpd, Matrix.mul_one]
    have hi' : F*A*F = r • R - (F*A+A*F) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
        Matrix.add_mul] at hi
      rw [← add_right_inj A, ← add_sub_assoc, ← hi]
      abel
    apply Dom.of_psd
    rw [← hi']
    simpa only [symm_of_psd hf] using psd_compress ha.posSemidef F

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Filter
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma marginal_filter [DecidableEq U] [DecidableEq Y] {R : Mat (U × Y)} (hr : R.PosSemidef) (ht : R.trace ≤ 1)
    (hu : 0 < Fintype.card U) {M : ℝ} (hm : 0 < M) :
    ∃ (C : Mat (U × Y)) (D : Mat Y), Contractive C ∧ D.PosSemidef ∧ D.trace ≤ 2 ∧
      Dom (C * R * Cᵀ) (((Fintype.card U : ℝ)/(2*M)) • ((1 : Mat U) ⊗ₖ D)) ∧
      Admissible (1-C) (√M) := by
  let t := 1 / ((Fintype.card Y : ℝ) + 1)
  let D := marg R + t • 1
  have ht' : 0 < t := by unfold t; positivity
  have hd : D.PosDef := PosDef.posSemidef_add (marg_psd hr) (PosDef.one.smul ht')
  let r := 2*M / Fintype.card U
  have hp : 0 < r := by unfold r; positivity
  obtain ⟨C,F,hc,hf,h₁,h₂,h₃⟩ := geometric_clip (kron_pd (PosDef.one : (1 : Mat U).PosDef) hd) hr hp
  refine ⟨C,D,hc,hd.posSemidef,?_,?_,op_effect (TangentStates.complement hc),?_⟩
  · have hh : t * (Fintype.card Y : ℝ) ≤ 1 := by
      unfold t
      rw [div_mul_eq_mul_div, one_mul,
        div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Y + 1)]
      linarith
    unfold D
    rw [trace_add, trace_smul, smul_eq_mul, trace_one, marg_trace]
    linarith
  · have h := h₁.scale (inv_nonneg.mpr hp.le)
    rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul,
      show r⁻¹ = (Fintype.card U : ℝ) / (2*M) from inv_div _ _] at h
    exact h
  · have h := marg_dom h₃
    rw [marg_add, marg_right, marg_left, marg_smul] at h
    have h' : Dom (marg R) D := by
      apply Dom.of_psd
      unfold D
      rw [add_sub_cancel_left]
      exact PosSemidef.one.smul ht'.le
    have h'' := sylvester (marg_psd hf) hd (h.trans (h'.scale hp.le))
    refine tilt_of_marg (Real.sqrt_nonneg _) ?_
    have h4 := ((marg_dom h₂).trans h'').scale (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
    rw [smul_smul, show (Fintype.card U : ℝ) * (r / 2) = M from by
      have hpos : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hu
      unfold r
      field_simp] at h4
    rw [Real.sq_sqrt hm.le]
    exact h4

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Register
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def regroup (A : Matrix (U × Y × S) E ℝ) : Matrix ((U × Y) × S) E ℝ :=
  Matrix.of fun i j => A (i.1.1,i.1.2,i.2) j

lemma regroup_op {A : Matrix (U × Y × S) E ℝ} {L : ℝ} (h : Op A L) :
    Op (regroup A) L := by
  have he : regroup A = push (Equiv.prodAssoc U Y S).symm * A := by
    ext i j
    rw [push_mul_apply]
    rfl
  rw [he]
  exact (Op.push (Equiv.prodAssoc U Y S).symm.injective).on_left h

lemma regroup_trace [DecidableEq U] (A : Matrix (U × Y × S) E ℝ)
    (D : Mat Y) (Q : Mat S) :
    (regroup A * (regroup A)ᵀ * (((1 : Mat U) ⊗ₖ D) ⊗ₖ Q)).trace =
    (marg (A * Aᵀ) * (D ⊗ₖ Q)).trace := by
  rw [← trace_marg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.transpose_apply, regroup, Matrix.of_apply, kron_entry, mul_assoc]

omit [Fintype U] [Fintype Y] [Fintype S] in
lemma regroup_act (A : Matrix (U × Y × S) E ℝ) (v : E → ℝ) (u : U) (y : Y) (s : S) :
    (regroup A *ᵥ v) ((u,y),s) = (A *ᵥ v) (u,y,s) := rfl

lemma trace_tilt [DecidableEq U] {A : Matrix (U × Y × S) E ℝ}
    (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    (s : Signal μ S) {D : Mat Y} (hd : D.PosSemidef)
    (hu : 0 < Fintype.card U) {a : ℝ} (ha : 0 ≤ a)
    {G : Mat (U × Y)} (hg : G.PosSemidef)
    (hdom : Dom G (a • ((1 : Mat U) ⊗ₖ D))) :
    (regroup A * (regroup A)ᵀ * (G ⊗ₖ second μ s.v)).trace ≤
      a * (D.trace / Fintype.card U) := by
  have hp : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hu
  have hs := second_psd μ s.v
  have hw : (second μ s.v).trace = 1 := s.ensemble.state.tr
  have ht' := (marg_of_tilt ht).pair (kron_psd hd hs)
  rw [trace_mul_comm, trace_mul_comm (D ⊗ₖ _), Matrix.smul_mul, Matrix.smul_mul,
    trace_smul, trace_smul, one_pow, Matrix.one_mul, trace_kronecker,
    smul_eq_mul, smul_eq_mul, hw, mul_one, one_mul] at ht'
  have h₁ := kron_dom hg hs ((kron_psd PosSemidef.one hd).smul ha)
    hs hdom (Dom.refl _)
  have h₂ := h₁.pair (gram_psd (regroup A)ᵀ)
  rw [transpose_transpose, trace_mul_comm, trace_mul_comm (_ ⊗ₖ second μ s.v),
    Matrix.smul_kronecker, Matrix.mul_smul, trace_smul, smul_eq_mul, regroup_trace] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact ht')) ha)

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Diffuse
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K e D τ : ℝ} {m : ℕ} {s : Signal μ S} {f : X → E → ℝ}
  {A : Matrix (U × Y × S) E ℝ}

structure Program (U Y : Type) [Fintype U] [Fintype Y] (s : Signal μ S)
    (f : X → E → ℝ) (K e D : ℝ) (m : ℕ) : Prop where
  mark : 0 < Fintype.card U
  base : 2 ≤ K
  rate : 0 < e
  large : 25000/e ≤ log K
  exponent : 1 ≤ D
  power : 2 ≤ K^(e/4)
  copies : 1 ≤ m
  scale : TangentStates.exponent D ≤ log (K^(e/4))
  data : (Fintype.card (Option (U × Y)) : ℝ) ≤ (K^(e/4))^D
  aux : (Fintype.card S : ℝ) ≤ (K^(e/4))^(D*m)
  bounded : Bdd μ f 1
  scalar : Scalar μ K e (fun x => prodVec (f x) (s.v x))
  mixed : Mixed μ K e f s.v

def observe (A : Matrix (U × Y × S) E ℝ) (s : Signal μ S) (f : X → E → ℝ) :=
  coherent (regroup A) s.v f

lemma Program.bdd (p : Program U Y s f K e D m) {L : ℝ} (ha : Op A L) :
    Bdd μ (observe A s f) L := coherent_bdd p.bounded (regroup_op ha)

lemma Program.input [DecidableEq U] [DecidableEq Y] (p : Program U Y s f K e D m)
    (ha : Op A 1) {C : Mat (U × Y)} (hc : Op C 1)
    (hb : Bdd μ (fun x => C *ᵥ observe A s f x) 1) :
    TangentStates.Input (complete hb) s D (K^(e/4)) m := by
  refine ⟨p.exponent,p.power,p.copies,p.scale,p.data,p.aux,
    complete_cap p.base p.rate p.large hb ?_ ?_⟩
  · exact hc.scalar (coherent_scalar p.scalar (regroup_op ha))
  · intro y hy
    have h := coherent_first p.mixed (regroup_op ha) (Cᵀ *ᵥ y)
      (by simpa only [mul_one] using hc.transpose.eval hy)
    simpa only [mv_dot Cᵀ,transpose_transpose,dotProduct_comm _ y, observe] using h

lemma Program.energy [DecidableEq U] [DecidableEq Y] [DecidableEq S]
    (p : Program U Y s f K e D m)
    (ha : Op A 1) (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    {C : Mat (U × Y)} (hc : Contractive C)
    {Q : Mat Y} (hq : Q.PosSemidef) {a : ℝ} (h0 : 0 ≤ a)
    (hd : Dom (C * second μ (observe A s f) * Cᵀ) (a • ((1 : Mat U) ⊗ₖ Q)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : a * (Q.trace / Fintype.card U) ≤ 1 / price m D δ) :
    rms μ (fun x => C *ᵥ observe A s f x) ^ 2 ≤ √(4 * δ) := by
  let M := regroup A
  let z x := C *ᵥ observe A s f x
  let r x := Mᵀ *ᵥ prodVec (z x) (s.v x)
  have hb : Bdd μ z 1 :=
    fun x hx => by simpa only [one_mul] using (op_effect hc).eval (p.bdd ha x hx)
  have hi := p.input ha (op_effect hc) hb
  have h₁ : (M * Mᵀ * (second μ z ⊗ₖ second μ s.v)).trace ≤ 1 / price m D δ := by
    refine (trace_tilt ht s hq p.mark h0 (second_psd μ z) ?_).trans hp
    exact (second_map μ (observe A s f) C).symm ▸ hd
  have h₂ : Contractive (M * Mᵀ) := by
    have h := (regroup_op ha).transpose.small
    have h' : Contractive (Mᵀᵀ * Mᵀ) := of_dom_one (gram_psd _) (by
      intro v
      rw [quad_gram,quad_one]
      exact h v)
    rwa [transpose_transpose] at h'
  have h₃ := nonunit_rare s hb hi hδ hδ' h₂ h₁
  have h₄ : rms μ r ≤ √(4 * δ) := by
    apply Real.sqrt_le_sqrt
    simpa only [r, vnorm_sq, ← quad_gram, transpose_transpose] using h₃
  have h₅ := (le_abs_self _).trans (rms_cs μ r f)
  have h₆ := (mul_le_of_le_one_right (rms_nn μ r) (rms_le zero_le_one p.bounded)).trans h₄
  rw [rms_dot]
  refine le_trans ?_ (h₅.trans h₆)
  refine μ.E_mono fun x _ => ?_
  have hg : z x ⬝ᵥ z x ≤ z x ⬝ᵥ observe A s f x := by
    have h := effect_sq hc (observe A s f x)
    rw [quad_gram, PowersEntropy.quad,dotProduct_comm (observe A s f x)] at h
    exact h
  refine hg.trans_eq ?_
  unfold r
  change z x ⬝ᵥ contract (s.v x) (M *ᵥ f x) = _
  rw [← mv_dot M, contract_dot]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Compression
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K e D τ : ℝ} {m : ℕ} {s : Signal μ S} {f : X → E → ℝ}
  {A : Matrix (U × Y × S) E ℝ}

def cost (m : ℕ) (D τ : ℝ) := price m D (τ^4/4)

lemma cost_pos (hm : 1 ≤ m) (hτ : 0 < τ) : 0 < cost m D τ := by
  unfold cost price
  positivity

lemma recover {r : ℝ} (hτ : 0 < τ) (h : r ^ 2 ≤ √(4 * (τ ^ 4 / 4))) : r ≤ τ := by
  rw [show 4 * (τ ^ 4 / 4) = (τ^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)] at h
  exact le_of_sq_le_sq h hτ.le

lemma Program.marginal (p : Program U Y s f K e D m)
    (ha : Op A 1) (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    (hτ : 0 < τ) (hl : τ ≤ 1) :
    ∃ C : Mat (U × Y), Admissible C (√(cost m D τ)) ∧
      rms μ (fun x => observe A s f x - C *ᵥ observe A s f x) ≤ τ := by
  have hp := cost_pos (D := D) p.copies hτ
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast p.mark
  have hb := (p.bdd ha).trace_second
  rw [one_pow] at hb
  obtain ⟨C,Q,hc,hq,hq',hd,hv⟩ := marginal_filter (second_psd μ _) hb p.mark hp
  refine ⟨1-C,hv,?_⟩
  simp only [sub_mulVec,one_mulVec,sub_sub_cancel]
  apply recover hτ
  refine p.energy ha ht hc hq (by positivity) hd (by positivity) ?_ ?_
  · linarith [pow_le_one₀ hτ.le hl (n := 4)]
  · change _ ≤ 1 / cost m D τ
    field_simp
    linarith

lemma compress_empty [IsEmpty Y] (f : X → Y → ℝ) {r : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) :
    Compressed μ f r τ := by
  refine ⟨Y,inferInstance,1,by simpa using hr,by simp,?_⟩
  simpa [rms,Law.E_const] using hτ

lemma Program.rank (p : Program U Y s f K e D m)
    (ha : Op A 1) (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    (hτ : 0 < τ) (hl : τ ≤ 1) :
    Compressed μ (observe A s f) (cost m D τ * Fintype.card Y / Fintype.card U) τ := by
  have hp := cost_pos (D := D) p.copies hτ
  have hu : 0 < (Fintype.card U : ℝ) := by exact_mod_cast p.mark
  cases isEmpty_or_nonempty Y
  · exact compress_empty _ (by positivity) hτ.le
  let N := cost m D τ * Fintype.card Y / (Fintype.card U : ℝ)
  have hn : 0 < N := by unfold N; positivity
  let R := Spectrum.make μ (observe A s f)
  let t := univ.filter fun i => N⁻¹ < R.mass i
  have hcard := R.card_le t hn (fun i hi => (mem_filter.mp hi).2.le) (p.bdd ha)
  let C := R.proj tᶜ
  have hc : Contractive C := contractive_of_projection (R.proj_symm _) (R.proj_square _)
  have hs : Spread μ (fun x => C *ᵥ observe A s f x) N⁻¹ := by
    apply R.proj_spread _ (by positivity)
    exact fun i hi => le_of_not_gt (fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hd := spread_iff.mp hs
  rw [second_map] at hd
  have hd' : Dom (C * second μ (observe A s f) * Cᵀ)
      (N⁻¹ • ((1 : Mat U) ⊗ₖ (1 : Mat Y))) := by
    rw [one_kronecker_one]
    convert hd using 1
    ext i j
    simp [Matrix.one_apply]
  have he := p.energy ha ht hc PosSemidef.one (by positivity) hd'
    (show 0 < τ^4/4 by positivity) (by linarith [pow_le_one₀ hτ.le hl (n := 4)])
  have hbound : N⁻¹ * ((1 : Mat Y).trace / Fintype.card U) ≤ 1 / cost m D τ := by
    rw [trace_one]
    unfold N
    field_simp
    exact le_rfl
  have herr := recover hτ (he hbound)
  refine ⟨t, inferInstance, R.basis t,hcard,?_,?_⟩
  · convert R.orth t using 1
    ext i j
    simp [Matrix.one_apply]
  unfold C at herr
  have he' : R.proj tᶜ = 1 - R.proj t := by
    convert R.proj_compl t using 1
    · congr 1
      ext
      simp
    · ext
      simp [Matrix.one_apply]
  rw [he'] at herr
  simp only [sub_mulVec,one_mulVec,R.proj_apply] at herr
  exact herr

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Scaled
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K e D τ L R δ : ℝ} {m : ℕ} {s : Signal μ S} {f : X → E → ℝ}
  {A : Matrix (U × Y × S) E ℝ}

omit [Fintype X] [Fintype U] [Fintype Y] [Fintype S] [Fintype E] in
lemma tilt_scale (b : ℝ) (A : Matrix (U × Y) E ℝ) :
    tilt (b • A) = b • tilt A := by ext; rfl

omit [Fintype U] [Fintype Y] in
lemma observe_scale (b : ℝ) (A : Matrix (U × Y × S) E ℝ) (s : Signal μ S) (f : X → E → ℝ) :
    observe (b • A) s f = fun x => b • observe A s f x := by
  ext x i
  simp only [observe, coherent, contract, regroup, mulVec, dotProduct, of_apply,
    Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Admissible.mono {A : Matrix (U × Y) E ℝ} (h : Admissible A L) (hh : L ≤ R) :
    Admissible A R := ⟨h.1,h.2.mono hh⟩

lemma Compressed.mono {f : X → Y → ℝ} (h : Compressed μ f L τ)
    (hr : L ≤ R) (hd : τ ≤ δ) : Compressed μ f R δ := by
  obtain ⟨I,i,A,hc,ha,ht⟩ := h
  exact ⟨I,i,A,hc.trans hr,ha,ht.trans hd⟩

lemma unscale {g : X → Y → ℝ} (hl : 0 < L)
    (h : rms μ (fun x => L⁻¹ • g x) ≤ τ) :
    rms μ g ≤ L*τ := by
  rw [rms_smul,abs_of_pos (by positivity),inv_mul_le_iff₀ hl] at h
  exact h

lemma Compressed.unscale {g : X → Y → ℝ} (hl : 0 < L)
    (h : Compressed μ (fun x => L⁻¹ • g x) R τ) :
    Compressed μ g R (L*τ) := by
  obtain ⟨I,i,B,hc,hb,ht⟩ := h
  refine ⟨I,i,B,hc,hb,TangentQuantum.unscale hl ?_⟩
  simpa only [Matrix.mulVec_smul,smul_sub] using ht

lemma scaled_pair (hl : 0 < L) (ha : Op A L) (ht : Op (√(Fintype.card U : ℝ) • tilt A) L) :
    Op (L⁻¹ • A) 1 ∧ Op (√(Fintype.card U : ℝ) • tilt (L⁻¹ • A)) 1 := by
  have hh : 0 ≤ L⁻¹ := by positivity
  have h₁ := ha.scale hh
  have h₂ := ht.scale hh
  rw [inv_mul_cancel₀ hl.ne'] at h₁ h₂
  rw [tilt_scale, smul_comm]
  exact ⟨h₁,h₂⟩

lemma Program.compress (p : Program U Y s f K e D m)
    (hl : 0 < L) (ha : Op A L) (ht : Op (√(Fintype.card U : ℝ) • tilt A) L)
    (hτ : 0 < τ) (htl : τ ≤ 1) :
    Compressed μ (observe A s f) (cost m D τ * Fintype.card Y / Fintype.card U) (L*τ) := by
  obtain ⟨h₁,h₂⟩ := scaled_pair hl ha ht
  apply Compressed.unscale hl
  rw [← observe_scale]
  exact p.rank h₁ h₂ hτ htl

lemma Program.approx (p : Program U Y s f K e D m)
    (hl : 0 < L) (ha : Op A L) (ht : Op (√(Fintype.card U : ℝ) • tilt A) L)
    (hτ : 0 < τ) (htl : τ ≤ 1) :
    ∃ C : Mat (U × Y), Admissible C (√(cost m D τ)) ∧
      rms μ (fun x => observe A s f x - C *ᵥ observe A s f x) ≤ L*τ := by
  obtain ⟨h₁,h₂⟩ := scaled_pair hl ha ht
  obtain ⟨C,hc,hb⟩ := p.marginal h₁ h₂ hτ htl
  refine ⟨C,hc,unscale hl ?_⟩
  simpa only [observe_scale,Matrix.mulVec_smul,smul_sub] using hb

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Transport
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def attach (B : Matrix (U × V) E ℝ) (S : Type) [Fintype S] [DecidableEq S] :
    Matrix (U × V × S) (E × S) ℝ :=
  push (Equiv.prodAssoc U V S) * (B ⊗ₖ (1 : Mat S))

def after [DecidableEq U] (A : Matrix Y V ℝ) (B : Matrix (U × V) E ℝ) :
    Matrix (U × Y) E ℝ := ((1 : Mat U) ⊗ₖ A) * B

variable {T L : ℝ} {B : Matrix (U × V) E ℝ}

lemma attach_op (S : Type) [Fintype S] [DecidableEq S] (h : Op B L) :
    Op (attach B S) L := by
  unfold attach
  simpa only [mul_one] using
    (Op.push (Equiv.prodAssoc U V S).injective).on_left (h.kron (Op.one S))

lemma attach_tilt (S : Type) [Fintype S] [DecidableEq S] (B : Matrix (U × V) E ℝ) :
    tilt (attach B S) =
    (tilt B ⊗ₖ (1 : Mat S)) * push (Equiv.prodAssoc U E S).symm := by
  ext i j
  rw [mul_push_apply, kron_entry]
  simp only [tilt, attach, Matrix.of_apply, push_mul_apply, kron_entry]
  rfl

lemma attach_bound (S : Type) [Fintype S] [DecidableEq S]
    (h : Op (√(Fintype.card U : ℝ) • tilt B) T) :
    Op (√(Fintype.card U : ℝ) • tilt (attach B S)) T := by
  rw [attach_tilt, ← Matrix.smul_mul, ← Matrix.smul_kronecker]
  simpa only [mul_one] using (h.kron (Op.one S)).on_right
    (Op.push (Equiv.prodAssoc U E S).symm.injective)

lemma attach_apply [DecidableEq S] (B : Matrix (U × V) E ℝ) (v : E → ℝ) (s : S → ℝ)
    (i : U × V × S) :
    (attach B S *ᵥ prodVec v s) i = (B *ᵥ v) (i.1,i.2.1) * s i.2.2 := by
  rw [attach, ← mulVec_mulVec, push_apply, kron_prodVec, one_mulVec]
  rfl

lemma after_op [DecidableEq U] {A : Matrix Y V ℝ} (ha : Op A L) (hb : Op B T) :
    Op (after A B) (L*T) := by
  simpa only [after, one_mul] using ((Op.one U).kron ha).comp hb

omit [Fintype Y] [Fintype E] in
lemma after_tilt [DecidableEq U] (A : Matrix Y V ℝ) (B : Matrix (U × V) E ℝ) :
    tilt (after A B) = A * tilt B := by
  ext i j
  simp [after,tilt,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

lemma after_bound [DecidableEq U] {A : Matrix Y V ℝ} (ha : Op A L)
    (hb : Op (√(Fintype.card U : ℝ) • tilt B) T) :
    Op (√(Fintype.card U : ℝ) • tilt (after A B)) (L*T) := by
  rw [after_tilt, ← Matrix.mul_smul]
  exact ha.comp hb

omit [Fintype Y] in
lemma after_apply [DecidableEq U] (A : Matrix Y V ℝ) (B : Matrix (U × V) E ℝ)
    (v : E → ℝ) (i : U × Y) :
    (after A B *ᵥ v) i = ∑ j, A i.2 j * (B *ᵥ v) (i.1,j) := by
  rw [after, ← mulVec_mulVec]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

omit [Fintype Y] in
lemma rotation_observe [DecidableEq S] [DecidableEq U] (s : Signal μ S)
    (v : X → E → ℝ) (B : Matrix (U × V) E ℝ) (A : Matrix (Y × S) (V × S) ℝ) :
    rotation A s.v (fun x => B *ᵥ v x) =
      observe (after A (attach B S)) s (fun x => prodVec (v x) (s.v x)) := by
  ext x i
  rcases i with ⟨u,y⟩
  simp only [rotation, observe, coherent, contract, regroup_act, after_apply,
    Fintype.sum_prod_type, attach_apply, mul_assoc]

end LogRank.TangentQuantum
end

-- LogRank.TangentOptimize.Move
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {L R : ℝ}

def marked (U : Type) [Fintype U] (A : Matrix Y Z ℝ) := (1 : Mat U) ⊗ₖ A

lemma marked_op (U : Type) [Fintype U] {A : Matrix Y Z ℝ} (ha : Op A L) :
    Op (marked U A) L := by
  simpa only [marked,one_mul] using (Op.one U).kron ha

omit [Fintype X] [Fintype Y] in
lemma lift_apply (A : Matrix Y Z ℝ) (z : X → U × Z → ℝ) (x : X) :
    liftField A z x = marked U A *ᵥ z x := by
  ext i
  simp [liftField,marked,mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    ite_mul]

omit [Fintype X] [Fintype Y] in
lemma move_apply (A : X → Matrix Y Z ℝ) (z : X → U × Z → ℝ) (x : X) :
    move A z x = marked U (A x) *ᵥ z x := lift_apply _ _ _

lemma move_bdd {A : X → Matrix Y Z ℝ} {z : X → U × Z → ℝ}
    (ha : ∀ x, 0 < μ x → Op (A x) L) (hz : Bdd μ z R) : Bdd μ (move A z) (L*R) := by
  intro x hx
  rw [move_apply]
  exact (marked_op U (ha _ hx)).eval (hz _ hx)

lemma lift_bdd {A : Matrix Y Z ℝ} {z : X → U × Z → ℝ}
    (ha : Op A L) (hz : Bdd μ z R) : Bdd μ (liftField A z) (L*R) :=
  move_bdd (A := fun _ => A) (fun _ _ => ha) hz

omit [Fintype X] [Fintype U] [Fintype Y] in
lemma lift_sub {A : Matrix Y Z ℝ} (z w : X → U × Z → ℝ) :
    liftField A (fun x => z x - w x) = fun x => liftField A z x - liftField A w x := by
  ext x i
  simp [liftField,mul_sub,Finset.sum_sub_distrib]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Evaluate
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def evaluate (A : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) : Matrix Y Z ℝ :=
  (appendVec s)ᵀ * A * appendVec s

lemma evaluate_apply (A : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) (v : Z → ℝ) :
    evaluate A s *ᵥ v = contract s (A *ᵥ prodVec v s) := by
  rw [evaluate,← mulVec_mulVec, ← mulVec_mulVec,appendVec_mul,contract_append]
  rfl

lemma evaluate_op {A : Matrix (Y × S) (Z × S) ℝ} {s : S → ℝ} {L : ℝ}
    (hA : Op A L) (hs : vnorm s = 1) : Op (evaluate A s) L := by
  refine ⟨hA.nn,fun v => ?_⟩
  rw [evaluate_apply]
  refine (contract_norm _ _).trans ?_
  rw [hs,one_mul]
  exact (hA.apply _).trans_eq (by rw [vnorm_prod,hs,mul_one])

omit [Fintype X] [Fintype U] in
lemma rotation_eval (A : Matrix (Y × S) (Z × S) ℝ) (s : X → S → ℝ) (z : X → U × Z → ℝ) :
    rotation A s z = move (fun x => evaluate A (s x)) z := by
  ext x i
  have hh := evaluate_apply A (s x) (fun v => z x (i.1,v))
  change _ = (evaluate A (s x) *ᵥ (fun v => z x (i.1,v))) i.2
  rw [hh]
  simp only [rotation,contract,mulVec,dotProduct,Fintype.sum_prod_type,prodVec,mul_assoc]

omit [Fintype Y] in
lemma contract_prod {s : S → ℝ} (hs : s ⬝ᵥ s = 1) (v : Y → ℝ) :
    contract s (prodVec v s) = v := by
  ext i
  unfold dotProduct at hs
  simp only [contract,prodVec,mul_left_comm (s _) (v i),← Finset.mul_sum,hs,mul_one]

lemma evaluate_const [DecidableEq S] (A : Matrix Y Z ℝ) {s : S → ℝ} (hs : s ⬝ᵥ s = 1) :
    evaluate (A ⊗ₖ (1 : Mat S)) s = A := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,kron_prodVec,one_mulVec,contract_prod hs]

lemma evaluate_left [DecidableEq S] (A : Matrix V Y ℝ) (B : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) :
    evaluate ((A ⊗ₖ (1 : Mat S)) * B) s = A * evaluate B s := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,← mulVec_mulVec, contract_map, ← mulVec_mulVec,evaluate_apply]

omit [Fintype X] [Fintype V] [Fintype U] in
lemma lift_move (A : Matrix V Y ℝ) (B : X → Matrix Y Z ℝ) (z : X → U × Z → ℝ) :
    liftField A (move B z) = move (fun x => A * B x) z := by
  ext x i
  change (A *ᵥ (B x *ᵥ fun v => z x (i.1,v))) i.2 = ((A * B x) *ᵥ fun v => z x (i.1,v)) i.2
  rw [mulVec_mulVec]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Certificate
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K M M' L δ δ' : ℝ} {ν : Law X} {z : X → U × Z → ℝ}

lemma seed_norm (X U : Type) [Fintype U] (hu : 0 < Fintype.card U) (x : X) :
    vnorm (seed X U x) = 1 := by
  have hp : 0 < (Fintype.card U:ℝ) := Nat.cast_pos.mpr hu
  rw [vnorm]
  simp only [seed,dotProduct,Fintype.sum_prod_type,ite_mul,zero_mul,mul_ite,mul_zero,
    ite_true,Finset.sum_ite_eq,mem_univ,sum_const,card_univ,nsmul_eq_mul]
  rw [← sq,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne',Real.sqrt_one]

omit [Fintype X] [Fintype U] in
lemma move_id (z : X → U × Z → ℝ) :
    move (fun _ => (1 : Mat Z)) z = z := by
  ext x i
  change ((1 : Mat Z) *ᵥ (fun v => z x (i.1,v))) i.2 = _
  rw [one_mulVec]

def unitSignal (μ : Law X) : Signal μ Unit :=
  ⟨fun _ _ => 1, fun _ _ => by simp [dotProduct]⟩

lemma Certificate.start (X U : Type) [Fintype X] [Fintype U] (μ : Law X)
    {K : ℝ} (hk : 2 ≤ K) (hu : 0 < Fintype.card U) : Certificate μ (seed X U) K 2 := by
  refine ⟨hk,le_rfl,fun x _ => (seed_norm X U hu x).le.trans (by norm_num),fun δ hd _ => ?_⟩
  let s := unitSignal μ
  refine ⟨Unit,_,s,(1 : Mat U) ⊗ₖ (1 : Mat Unit),?_,?_,?_⟩
  · rw [Fintype.card_unit,Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by positivity)
  · exact ((Op.one U).kron (Op.one Unit)).mono (by norm_num)
  · intro x hx
    rw [rotation_eval]
    simp only [move,evaluate_const _ (s.unit _ hx)]
    change vnorm (seed X U x - move (fun _ => (1 : Mat U)) (seed X U) x) ≤ δ
    rw [move_id,sub_self,vnorm_zero]
    exact hd.le

lemma Certificate.restrict (h : Certificate μ z K M) (hν : ν.AC μ) : Certificate ν z K M := by
  refine ⟨h.1,h.2.1,fun x hx => h.2.2.1 x (hν x hx),fun δ hd hd' => ?_⟩
  obtain ⟨S,i,s,A,hc,ha,hb⟩ := h.2.2.2 δ hd hd'
  exact ⟨S,i,⟨s.v,fun x hx => s.unit x (hν x hx)⟩,A,hc,ha,fun x hx => hb x (hν x hx)⟩

lemma Certificate.mono (h : Certificate μ z K M) (hM : M ≤ M') : Certificate μ z K M' := by
  refine ⟨h.1,h.2.1.trans hM,h.2.2.1.mono hM,fun δ hd hd' => ?_⟩
  obtain ⟨S,i,s,A,hc,ha,hb⟩ := h.2.2.2 δ hd hd'
  exact ⟨S,i,s,A,hc.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [h.1])
    (div_le_div_of_nonneg_right hM hd.le)),ha.mono hM,hb⟩

lemma Certificate.fixed {A : Matrix Y Z ℝ} (h : Certificate μ z K M)
    (hl : 1 ≤ L) (ha : Op A L) : Certificate μ (liftField A z) K (L*M) := by
  have hm := h.2.1
  have hp : 0 < L := zero_lt_one.trans_le hl
  refine ⟨h.1,hm.trans (le_mul_of_one_le_left (by linarith) hl),lift_bdd ha h.2.2.1,
    fun δ hd hd' => ?_⟩
  obtain ⟨S,i,s,B,hc,hb,he⟩ := h.2.2.2 (δ/L) (by positivity)
    (div_le_one_of_le₀ (hd'.trans hl) hp.le)
  have hc' : M/(δ/L) = L*M/δ := by field_simp
  rw [hc'] at hc
  have ho := (ha.kron (Op.one S)).comp hb
  rw [mul_one] at ho
  refine ⟨S,i,s,_,hc,ho,?_⟩
  have hh := lift_bdd ha he
  rw [lift_sub,rotation_eval,lift_move,mul_div_cancel₀ _ hp.ne'] at hh
  simp only [rotation_eval,evaluate_left]
  exact hh

lemma Almost.restrict (h : Almost μ z M δ) (hν : ν.AC μ) : Almost ν z M δ := by
  obtain ⟨A,ha,hb⟩ := h
  exact ⟨A,ha,fun x hx => hb x (hν x hx)⟩

lemma Almost.mono (h : Almost μ z M δ) (hM : M ≤ M') (hd : δ ≤ δ') :
    Almost μ z M' δ' := by
  obtain ⟨A,ha,hb⟩ := h
  exact ⟨A,ha.mono hM,hb.mono hd⟩

end LogRank.TangentOptimize
end

-- LogRank.TangentCoarse.Batch
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize

structure Batch (α : Type 1) where
  I : Type
  [fin : Fintype I]
  get : I → α

instance {α : Type 1} (obj : Batch α) : Fintype obj.I := obj.fin

namespace Batch
variable {α : Type 1}

abbrev empty (α : Type 1) : Batch α := ⟨Empty,Empty.elim⟩
abbrev push (b : Batch α) (x : α) : Batch α := ⟨Option b.I,fun i => i.elim x b.get⟩
abbrev join (b b' : Batch α) : Batch α := ⟨b.I ⊕ b'.I,Sum.elim b.get b'.get⟩
def count (b : Batch α) : ℝ := Fintype.card b.I
def All (b : Batch α) (P : α → Prop) : Prop := ∀ i, P (b.get i)

lemma count_push (b : Batch α) (x : α) : (b.push x).count = b.count + 1 := by
  simp [push,count]

lemma count_join (b b' : Batch α) : (b.join b').count = b.count + b'.count := by
  simp [join,count]

lemma all_push {b : Batch α} {x : α} {P : α → Prop} :
    (b.push x).All P ↔ P x ∧ b.All P := by
  constructor
  · exact fun h => ⟨h none,fun i => h (some i)⟩
  · rintro ⟨h,h'⟩ (_|i)
    · exact h
    · exact h' i

lemma all_join {b b' : Batch α} {P : α → Prop} :
    (b.join b').All P ↔ b.All P ∧ b'.All P := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  · rintro ⟨h,h'⟩ (i|i)
    · exact h i
    · exact h' i

lemma All.imp {b : Batch α} {P Q : α → Prop} (h : b.All P) (g : ∀ x, P x → Q x) :
    b.All Q := fun i => g _ (h i)

end Batch

structure Slot (X : Type) where
  Y : Type
  [fin : Fintype Y]
  v : X → Y → ℝ

structure Probe (X U : Type) where
  Y : Type
  [fin : Fintype Y]
  z : X → U × Y → ℝ

instance {X : Type} (obj : Slot X) : Fintype obj.Y := obj.fin
instance {X U : Type} (obj : Probe X U) : Fintype obj.Y := obj.fin

variable {X U Y P : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype P]
    {μ ν : Law X} {N K M b T δ : ℝ}

def Slot.Valid (μ : Law X) (N : ℝ) (e : Slot X) : Prop :=
  Bdd μ e.v 1 ∧ (Fintype.card e.Y:ℝ) ≤ N

def Slot.Read (μ : Law X) (p : X → P → ℝ) (b : ℝ) (e : Slot X) : Prop := Named μ p e.v b

def Probe.Valid (μ : Law X) (K N M : ℝ) (z : Probe X U) : Prop :=
  Certificate μ z.z K M ∧ (Fintype.card z.Y:ℝ) ≤ N

def Probe.Ready (μ : Law X) (T δ : ℝ) (z : Probe X U) : Prop := Almost μ z.z T δ

lemma Slot.Valid.restrict {e : Slot X} (h : e.Valid μ N) (hν : ν.AC μ) : e.Valid ν N :=
  ⟨fun x hx => h.1 x (hν x hx),h.2⟩

lemma Slot.Read.restrict {e : Slot X} {v : X → P → ℝ}
    (h : e.Read μ v b) (hν : ν.AC μ) : e.Read ν v b := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,hA,fun x hx => he x (hν x hx)⟩

lemma Probe.Valid.mono {e : Probe X U} {M' : ℝ}
    (h : e.Valid μ K N M) (hM : M ≤ M') : e.Valid μ K N M' :=
  ⟨h.1.mono hM,h.2⟩

lemma Probe.Ready.restrict {e : Probe X U} (h : e.Ready μ T δ)
    (hν : ν.AC μ) : e.Ready ν T δ := (show Almost μ e.z T δ from h).restrict hν

namespace Batch
variable {F : Batch (Slot X)}

lemma dimension (F : Batch (Slot X)) (h : F.All (Slot.Valid μ N)) :
    (Fintype.card (ScaleTransfer.Packed fun i => (F.get i).Y):ℝ) ≤ 2 + F.count*N := by
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_sigma,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_sum]
  refine add_le_add le_rfl ?_
  simpa [count] using
    (sum_le_sum (s := univ) (fun i _ => (h i).2) :
      ∑ i, (Fintype.card (F.get i).Y:ℝ) ≤ ∑ _ : F.I, N)

lemma named_read (p : Signal μ P) (e : Y ↪ P) (hb : √(packedEnergy F.I) ≤ b)
    {v : X → Y → ℝ} (h : ∀ x, v x = √(packedEnergy F.I) • (p.v x ∘ e)) :
    Named μ p.v v b := by
  refine ⟨_,((Op.of_small (read_small e)).scale (sqrt_nonneg _)).mono
    ((mul_one _).le.trans hb),fun x _ => ?_⟩
  rw [smul_mulVec,read_apply,h]

theorem program (F : Batch (Slot X)) (h : F.All (Slot.Valid μ N))
    (hb : 4*(2 + F.count) ≤ b) :
    ∃ (P : Type) (_ : Fintype P) (p : Signal μ P),
      0 < Fintype.card P ∧ (Fintype.card P:ℝ) ≤ 2+F.count*N ∧
      Named μ p.v (fun _ (_ : Unit) => 1) b ∧ F.All (Slot.Read μ p.v b) := by
  let A : F.I → Type := fun i => (F.get i).Y
  let f : ∀ i, X → A i → ℝ := fun i => (F.get i).v
  have hL := energy_pos F.I
  let p : Signal μ (ScaleTransfer.Packed A) := {
    v := fun x => (√(packedEnergy F.I))⁻¹ • pack f x
    unit := by
      intro x hx
      rw [dot_scale, inv_pow, sq_sqrt hL.le, pack_size (fun i =>
        ((h i).1 x hx).trans (by norm_num)), inv_mul_cancel₀ hL.ne'] }
  have hs (x : X) : √(packedEnergy F.I) • p.v x = pack f x :=
    smul_inv_smul₀ (sqrt_pos.mpr hL).ne' _
  have hb' : √(packedEnergy F.I) ≤ b := by
    refine le_trans ?_ (show packedEnergy F.I ≤ b from hb)
    apply sqrt_le_iff.mpr
    refine ⟨hL.le,le_self_pow₀ ?_ (by decide)⟩
    unfold packedEnergy
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card F.I)]
  refine ⟨ScaleTransfer.Packed A,inferInstance,p,?_,F.dimension h,?_,?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨Sum.inl true⟩
  · exact named_read p (constSlot A) hb' (fun x => funext fun j =>
      (congrFun (hs x) (constSlot A j)).symm)
  · intro i
    exact named_read p (slot A i) hb' (fun x => funext fun j =>
      (congrFun (hs x) (slot A i j)).symm)

end Batch
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Program
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m L : ℕ} {K D σ a : ℝ}
  {X U V P : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P]
  {μ ν ρ : Law X} {v : Signal μ V}

def Slot.Regular (ν : Law X) (K : ℝ) (e : Slot X) := Scalar ν K rate e.v

lemma Batch.regularize (F : Batch (Slot X)) (h : Regularization L)
    (hk : 2 ≤ K) (hd : 1 ≤ D) (hf : F.All (Slot.Valid μ (K^D)))
    (hsize : (2+log (2+F.count)+log (2*D)+1/rate)^L ≤ log K) :
    ∃ ν : Law X, Shift μ ν (K^(2*rate)) ∧ F.All (Slot.Regular ν K) := by
  obtain ⟨ν,hν,hc,_,_⟩ := h (V := fun i => (F.get i).Y) hk hd
    (by norm_num [rate] : 0 < rate) (by norm_num [rate] : rate < 2*rate)
    (by norm_num [rate]) (by rw [show 2*rate-rate = rate by ring]; exact hsize)
    (fun i => (hf i).2) μ (fun i => (F.get i).v)
      (fun i => (hf i).1.mono (by norm_num))
  exact ⟨ν,hν,hc⟩

def programSize (D m : ℝ) := 2+log 5+log (2*(2*((m+1)*(5*D))))+1/rate

lemma regularize_program (p : Plan t) (v : Signal μ V) (f : Signal μ P)
    (hv : (Fintype.card V:ℝ) ≤ p.K^p.D) (hf : (Fintype.card P:ℝ) ≤ p.K^(5*p.D))
    (hm : programSize p.D m ^ t.G ≤ log p.K) :
    ∃ ν : Law X, Shift μ ν (p.K^(2*rate)) ∧ Scalar ν p.K rate v.v ∧
      Scalar ν p.K rate (f.copies m).v ∧
      Scalar ν p.K rate ((f.copies m).prod (f.copies m)).v := by
  let D := ((m:ℝ)+1)*(5*p.D)
  have hd : p.D ≤ D :=
    le_trans (by linarith only [p.d0] : p.D ≤ 5*p.D)
      (le_mul_of_one_le_left (by linarith only [p.d0]) (by simp))
  have hd' := p.d1.trans hd
  have hd'' : p.K^D ≤ p.K^(2*D) := rpow_le_rpow_of_exponent_le p.k1 (by linarith)
  have hp := power_dim p.hk (by linarith only [p.d0]) hf (le_refl m)
  have hpair : (Fintype.card ((Fin m → P) × (Fin m → P)):ℝ) ≤ p.K^(2*D) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,rpow_add p.k0]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) hp
  let F := (((Batch.empty (Slot X)).push
    ⟨_,((f.copies m).prod (f.copies m)).v⟩).push ⟨_,(f.copies m).v⟩).push ⟨_,v.v⟩
  have hc : F.All (Slot.Valid μ (p.K^(2*D))) := by
    refine Batch.all_push.mpr ⟨⟨signal_bdd v,?_⟩,Batch.all_push.mpr
      ⟨⟨signal_bdd (f.copies m),hp.trans hd''⟩,Batch.all_push.mpr
        ⟨⟨signal_bdd _,hpair⟩,fun i => Empty.elim i⟩⟩⟩
    exact hv.trans ((rpow_le_rpow_of_exponent_le p.k1 hd).trans hd'')
  obtain ⟨ν,hν,hc⟩ := F.regularize t.reg p.hk (by linarith : 1 ≤ 2*D) hc (by
    have hcount : F.count = 3 := by
      unfold F
      rw [Batch.count_push,Batch.count_push,Batch.count_push]
      norm_num [Batch.count,Batch.empty]
    rw [hcount,show (2:ℝ)+3 = 5 by norm_num]
    exact hm)
  exact ⟨ν,hν,hc none,hc (some none),hc (some (some none))⟩

namespace Plan

lemma TerminalChecks.data {b : ℝ} (q : p.TerminalChecks) (hm : p.m₀ ≤ m)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hv : Ready v p.K p.D p.σ a (p.Q m))
    (hg : LowGap v m) (hν : Shift μ ν (p.K^(a-9*p.σ))) (f : Signal ν P)
    (hd : (Fintype.card P:ℝ) ≤ p.K^(5*p.D)) (hp : 0 < Fintype.card P)
    (hn : Named ν f.v v.v b) (hconst : Named ν f.v (fun _ (_ : Unit) => 1) b)
    (hc : Scalar ν p.K rate v.v) (hf : Scalar ν p.K rate (f.copies m).v)
    (hh : Scalar ν p.K rate ((f.copies m).prod (f.copies m)).v) :
    Data (restrictSignal v hν.change.ac) f p.K (5*p.D) rate (p.σ/10^5) b m := by
  exact ⟨hv.lower,hv.dim.trans (rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd])),
    hd,stable_dilute (v := v) q.slack ha ha' hv.iso hv.scalar hν,hn,hconst,hc,hf,hh,
    copiesAt m,copies_ge (p.hm.trans hm),q.entropy hm ha ha' hv hg hν hd hp⟩

def names (p : Plan t) := 10^8*(p.D+1)^2 + 2*(levels p.D:ℝ) + 20
def b (p : Plan t) := 4*(2+p.names)

lemma names_pos (p : Plan t) : 0 < p.names := by
  have hd := p.d0
  unfold names
  positivity

lemma b_one (p : Plan t) : 1 ≤ p.b := by
  unfold b
  linarith only [p.names_pos]

lemma program_bound (h : (2+p.names)*tiny p.K p.σ ≤ 1) (q : Slack p.K p.σ) :
    2+p.names*p.K^(4*p.D) ≤ p.K^(5*p.D) := by
  have hp := one_le_rpow p.k1 (by linarith only [p.hd] : 0 ≤ 4*p.D)
  exact le_trans (by linarith only [hp] : 2+p.names*p.K^(4*p.D) ≤ (2+p.names)*p.K^(4*p.D))
    (q.pay h (by linarith only [q.le,p.hd]))

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Optimize
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {t : Tools} {p : Plan t} {m i : ℕ} {a : ℝ}
  {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
  {μ ν ρ : Law X} {u : Signal μ U}
namespace Plan

structure Level (p : Plan t) (m : ℕ) : Prop where
  loop : p.Loop m
  precision : p.β ≤ 1/100
  opt : optSize p.K p.D p.J p.cap p.s p.β p.σ ^ t.N ≤ log p.K
  coeff : ∀ j, p.coeff m j ≤ p.cap
  marginal : ∀ j, 3*tiny p.K p.σ*p.price m j^12 ≤ p.marg
  room : ∀ j, p.price m j ^ 3 ≤ p.K^(0.0005:ℝ)

def Next (p : Plan t) (a : ℝ) (m : ℕ) (u : Signal μ U) : Prop :=
  ∃ (ν : Law X) (j : Index p.J) (Y : Type) (_ : Fintype Y)
      (y : X → Y → ℝ) (r : Route X U Y),
    Shift μ ν (p.K^(a-2*p.σ)) ∧ Target ν y p.K p.D p.δ (a-12*p.σ) ∧
    (Fintype.card Y:ℝ) ≤ p.markDim m (Fintype.card U) j ∧
    r.Valid ν u.v y p.K p.D p.penalty₀ p.R ((p.J:ℝ)*p.coeff m j) p.β

lemma inv_index {J : ℕ} (j : Index J) : 1/(j.val.val:ℝ) ≤ 1/2 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast j.property)

lemma Level.space (q : p.Level m) {d c : ℝ} (hd : 0 ≤ d)
    (hle : d ≤ p.K^c) (j : Index p.J) :
    p.markDim m d j ≤ p.K^(c*(1/(j.val.val:ℝ))+0.0005) := by
  rw [markDim,width,rpow_add p.k0,rpow_mul p.k0.le]
  have hn : 0 ≤ 1/(j.val.val:ℝ) := by positivity
  have hr := rpow_le_rpow hd hle hn
  rw [show p.price m j ^ 2 * (d ^ (1 / (j.val.val:ℝ)) * p.price m j) =
    d ^ (1 / (j.val.val:ℝ)) * p.price m j^3 by ring]
  exact mul_le_mul hr (q.room j) (pow_nonneg (zero_le_one.trans (p.price_ge q.loop.degree j)) _)
    (rpow_nonneg (rpow_nonneg p.k0.le _) _)

lemma Level.fits (q : p.Level m) (hu : Input u p.K p.D p.σ a)
    (j : Index p.J) : p.markDim m (Fintype.card U) j ≤ p.K^p.D := by
  refine (q.space (Nat.cast_nonneg _) hu.dim j).trans ?_
  exact rpow_le_rpow_of_exponent_le p.k1 (by
    linarith only [p.hd,mul_le_mul_of_nonneg_left (inv_index j) p.d0.le])

lemma Level.width (q : p.Level m)
    {h : History X U p.J} (hv : p.Account m ν u.v h i) (j : Index p.J) :
    (Fintype.card (h.p j).L:ℝ) ≤ p.markDim m (Fintype.card U) j := by
  have hp := zero_lt_one.trans_le (p.price_ge q.loop.degree j)
  exact (hv.groups j).dimL.trans (mul_le_mul_of_nonneg_right (hv.charged hp)
    (mul_nonneg (by positivity) hp.le))

lemma Level.companion (q : p.Level m) (hu : Input u p.K p.D p.σ a)
    {h : History X U p.J} (hv : p.Account m ν u.v h i) (j : Index p.J) :
    (Fintype.card (h.p j).R:ℝ) ≤ p.K^(3*p.D) := by
  have hp := zero_lt_one.trans_le (p.price_ge q.loop.degree j)
  have hw : 0 ≤ p.width m (Fintype.card U) j := mul_nonneg (by positivity) hp.le
  calc
    _ ≤ h.k j * p.companion m (Fintype.card U) j := (hv.groups j).dimR
    _ = (Fintype.card U:ℝ) * (h.k j*p.width m (Fintype.card U) j) := mul_left_comm _ _ _
    _ ≤ p.K^p.D * p.K^p.D := mul_le_mul hu.dim
      ((mul_le_mul_of_nonneg_right (hv.charged hp) hw).trans (q.fits hu j))
      (mul_nonneg (hv.groups j).nn hw) (rpow_nonneg p.k0.le _)
    _ ≤ _ := by
      rw [← rpow_add p.k0]
      exact rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd])

lemma Level.future (q : p.Level m) (hν : Shift μ ν (p.K^(a-2*p.σ)/2))
    (hρ : Change ν ρ (p.K^(a-12*p.σ+2*p.σ))) : Shift μ ρ (p.K^(a-2*p.σ)) := by
  refine hν.step hρ ?_
  have hh := q.loop.slack.pay (a := a-12*p.σ+2*p.σ) (c := a-2*p.σ)
    (by linarith only [q.loop.slack.lle] : 2*tiny p.K p.σ ≤ 1)
    (by linarith only [p.hσ])
  linarith only [hh]

set_option maxHeartbeats 700000 in
set_option maxRecDepth 4096 in
theorem Level.smaller (q : p.Level m) (hu : Input u p.K p.D p.σ a)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (h : p.Fitted a m u) : p.Next a m u := by
  obtain ⟨ν,b,i,hν,hb,ht⟩ := h
  have hs := q.loop.slack.le
  have hs' := p.hσ
  have hm := q.loop.degree
  have hp (j : Index p.J) := zero_lt_one.trans_le (p.price_ge hm j)
  have hd : p.K^p.D ≤ p.K^(3*p.D) :=
    rpow_le_rpow_of_exponent_le p.k1 (by linarith only [p.hd])
  have hdim (j : Index p.J) := (q.width hb j).trans ((q.fits hu j).trans hd)
  have hunit : ∀ x, 0 < ν x → vnorm (u.v x) = 1 := by
    intro x hx
    simp only [vnorm,u.unit x (hν.support hx),sqrt_one]
  have he (ρ : Law X) (hρ : Change ν ρ (p.K^(a-12*p.σ+2*p.σ))) (j : Index p.J) :
      External ρ u.v (b.maps (p.price m) j) p.marg := by
    refine hb.outerAux (hp j) q.loop.slack.lpos.le ?_ (q.marginal j)
    exact (hu.future q.loop.slack ha ha' (q.future hν hρ)).mono
      (pow_le_of_le_one q.loop.slack.lpos.le q.loop.slack.lone (by decide))
  obtain ⟨ρ,j,y,r,hρ,hy,hc,hl,hv,hr⟩ :=
    t.optimize u.v (b.maps (p.price m)) (b.lefts (p.price m)) (b.rights (p.price m))
      (p.coeff m) (μ := ν) (α := a-12*p.σ) p.hk p.d1 p.arity p.cap_one p.score_pos
      p.score_size p.β_pos q.precision (by linarith) (by linarith) p.hσ (by linarith)
      q.opt (hu.dim.trans hd) ((signal_bdd u).shift hν) hdim (q.companion hu hb)
      (p.coeff_mono hm) (p.coeff_ge hm) q.coeff (fun j => hb.op (hp j))
      (fun j => hb.left (hp j)) (fun j => hb.right (hp j)) (hb.score hp hunit ht) he
  have hw := q.width hb j
  refine ⟨ρ,j,(b.p j).L,inferInstance,y,r,q.future hν hρ,
    ⟨hw.trans (q.fits hu j),hy,hc,hl,?_⟩,hw,hr⟩
  exact le_trans (by nlinarith only [p.hδ,p.hδ']) hv

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentCoarse.Costs
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
namespace Plan
variable {t : Tools} (p : Plan t)

def normalizer := 2 + (lowerScale p.K p.D p.δ)⁻¹
def jump := p.normalizer * (2+p.penalty₀^2)
def complexity := p.jump*(1 + stepCost p.D p.R)
def amp (d : ℕ) := 2*p.jump^(d+1)
def measure (d : ℕ) := 4*p.complexity^(d+1)
def top := p.amp (levels p.D)
def M := p.measure (levels p.D) + (levels p.D:ℝ) + 2
def T := testBound p.K p.D p.M p.β t.N
def charge := 1/(1000*((levels p.D:ℝ)+1))
def credit (d : ℕ) := 0.04 - d*(2*p.charge)

lemma normalizer_ge : 2 ≤ p.normalizer :=
  le_add_of_nonneg_right (inv_nonneg.mpr (lowerScale_pos p.hk p.hd p.hδ).le)

lemma normalizer_one : 1 ≤ p.normalizer := by linarith only [p.normalizer_ge]

lemma jump_ge : p.normalizer ≤ p.jump :=
  le_mul_of_one_le_right (zero_le_one.trans p.normalizer_one)
    (by linarith only [sq_nonneg p.penalty₀])

lemma jump_one : 1 ≤ p.jump := p.normalizer_one.trans p.jump_ge

lemma step_nn : 0 ≤ stepCost p.D p.R := by
  unfold stepCost
  exact Even.pow_nonneg (by decide) _

lemma complexity_ge : p.jump ≤ p.complexity :=
  le_mul_of_one_le_right (zero_le_one.trans p.jump_one) (le_add_of_nonneg_right p.step_nn)

lemma complexity_one : 1 ≤ p.complexity := p.jump_one.trans p.complexity_ge

lemma amp_ge (d : ℕ) : 1 ≤ p.amp d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.jump_one)

lemma measure_ge (d : ℕ) : 1 ≤ p.measure d :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.complexity_one)

lemma amp_zero : 2*p.normalizer ≤ p.amp 0 := by
  simpa [amp] using mul_le_mul_of_nonneg_left p.jump_ge (by norm_num : (0:ℝ) ≤ 2)

lemma measure_zero : 4*p.normalizer ≤ p.measure 0 := by
  simpa [measure] using mul_le_mul_of_nonneg_left (p.jump_ge.trans p.complexity_ge)
    (by norm_num : (0:ℝ) ≤ 4)

lemma amp_le {d : ℕ} (hd : d ≤ levels p.D) : p.amp d ≤ p.top :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.jump_one (Nat.succ_le_succ hd)) (by norm_num)

lemma measure_le {d : ℕ} (hd : d ≤ levels p.D) : p.measure d ≤ p.M := by
  have hh : p.measure d ≤ p.measure (levels p.D) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.complexity_one (Nat.succ_le_succ hd))
      (by norm_num)
  unfold M
  linarith only [hh,Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma M_two : 2 ≤ p.M := by
  unfold M
  linarith only [p.measure_ge (levels p.D),Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma top_one : 1 ≤ p.top := p.amp_ge _

lemma amp_step (d : ℕ) : p.normalizer * (p.penalty₀^2 * p.amp d) ≤ p.amp (d+1) := by
  rw [← mul_assoc]
  have hn := zero_le_one.trans p.normalizer_one
  have hh : p.normalizer*p.penalty₀^2 ≤ p.jump :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) hn
  refine (mul_le_mul_of_nonneg_right hh (zero_le_one.trans (p.amp_ge d))).trans_eq ?_
  rw [amp,amp,pow_succ p.jump (d+1)]
  ring

lemma old_le {d : ℕ} (hd : d+1 ≤ levels p.D) : p.penalty₀^2*p.amp d ≤ p.top :=
  (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (zero_le_one.trans (p.amp_ge d)))
    p.normalizer_one).trans ((p.amp_step d).trans (p.amp_le hd))

lemma measure_step (d : ℕ) :
    p.normalizer*(stepCost p.D p.R*p.measure d) ≤ p.measure (d+1) := by
  rw [← mul_assoc]
  have hh : p.normalizer*stepCost p.D p.R ≤ p.complexity :=
    mul_le_mul p.jump_ge (le_add_of_nonneg_left zero_le_one)
      p.step_nn (zero_le_one.trans p.jump_one)
  refine (mul_le_mul_of_nonneg_right hh (zero_le_one.trans (p.measure_ge d))).trans_eq ?_
  rw [measure,measure,pow_succ p.complexity (d+1)]
  ring

lemma aux_le (d : ℕ) : stepCost p.D p.R*p.measure d ≤ p.measure (d+1) :=
  (le_mul_of_one_le_left (mul_nonneg p.step_nn (zero_le_one.trans (p.measure_ge d)))
    p.normalizer_one).trans (p.measure_step d)

lemma previous_le (d : ℕ) : p.measure d ≤ p.measure (d+1) :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.complexity_one (Nat.le_succ _)) (by norm_num)

lemma charge_pos : 0 < p.charge := by unfold charge; positivity

lemma charge_le : p.charge ≤ 0.001 := by
  rw [charge,div_le_iff₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) (levels p.D)]

lemma credit_le {d : ℕ} (hd : d ≤ levels p.D) : 0.03 ≤ p.credit d := by
  have hh : ((levels p.D:ℝ)+1)*p.charge = 1/1000 := by
    unfold charge
    field_simp
  have hw := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) p.charge_pos.le
  unfold credit
  linarith only [hw,hh,p.charge_pos]

lemma credit_step (d : ℕ) : p.credit (d+1) = p.credit d - p.charge - p.charge := by
  simp only [credit,Nat.cast_add,Nat.cast_one]
  ring

set_option maxRecDepth 4096 in
lemma T_ge : 1 ≤ p.T := by
  have hk := log_nonneg p.k1
  have hl : 1 ≤ 2*p.M/p.β := by
    rw [le_div_iff₀ p.β_pos,one_mul]
    have hβ := inv_le_one_of_one_le₀ (one_le_pow₀ p.cap_one (n := 100))
    exact (show p.β ≤ 1 from hβ).trans (by linarith only [p.M_two])
  have hsize : 0 ≤ prepSize p.K p.D p.M p.β := by
    unfold prepSize
    linarith only [log_nonneg hl,p.hd,
      log_nonneg (by linarith only [hk] : 1 ≤ 2+log p.K)]
  exact one_le_exp_iff.mpr (pow_nonneg hsize _)

def overhead (m A : ℝ) := loss p.penalty₀ p.R A p.top p.β p.b m p.G₀ p.β p.β

structure Costs (p : Plan t) : Prop where
  terminal : p.TerminalChecks
  scale : tiny p.K p.σ ≤ lowerScale p.K p.D p.δ ^ 2
  βle : p.β ≤ 1/100
  mismatch : p.G₀*p.mismatch + p.β ≤ 0.01
  raw : ∀ m : ℝ, 1 ≤ m → m ≤ p.cap →
    p.top*(TangentQuantum.raw p.b m*tiny p.K p.σ^18) ≤ p.charge
  transport : ∀ m A : ℝ, (p.m₀:ℝ) ≤ m → m ≤ p.cap → 0 ≤ A →
    A ≤ (p.J:ℝ)*m^(0.005:ℝ) → p.overhead m A ≤ p.charge

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentOptimize.Weave
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def weave (V P S : Type) : (V × P) × S ≃ (V × S) × P where
  toFun i := ((i.1.1,i.2),i.1.2)
  invFun i := ((i.1.1,i.2),i.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def split (Z S P : Type) : Z × S × P ≃ (Z × P) × S :=
  ((Equiv.prodAssoc Z S P).symm).trans (weave Z S P)

lemma split_prod (v : Z → ℝ) (s : S → ℝ) (t : P → ℝ) :
    push (split Z S P) *ᵥ prodVec v (prodVec s t) = prodVec (prodVec v t) s := by
  ext i
  rw [push_apply]
  change v i.1.1 * (s i.2 * t i.1.2) = v i.1.1 * t i.1.2 * s i.2
  ring

lemma contract_weave (v : V × P → ℝ) (s : S → ℝ) (t : P → ℝ) :
    contract t (push (weave V P S) *ᵥ prodVec v s) = prodVec (contract t v) s := by
  ext i
  simp only [contract,push_apply,prodVec,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

lemma contract_pair (v : (Y × S) × P → ℝ) (s : S → ℝ) (t : P → ℝ) :
    contract (prodVec s t) (push (Equiv.prodAssoc Y S P) *ᵥ v) =
      contract s (contract t v) := by
  ext i
  simp only [contract,push_apply,prodVec,Fintype.sum_prod_type,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _

def joined (A : Matrix (Y × S) (V × S) ℝ) (B : Matrix (V × P) (Z × P) ℝ) :
    Matrix (Y × S × P) (Z × S × P) ℝ :=
  push (Equiv.prodAssoc Y S P) * (A ⊗ₖ (1 : Mat P)) * push (weave V P S) *
    (B ⊗ₖ (1 : Mat S)) * push (split Z S P)

lemma joined_eval (A : Matrix (Y × S) (V × S) ℝ) (B : Matrix (V × P) (Z × P) ℝ)
    (s : S → ℝ) (t : P → ℝ) :
    evaluate (joined A B) (prodVec s t) = evaluate A s * evaluate B t := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,joined,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    ← mulVec_mulVec,contract_pair,contract_map,split_prod,kron_prodVec,one_mulVec,
    contract_weave,← mulVec_mulVec,evaluate_apply,evaluate_apply]

lemma joined_op {A : Matrix (Y × S) (V × S) ℝ} {B : Matrix (V × P) (Z × P) ℝ}
    {L R : ℝ} (ha : Op A L) (hb : Op B R) :
    Op (joined A B) (L*R) := by
  have h₁ := ha.kron (Op.one P)
  have h₂ := hb.kron (Op.one S)
  rw [mul_one] at h₁ h₂
  exact ((((Op.push (Equiv.prodAssoc Y S P).injective).on_left h₁).on_right
    (Op.push (weave V P S).injective)).comp h₂).on_right (Op.push (split Z S P).injective)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Realizes
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def Realizes (μ : Law X) (A : X → Matrix Y Z ℝ) (K W D : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (s : Signal μ S) (B : Matrix (Y × S) (Z × S) ℝ),
    (Fintype.card S : ℝ) ≤ K^D ∧ Op B W ∧ ∀ x, 0 < μ x → A x = evaluate B (s.v x)

variable {A : X → Matrix Y V ℝ} {B : X → Matrix V Z ℝ}
  {K W W' R D D' E' : ℝ} {ν : Law X}

lemma Realizes.const (μ : Law X) (K : ℝ) {A : Matrix Y V ℝ} (ha : Op A W) :
    Realizes μ (fun _ => A) K W 0 := by
  let s := unitSignal μ
  refine ⟨Unit,_,s,A ⊗ₖ (1 : Mat Unit),?_,?_,fun x hx => (evaluate_const _ (s.unit x hx)).symm⟩
  · simp
  · simpa only [mul_one] using ha.kron (Op.one Unit)

lemma Realizes.bound (h : Realizes μ A K W D) {x : X} (hx : 0 < μ x) : Op (A x) W := by
  obtain ⟨_,_,s,_,_,ha,he⟩ := h
  rw [he x hx]
  exact evaluate_op ha (signal_norm s hx)

lemma Realizes.mono (h : Realizes μ A K W D) (hk : 1 ≤ K) (hw : W ≤ W') (hd : D ≤ D') :
    Realizes μ A K W' D' := by
  obtain ⟨S,i,s,B,hc,ha,he⟩ := h
  exact ⟨S,i,s,B,hc.trans (Real.rpow_le_rpow_of_exponent_le hk hd),ha.mono hw,he⟩

lemma Realizes.restrict (h : Realizes μ A K W D) (hν : ν.AC μ) : Realizes ν A K W D := by
  obtain ⟨S,i,s,B,hc,ha,he⟩ := h
  exact ⟨S,i,⟨s.v,fun x hx => s.unit x (hν x hx)⟩,B,hc,ha,fun x hx => he _ (hν _ hx)⟩

lemma Realizes.comp (h : Realizes μ A K W D) (g : Realizes μ B K R E') (hk : 0 < K) :
    Realizes μ (fun x => A x * B x) K (W*R) (D+E') := by
  obtain ⟨S,i,s,F,hc,ha,he⟩ := h
  obtain ⟨P,j,t,G,hc',hb,hf⟩ := g
  refine ⟨S × P,_,s.prod t,joined F G,?_,joined_op ha hb,fun x hx => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul,Real.rpow_add hk]
    exact mul_le_mul hc hc' (Nat.cast_nonneg _) (by positivity)
  · dsimp only
    rw [he x hx,hf x hx,← joined_eval]
    rfl

lemma Realizes.add_const (h : Realizes μ A K W D) {C : Matrix Y V ℝ} (hc : Op C R) :
    Realizes μ (fun x => A x + C) K (W+R) D := by
  obtain ⟨S,i,s,F,hd,ha,he⟩ := h
  have hh := hc.kron (Op.one S)
  rw [mul_one] at hh
  refine ⟨S,i,s,_,hd,ha.add hh,fun x hx => ?_⟩
  dsimp only
  conv_lhs => rw [he x hx,← evaluate_const C (s.unit x hx)]
  simp only [evaluate, Matrix.mul_add, Matrix.add_mul]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Models
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

structure Models (μ : Law X) (A : X → Matrix Y Z ℝ) (K W : ℝ) : Prop where
  scale : 2 ≤ W
  bound : ∀ x, 0 < μ x → Op (A x) W
  close : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ B : X → Matrix Y Z ℝ,
    Realizes μ B K W (W/δ) ∧ ∀ x, 0 < μ x → Op (A x - B x) δ

variable {A B : X → Matrix Y Z ℝ} {z t : X → U × Z → ℝ}
  {K W W' M δ ε : ℝ} {ν : Law X}

lemma Realizes.models (h : Realizes μ A K W W) (hk : 1 ≤ K) (hw : 2 ≤ W) :
    Models μ A K W := by
  refine ⟨hw,fun _ hx => h.bound hx,fun δ hd hd' => ⟨A,h.mono hk le_rfl ?_,fun _ _ => ?_⟩⟩
  · rw [le_div_iff₀ hd]
    exact mul_le_of_le_one_right (by linarith) hd'
  · rw [sub_self]
    exact (Op.zero _ _).mono hd.le

lemma Models.restrict (h : Models μ A K W) (hν : ν.AC μ) : Models ν A K W := by
  refine ⟨h.scale,fun _ hx => h.bound _ (hν _ hx),fun δ hd hd' => ?_⟩
  obtain ⟨F,hf,he⟩ := h.close δ hd hd'
  exact ⟨F,hf.restrict hν,fun x hx => he x (hν _ hx)⟩

lemma Models.mono (h : Models μ A K W) (hk : 1 ≤ K) (hw : W ≤ W') : Models μ A K W' := by
  refine ⟨h.scale.trans hw,fun _ hx => (h.bound _ hx).mono hw,fun δ hd hd' => ?_⟩
  obtain ⟨F,hf,he⟩ := h.close δ hd hd'
  exact ⟨F,hf.mono hk hw (div_le_div_of_nonneg_right hw hd.le),he⟩

omit [Fintype X] [Fintype U] [Fintype Y] in
lemma move_diff (A B : X → Matrix Y Z ℝ) (z t : X → U × Z → ℝ) (x : X) :
    move A z x - move B t x = move (fun y => A y - B y) z x +
      move B (fun y => z y - t y) x := by
  ext i
  simp only [move,liftField, Matrix.sub_apply, Pi.sub_apply,Pi.add_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma move_close (ha : ∀ x, 0 < μ x → Op (A x - B x) δ)
    (hb : ∀ x, 0 < μ x → Op (B x) W) (hz : Bdd μ z M)
    (ht : Bdd μ (fun x => z x - t x) ε) :
    Bdd μ (fun x => move A z x - move B t x) (δ*M+W*ε) := by
  have hh := (move_bdd (A := fun x => A x - B x) ha hz).add (move_bdd hb ht)
  intro x hx
  dsimp only
  rw [move_diff]
  exact hh x hx

omit [Fintype X] in
lemma rotation_after (A : Matrix (Y × S) (Z × S) ℝ) (B : Matrix (Z × P) (U × P) ℝ)
    (s : X → S → ℝ) (t : X → P → ℝ) (x : X) :
    move (fun x => evaluate A (s x)) (rotation B t (seed X U)) x =
      rotation (joined A B) (fun y => prodVec (s y) (t y)) (seed X U) x := by
  simp only [rotation_eval,joined_eval]
  exact congrFun (lift_move (evaluate A (s x)) (fun i => evaluate B (t i)) (seed X U)) x

lemma Models.transport (h : Models μ A K W) (hz : Certificate μ z K M) :
    Certificate μ (move A z) K (4*W*M) := by
  have hw := h.scale
  have hm := hz.2.1
  have hk : 1 ≤ K := by linarith only [hz.1]
  have hwm : W*M ≤ 4*W*M := by nlinarith
  refine ⟨hz.1,by nlinarith,(move_bdd h.bound hz.2.2.1).mono hwm,fun δ hd hd' => ?_⟩
  obtain ⟨F,hf,he⟩ := h.close (δ/(2*M)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  obtain ⟨P,i,t,B,hc,hb,ht⟩ := hz.2.2.2 (δ/(2*W)) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))
  have hh := move_close he (fun _ hx => hf.bound hx) hz.2.2.1 ht
  obtain ⟨S,j,s,C,hdim,ho,heq⟩ := hf
  refine ⟨S × P,_,s.prod t,joined C B,?_,(joined_op ho hb).mono hwm,?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    have hp : 0 < K := by linarith only [hk]
    refine (mul_le_mul hdim hc (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hp]
    congr 1
    field_simp
    ring
  · rw [show δ/(2*M)*M + W*(δ/(2*W)) = δ by field_simp; ring] at hh
    intro x hx
    have hp := hh x hx
    have hs : move F (rotation B t.v (seed X U)) x =
        move (fun y => evaluate C (s.v y)) (rotation B t.v (seed X U)) x := by
      rw [move,heq x hx]
      rfl
    dsimp only at hp
    rw [hs, rotation_after] at hp
    exact hp

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Normal
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def penaltyMap (T : Matrix Z V ℝ) : Mat V := 1 + (4:ℝ) • (Tᵀ * T)

def normal (H : ℝ) (T : Matrix Z V ℝ) (J : Matrix Y V ℝ) : Mat V :=
  penaltyMap T + H^2 • (Jᵀ * J)

def solve (H : ℝ) (T : Matrix Z V ℝ) (J : Matrix Y V ℝ) : Matrix V Z ℝ :=
  (normal H T J)⁻¹ * (H^2 • Tᵀ)

variable {H : ℝ} (T : Matrix Z V ℝ) (J : Matrix Y V ℝ)

omit [Fintype V] in
lemma normal_pd (H : ℝ) : (normal H T J).PosDef :=
  (PosDef.one.add_posSemidef ((gram_psd T).smul (by norm_num : (0:ℝ) ≤ 4))).add_posSemidef
    ((gram_psd J).smul (sq_nonneg H))

lemma normal_quad (H : ℝ) (v : V → ℝ) :
    PowersEntropy.quad (normal H T J) v =
      vnorm v^2 + 4*vnorm (T *ᵥ v)^2 + H^2*vnorm (J *ᵥ v)^2 := by
  rw [normal,penaltyMap,quad_plus,quad_plus,quad_one,quad_smul,quad_gram,quad_smul,quad_gram]
  simp only [vnorm_sq]

lemma normal_lower (H : ℝ) (v : V → ℝ) :
    vnorm v ^ 2 ≤ PowersEntropy.quad (normal H T J) v := by
  rw [normal_quad]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma normal_solve (H : ℝ) : normal H T J * solve H T J = H^2 • Tᵀ := by
  rw [solve,← Matrix.mul_assoc,right_inv (normal_pd T J H),Matrix.one_mul]

lemma solve_energy (hH : 1 ≤ H) (v : Z → ℝ) :
    vnorm (solve H T J *ᵥ v)^2 + vnorm ((J * solve H T J) *ᵥ v)^2 ≤
      (H^2 * vnorm v)^2 := by
  let w := solve H T J *ᵥ v
  have hh := normal_quad T J H w
  rw [PowersEntropy.quad] at hh
  have he : normal H T J *ᵥ w = (H^2 • Tᵀ) *ᵥ v := by
    rw [show w = solve H T J *ᵥ v from rfl,mulVec_mulVec,normal_solve]
  rw [he,smul_mulVec,dotProduct_smul,smul_eq_mul,mv_dot,transpose_transpose] at hh
  rw [← mulVec_mulVec]
  change vnorm w^2 + vnorm (J *ᵥ w)^2 ≤ _
  have hc := (le_abs_self _).trans (dot_bound (T *ᵥ w) v)
  nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg H),hh,
    sq_nonneg (vnorm (T *ᵥ w) - H^2 * vnorm v),
    sq_nonneg (vnorm (T *ᵥ w)),sq_nonneg (H^2 * vnorm v),
    mul_le_mul_of_nonneg_right (one_le_pow₀ hH : 1 ≤ H^2) (sq_nonneg (vnorm (J *ᵥ w)))]

lemma solve_op (hH : 1 ≤ H) : Op (solve H T J) (H^2) := by
  refine ⟨sq_nonneg _,fun v => le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (vnorm_nn _))⟩
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (solve_energy T J hH v)

lemma old_op (hH : 1 ≤ H) : Op (J * solve H T J) (H^2) := by
  refine ⟨sq_nonneg _,fun v => le_of_sq_le_sq ?_ (mul_nonneg (sq_nonneg _) (vnorm_nn _))⟩
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (solve_energy T J hH v)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Program
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {H : ℝ} {f : X → V → ℝ}

def normalized (H : ℝ) (f : X → V → ℝ) (x : X) := H⁻¹ • f x

lemma normalize_bdd (hH : 0 < H) (hf : Bdd μ f H) : Bdd μ (normalized H f) 1 := by
  intro x hx
  rw [normalized,vnorm_scale,abs_of_pos (by positivity),inv_mul_le_iff₀ hH,mul_one]
  exact hf _ hx

omit [Fintype X] [Fintype V] in
lemma normalized_apply (hH : 0 < H) (f : X → V → ℝ) (x : X) :
    H • normalized H f x = f x := smul_inv_smul₀ hH.ne' _

lemma append_op (V : Type) [Fintype V] [DecidableEq V] (v : S → ℝ) :
    Op (appendVec (ι := V) v) (vnorm v) := by
  refine ⟨vnorm_nn _,fun w => ?_⟩
  rw [appendVec_mul]
  change vnorm (prodVec w v) ≤ _
  rw [vnorm_prod,mul_comm]

lemma append_dual [DecidableEq V] (s v : S → ℝ) (f : V → ℝ) :
    (appendVec s)ᵀ *ᵥ prodVec f v = (s ⬝ᵥ v) • f := by
  rw [← contract_append]
  ext i
  simp only [contract,prodVec,Pi.smul_apply,smul_eq_mul,dotProduct,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma unit_program (hH : 0 < H) (hf : Bdd μ f H) :
    ∃ (s : Signal μ (Option (Option V))) (W : Matrix V (Option (Option V)) ℝ)
      (c : Option (Option V) → ℝ), Op W (4*H) ∧ vnorm c ≤ 4 ∧
      (∀ x, W *ᵥ s.v x = f x) ∧ (∀ x, c ⬝ᵥ s.v x = 1) := by
  have hpad : Bdd μ (fun x => padVec (normalized H f x)) 1 :=
    fun x hx => padVec_unit (normalize_bdd hH hf x hx)
  let s := complete hpad
  let B := tailCoord (Option V)
  let c := Bᵀ *ᵥ scalarCoord V
  have hb : Op B 2 := tailCoord_op _
  have he (x : X) : B *ᵥ s.v x = padVec (normalized H f x) := by
    unfold B s tailCoord
    rw [smul_mulVec,complete_decode,smul_smul]
    norm_num
  refine ⟨s,H • (tailCoord V * B),c,?_,?_,?_,?_⟩
  · convert ((tailCoord_op V).comp hb).scale hH.le using 1
    ring
  · exact (hb.transpose.eval (scalarCoord_norm V)).trans (by norm_num)
  · intro x
    rw [smul_mulVec,← mulVec_mulVec,he,tailCoord_apply,normalized_apply hH]
  · intro x
    unfold c
    rw [← mv_dot,he,scalarCoord_apply]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Jacobian
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def polynomial (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ) (x : V → ℝ) : Y → ℝ :=
  Q *ᵥ prodVec x x + F *ᵥ x

def reverseInputs (Q : Matrix Y (V × V) ℝ) := Q * push (Equiv.prodComm V V)

def jac (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ) (x : V → ℝ) :=
  F + ScaleModel.slice Q x + ScaleModel.slice (reverseInputs Q) x

variable {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {L : ℝ}

lemma reverse_op (h : Op Q L) : Op (reverseInputs Q) L :=
  h.on_right (Op.push (Equiv.prodComm V V).injective)

omit [Fintype Y] in
lemma reverse_apply (Q : Matrix Y (V × V) ℝ) (x y : V → ℝ) :
    reverseInputs Q *ᵥ prodVec x y = Q *ᵥ prodVec y x := by
  rw [reverseInputs,← mulVec_mulVec]
  congr 1
  ext i
  rw [push_apply]
  exact mul_comm _ _

omit [Fintype Y] in
lemma jac_apply (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ) (x v : V → ℝ) :
    jac Q F x *ᵥ v = F *ᵥ v + Q *ᵥ prodVec x v + Q *ᵥ prodVec v x := by
  rw [jac,add_mulVec,add_mulVec,slice_apply,slice_apply,reverse_apply]

def jacProgram (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (W : Matrix V S ℝ) (c : S → ℝ) : Matrix Y (V × S) ℝ :=
  F * (appendVec c)ᵀ + (Q + reverseInputs Q) * ((1 : Mat V) ⊗ₖ W)

lemma jacProgram_op {R H : ℝ} (hq : Op Q R) (hf : Op F R)
    {W : Matrix V S ℝ} (hw : Op W (4*H)) {c : S → ℝ} (hc : vnorm c ≤ 4)
    (hr : 100 ≤ R) (hH : H ≤ R) :
    Op (jacProgram Q F W c) (R^3) := by
  have h₁ := hf.comp ((append_op V c).transpose.mono hc)
  have h₂ := (hq.add (reverse_op hq)).comp ((Op.one V).kron hw)
  refine (h₁.add h₂).mono ?_
  nlinarith only [hr,mul_le_mul_of_nonneg_left hH hf.nn,
    mul_le_mul_of_nonneg_right hr (sq_nonneg R)]

omit [Fintype Y] in
lemma jacProgram_apply (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (W : Matrix V S ℝ) {c : S → ℝ} {s : S → ℝ} (hc : c ⬝ᵥ s = 1)
    (v : V → ℝ) :
    jacProgram Q F W c *ᵥ prodVec v s = jac Q F (W *ᵥ s) *ᵥ v := by
  rw [jacProgram,add_mulVec,← mulVec_mulVec,append_dual,hc,one_smul,
    ← mulVec_mulVec,kron_prodVec,one_mulVec,add_mulVec,reverse_apply,jac_apply]
  abel

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Lifted
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {T : Matrix Z V ℝ} {B : Matrix Y (V × S) ℝ} {J : Matrix Y V ℝ}
    {s : S → ℝ}

lemma evaluate_one (V : Type) [Fintype V] [DecidableEq (V × S)] (hs : s ⬝ᵥ s = 1) :
    evaluate (1 : Mat (V × S)) s = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [evaluate_apply,one_mulVec,one_mulVec,contract_prod hs]

lemma evaluate_gram (B : Matrix Y (V × S) ℝ) (s : S → ℝ) :
    evaluate (Bᵀ * B) s = (B * appendVec (ι := V) s)ᵀ * (B * appendVec (ι := V) s) := by
  rw [evaluate,transpose_mul]
  simp only [Matrix.mul_assoc]

lemma gram_append (T : Matrix Z V ℝ) (hs : s ⬝ᵥ s = 1) :
    evaluate ((T ⊗ₖ (1 : Mat S))ᵀ * (T ⊗ₖ (1 : Mat S))) s = Tᵀ * T := by
  have he : (T ⊗ₖ (1 : Mat S)) * appendVec s = appendVec s * T := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,← mulVec_mulVec,appendVec_mul,appendVec_mul]
    exact (kron_prodVec T (1 : Mat S) _ s).trans (by rw [one_mulVec]; rfl)
  have hid : (appendVec (ι := Z) s)ᵀ * appendVec (ι := Z) s = 1 := by
    simpa only [evaluate,Matrix.mul_one] using evaluate_one Z hs
  rw [evaluate_gram, he,transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc (appendVec s)ᵀ,
    hid, Matrix.one_mul]

lemma evaluate_add (A B : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) :
    evaluate (A+B) s = evaluate A s + evaluate B s := by
  simp only [evaluate,Matrix.mul_add,Matrix.add_mul]

lemma evaluate_sub (A B : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) :
    evaluate (A-B) s = evaluate A s - evaluate B s := by
  simp only [evaluate,Matrix.mul_sub,Matrix.sub_mul]

lemma evaluate_scale (A : Matrix (Y × S) (Z × S) ℝ) (s : S → ℝ) (r : ℝ) :
    evaluate (r • A) s = r • evaluate A s := by
  simp only [evaluate,Matrix.mul_smul,Matrix.smul_mul]

lemma evaluate_normal (hs : s ⬝ᵥ s = 1)
    (he : ∀ v, B *ᵥ prodVec v s = J *ᵥ v) (H : ℝ) (T : Matrix Z V ℝ) :
    evaluate (normal H (T ⊗ₖ (1 : Mat S)) B) s = normal H T J := by
  have h : B * appendVec s = J := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,appendVec_mul]
    exact he _
  rw [normal,penaltyMap,evaluate_add,evaluate_add]
  rw [@evaluate_one _ _ _ V _ (fun _ _ => Classical.propDecidable _) hs,
    evaluate_scale,gram_append T hs,evaluate_scale,evaluate_gram,h]
  rfl

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Relax
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def relax (H η : ℝ) (T : Matrix Z V ℝ) (J : Matrix Y V ℝ) : Mat V :=
  1 - η • normal H T J

variable {H R L η : ℝ} {T : Matrix Z V ℝ} {J : Matrix Y V ℝ}

lemma relax_op (hη : 0 < η) (hη' : η ≤ 1) (hh : η*L^2 ≤ 1)
    (hs : Op (normal H T J) L) : Op (relax H η T J) (1-η/2) := by
  let M := normal H T J
  have hp : 0 ≤ 1-η/2 := by linarith
  refine ⟨hp,fun v => le_of_sq_le_sq ?_ (mul_nonneg hp (vnorm_nn _))⟩
  have h₁ := hs.quad v
  rw [← vnorm_sq,← vnorm_sq] at h₁
  change vnorm (M *ᵥ v)^2 ≤ L^2*vnorm v^2 at h₁
  have h₂ : η^2 * vnorm (M *ᵥ v)^2 ≤ η*vnorm v^2 := by
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    rw [sq η,mul_assoc,← mul_assoc η (L^2)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hh) hη.le
  have h₃ : vnorm v ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) := normal_lower T J H v
  change vnorm ((1 - η • M) *ᵥ v) ^ 2 ≤ _
  rw [vnorm_sq,sub_mulVec,one_mulVec,smul_mulVec,dot_sub_sq,← vnorm_sq,← vnorm_sq,
    vnorm_scale,abs_of_pos hη,mul_pow,dotProduct_smul,smul_eq_mul]
  nlinarith only [h₂,mul_le_mul_of_nonneg_left h₃ hη.le,sq_nonneg (η*vnorm v)]

lemma normal_op (hr : 100 ≤ R) (hH : 1 ≤ H) (hh : H ≤ R)
    (ht : Op T R) (hj : Op J (R^3)) : Op (normal H T J) (R^9) := by
  have h₁ := (ht.transpose.comp ht).scale (by norm_num : (0:ℝ) ≤ 4)
  have h₂ := (hj.transpose.comp hj).scale (sq_nonneg H)
  refine (((Op.one V).add h₁).add h₂).mono ?_
  have h : 1 ≤ R := by linarith
  have hc : H^2 * (R^3*R^3) ≤ R^8 := by
    convert mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh 2)
      (by positivity : 0 ≤ R^3*R^3) using 1
    ring
  nlinarith only [hc,one_le_pow₀ h (n := 8),pow_le_pow_right₀ h (by decide : 2 ≤ 8),
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ R^8)]

lemma relax_eval {B : Matrix Y (V × S) ℝ} {s : S → ℝ} (hs : s ⬝ᵥ s = 1)
    (he : ∀ v, B *ᵥ prodVec v s = J *ᵥ v) (H η : ℝ) (T : Matrix Z V ℝ) :
    evaluate (relax H η (T ⊗ₖ (1 : Mat S)) B) s = relax H η T J := by
  rw [relax,evaluate_sub,@evaluate_one _ _ _ V _ (fun _ _ => Classical.propDecidable _) hs,
    evaluate_scale,evaluate_normal hs he]
  rfl

end LogRank.TangentOptimize
end
