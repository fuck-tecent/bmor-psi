import Mathlib.Algebra.MvPolynomial.Funext
import Conjectures.LogRank.SzQuarter.Part06

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleCuts.Mean
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

omit [∀ i, Fintype (U i)] in
lemma freeze_average (μ : Law X) (u : X → ∀ i, U i → ℝ) (j : I) :
    ∑ y, μ y • independent μ (frozen u j y) = independent μ u := by
  ext s t
  let f (i : I) (y : X) := u y i (s i) * u y i (t i)
  let c := ∏ i ∈ univ.erase j, μ.E (f i)
  have h (y) : independent μ (frozen u j y) s t = f j y * c := by
    rw [independent,of_apply,← mul_prod_erase univ _ (mem_univ j)]
    simp only [frozen,ite_true,Law.E_const]
    refine congrArg (f j y * ·) (prod_congr rfl fun i hi => ?_)
    simp only [ite_eq_right (mem_erase.mp hi).1,f]
  simp only [Matrix.sum_apply,Matrix.smul_apply,h,smul_eq_mul]
  change μ.E (fun y => f j y*c) = _
  rw [Law.E_mul_right]
  exact mul_prod_erase univ (fun i => μ.E (f i)) (mem_univ j)

lemma freeze_trace (μ : Law X) (u : X → ∀ i, U i → ℝ) (j : I) (A : Mat (∀ i, U i)) :
    (μ.E fun y => (A * independent μ (frozen u j y)).trace) =
      (A * independent μ u).trace := by
  conv_rhs => rw [← freeze_average μ u j]
  simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,Law.E]

omit [∀ i, Fintype (U i)] in
lemma frozen_done (h : ∀ i x y, u x i = u y i) (μ : Law X) :
    second μ (fun x => product (u x)) = independent μ u := by
  obtain ⟨z,_⟩ := μ.exists_pos
  have h₀ (x) : u x = u z := funext fun i => h i x z
  ext s t
  have he (i : I) : (μ.E fun x => u x i (s i) * u x i (t i)) = u z i (s i) * u z i (t i) := by
    exact (μ.E_congr fun x _ => by rw [h₀ x]).trans (μ.E_const _)
  rw [second,independent,of_apply]
  simp only [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,projector,vecMulVec_apply]
  change (μ.E fun x => product (u x) s * product (u x) t) = _
  rw [show (μ.E fun x => product (u x) s * product (u x) t) =
    product (u z) s * product (u z) t from
    (μ.E_congr fun x _ => by rw [h₀ x]).trans (μ.E_const _)]
  rw [prod_mul_distrib]
  rfl

lemma independent_psd (μ : Law X) (u : X → ∀ i, U i → ℝ) :
    (independent μ u).PosSemidef := by
  rw [ScaleModel.independent_eq]
  exact ScaleModel.tensorMap_psd (fun i => second_psd _ _)

lemma energy (μ : Law X) (u : X → ∀ i, U i → ℝ) (A : Mat (∀ i, U i)) :
    (μ.E fun x => vnorm (A *ᵥ product (u x))^2) =
      (Aᵀ * A * second μ (fun x => product (u x))).trace := by
  rw [← trace_second]
  simp only [quad_gram,vnorm_sq]

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Iterate
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

lemma error_step (m r δ : ℝ) (n : ℕ) (hm : 1 ≤ m) :
    m * (m^n * (r + n*δ^2)) + δ^2 ≤ m^(n+1) * (r + ((n:ℝ)+1)*δ^2) := by
  have h := le_mul_of_one_le_left (sq_nonneg δ) (one_le_pow₀ (n := n+1) hm)
  rw [pow_succ' m n] at h ⊢
  linarith only [h]

lemma iterate (hr : Relative C L) (hC : 0 ≤ C) (hk : 2 ≤ K) (hd : 1 ≤ D)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*4/δ))^L ≤ log K)
    (hU : (Fintype.card (∀ i, U i):ℝ) ≤ K^D) (z : ∀ i, U i)
    (hA : Small A) (S : Finset I)
    (hu : ∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1)
    (hs : ∀ i ∈ S, Scalar μ K a (fun x => u x i))
    (hc : ∀ i ∉ S, ∀ x y, u x i = u y i) :
    (μ.E fun x => vnorm (A *ᵥ product (u x))^2) ≤
      ((multiplier C D a)^2)^S.card *
        ((Aᵀ*A*independent μ u).trace + S.card*δ^2) := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    rw [energy,frozen_done (fun i => hc i (notMem_empty _)) μ]
    simp
  | @insert j S hj ih =>
    apply (split_slot hr hk hd hδ hδ' ha ha' hL hU z j hA hu
      (hs j (mem_insert_self _ _))).trans
    let m := (multiplier C D a)^2
    have hh (y) (hy : 0 < μ y) :
        (μ.E fun x => vnorm (A *ᵥ product (frozen u j y x))^2) ≤
          m^S.card * ((Aᵀ*A*independent μ (frozen u j y)).trace + S.card*δ^2) := by
      refine ih ?_ ?_ ?_
      · intro x hx i
        dsimp only [frozen]
        split
        · exact hu y hy i
        exact hu x hx i
      · intro i hi
        have he : i ≠ j := fun h => hj (h ▸ hi)
        simpa only [frozen,ite_eq_right he] using hs i (mem_insert_of_mem hi)
      · intro i hi x x'
        by_cases he : i = j
        · simp only [frozen,ite_eq_left he]
        simp only [frozen,ite_eq_right he]
        exact hc i (by simp [he,hi]) _ _
    have hhh := μ.E_mono hh
    rw [Law.E_mul_left,Law.E_add,Law.E_const,freeze_trace] at hhh
    rw [card_insert_of_notMem hj,Nat.cast_succ]
    have hm : 1 ≤ m := one_le_pow₀ (multiplier_ge hC hd ha)
    exact (add_le_add (mul_le_mul_of_nonneg_left hhh (sq_nonneg _)) le_rfl).trans
      (error_step m _ δ _ hm)

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Order
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleAlgebra
open ScaleModel (Op)

variable {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
  {μ : Law X} {u : X → ∀ i, U i → ℝ} {A : Mat (∀ i, U i)}
  {C D K a M ε δ : ℝ} {L : ℕ}

lemma positive_part {W : Type} [Fintype W] {B : Mat W} (hb : B.IsHermitian)
    (ht : ∀ T : Mat W, Small T → (Tᵀ*T*B).trace ≤ δ) :
    ∃ Δ : Mat W, Δ.PosSemidef ∧ Δ.trace ≤ δ ∧ Dom B Δ := by
  let e := frame hb
  let f := hb.eigenvalues
  let g := fun i => if 0 ≤ f i then (1:ℝ) else 0
  let T := e.op g
  have he : e.op f = B := spectral hb
  have ht₁ : Tᵀ = T := e.op_symm _
  have ht₂ : T * T = T := by
    rw [show T = e.op g from rfl,e.op_mul]
    exact congrArg _ (funext fun i => by dsimp only [g]; split <;> norm_num)
  have h : Tᵀ*T*B = e.op (fun i => g i * f i) := by
    rw [ht₁,ht₂,← he]
    exact e.op_mul _ _
  refine ⟨_,?_,ht T (small_of_projection ht₁ ht₂),?_⟩
  · rw [h]
    apply e.op_psd
    intro i
    dsimp only [g]
    split <;> simp [*]
  · rw [h,← he]
    apply e.op_dom
    intro i
    dsimp only [g]
    split
    · simp
    rw [zero_mul]
    linarith

lemma order_of_trace {W : Type} [Fintype W] {B D : Mat W} (hb : B.PosSemidef)
    (hd : D.PosSemidef) (hm : 0 ≤ M)
    (ht : ∀ T : Mat W, Small T →
      (Tᵀ*T*B).trace ≤ M * (Tᵀ*T*D).trace + δ) :
    ∃ Δ : Mat W, Δ.PosSemidef ∧ Δ.trace ≤ δ ∧ Dom B (M • D + Δ) := by
  have hh := hb.isHermitian.sub (hd.smul hm).isHermitian
  have hs (T : Mat W) (hT : Small T) : (Tᵀ*T*(B-M • D)).trace ≤ δ := by
    rw [Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,smul_eq_mul]
    linarith only [ht T hT]
  obtain ⟨Δ,hΔ,he,hg⟩ := positive_part hh hs
  refine ⟨Δ,hΔ,he,fun v => ?_⟩
  have hv := hg v
  rw [quad_sub] at hv
  rw [quad_plus]
  linarith only [hv]

lemma loss_sq (q : ℕ) (hM : 1 ≤ M) (ε : ℝ) :
    (M^2)^q * (q * (ε / loss q M)^2) ≤ ε^2 := by
  have hm : 0 < M := by linarith
  have he : (M^2)^q * (q * (ε / loss q M)^2) =
      q * ε^2 / ((2*((q:ℝ)+1)*M)^2) := by
    rw [loss,pow_succ M q,← pow_mul,mul_comm 2 q,pow_mul]
    field_simp
  rw [he,div_le_iff₀ (by positivity),mul_comm (q:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := le_mul_of_one_le_right (by positivity : 0 ≤ 2*(q+1:ℝ)) hM
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

end LogRank.ScaleCuts
end

-- LogRank.TangentSeed.Physical
noncomputable section
namespace LogRank.TangentSeed
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets ScaleAlgebra TangentAlgebra
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    {μ ν ρ : Law X} {R ε : ℝ} {A C : Mat V} {Ω : State V}
    {Y : X → Matrix U V ℝ} {Z : X → Matrix W V ℝ}

def physical (μ : Law X) (Y : X → Matrix U V ℝ) : Mat V :=
  (weightedStack μ Y)ᵀ * weightedStack μ Y

omit [Fintype V] in
lemma physical_psd (μ : Law X) (Y : X → Matrix U V ℝ) :
    (physical μ Y).PosSemidef := gram_psd _

lemma physical_trace (μ : Law X) (Y : X → Matrix U V ℝ) :
    (physical μ Y).trace = μ.E (fun x => fnorm (Y x)^2) := by
  rw [physical,← hs2_tr,← fnorm_sq,weightedStack_fnorm]

omit [Fintype W] in
lemma physical_mul (μ : Law X) (Y : X → Matrix U V ℝ) (B : Matrix V W ℝ) :
    physical μ (fun x => Y x * B) = Bᵀ * physical μ Y * B := by
  simp only [physical,weightedStack_mul,transpose_mul,Matrix.mul_assoc]

lemma physical_test (μ : Law X) (Y : X → Matrix U V ℝ) (B : Matrix V W ℝ) :
    μ.E (fun x => fnorm (Y x * B)^2) = (B * Bᵀ * physical μ Y).trace := by
  rw [← physical_trace μ (fun x => Y x * B),physical_mul,trace_mul_cycle]

lemma physical_ip (μ : Law X) (Y Z : X → Matrix U V ℝ) :
    ip (weightedStack μ Z) (weightedStack μ Y) = μ.E (fun x => ip (Z x) (Y x)) := by
  simp only [ip,weightedStack_gram,matMean,trace_sum,trace_smul,smul_eq_mul,Law.E]

def Stable (μ ν : Law X) (Y : X → Matrix U V ℝ) (ε : ℝ) : Prop :=
  ∀ B : Mat V, Small B →
    ν.E (fun x => fnorm (Y x * B)^2) ≤ μ.E (fun x => fnorm (Y x * B)^2) + ε^2

lemma Stable.after (h : Stable μ ν Y ε) (hc : Small C) :
    Stable μ ν (fun x => Y x * C) ε := by
  intro B hb
  simpa only [Matrix.mul_assoc] using h (C*B) (hc.comp hb)

lemma Stable.control [DecidableEq V] (h : Stable μ ν Z ε)
    (hd : Dom (physical μ Z) (R^2 • Ω.A)) : Controlled (weightedStack ν Z) Ω R ε := by
  change ∃ Δ : Mat V, Δ.PosSemidef ∧ Δ.trace ≤ ε^2 ∧ Dom (physical ν Z) (R^2 • Ω.A + Δ)
  refine ScaleCuts.order_of_trace (physical_psd ν Z) Ω.psd (sq_nonneg R) ?_
  intro T ht
  have hh := h Tᵀ ht.transpose
  rw [physical_test,physical_test,transpose_transpose] at hh
  have hs := hd.pair (gram_psd T)
  rw [trace_mul_comm,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm Ω.A] at hs
  exact hh.trans (add_le_add_left hs _)

end LogRank.TangentSeed
end

-- LogRank.ScaleModel.Normalize
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {P M B : ℝ} {μ : Law X}

def slice (A : Matrix Z (U × H) ℝ) (u : U → ℝ) : Matrix Z H ℝ :=
  A * inject u 1

omit [Fintype Z] in
lemma slice_apply (A : Matrix Z (U × H) ℝ) (u : U → ℝ) (v : H → ℝ) :
    slice A u *ᵥ v = A *ᵥ prodVec u v := by
  rw [slice, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec_apply, dotProduct, inject, Matrix.one_apply, prodVec]

lemma Op.slice {A : Matrix Z (U × H) ℝ} (ha : Op A P) (u : U → ℝ) :
    Op (ScaleModel.slice A u) (P*vnorm u) :=
  ha.comp (Op.inject u H)

omit [Fintype Z] in
lemma slice_comp {W : Type} [Fintype W] (A : Matrix Z (U × H) ℝ)
    (B : Matrix H W ℝ) (u : U → ℝ) :
    slice (A * ((1 : Mat U) ⊗ₖ B)) u = slice A u * B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [slice_apply, ← mulVec_mulVec, kron_prodVec, one_mulVec, ← mulVec_mulVec, slice_apply]

def averagePair (μ : Law X) (L A : X → Matrix Z H ℝ) : Mat H :=
  ∑ x, μ x • ((L x)ᵀ * A x)

lemma averagePair_test (μ : Law X) (L A : X → Matrix Z H ℝ) (v w : H → ℝ) :
    v ⬝ᵥ (averagePair μ L A *ᵥ w) =
      μ.E (fun x => (L x *ᵥ v) ⬝ᵥ (A x *ᵥ w)) := by
  simp only [averagePair, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, mv_dot ((L _)ᵀ), transpose_transpose, Law.E]

lemma averagePair_gram (μ : Law X) (A : X → Matrix Z H ℝ) (v : H → ℝ) :
    quad (averagePair μ A A) v = μ.E (fun x => vnorm (A x *ᵥ v)^2) := by
  simp only [quad, averagePair_test, vnorm_sq]

omit [Fintype H] in
lemma averagePair_psd (μ : Law X) (A : X → Matrix Z H ℝ) :
    (averagePair μ A A).PosSemidef :=
  posSemidef_sum _ fun x _ => (gram_psd (A x)).smul (μ.nn x)

structure Normalization (μ : Law X) (A : X → Matrix Z H ℝ) where
  D : Mat H
  E : Mat H
  Dsym : Dᵀ = D
  Esym : Eᵀ = E
  DE : D * E = 1
  ED : E * D = 1
  sq : D * D = 1 + averagePair μ A A

namespace Normalization
variable {A : X → Matrix Z H ℝ} (N : Normalization μ A)

def make (μ : Law X) (A : X → Matrix Z H ℝ) : Normalization μ A :=
  let h := PosDef.one.add_posSemidef (averagePair_psd μ A)
  ⟨_, _, root_symm _, inv_symm (root_pd h), right_inv (root_pd h),
    left_inv (root_pd h), root_mul _⟩

def L (x : X) := A x * N.E

lemma gram : N.Eᵀ * (1 + averagePair μ A A) * N.E = 1 := by
  rw [← N.sq, N.Esym, ← Matrix.mul_assoc N.E N.D, N.ED, Matrix.one_mul, N.DE]

lemma contract : Op N.E 1 := by
  apply Op.of_small
  intro v
  have h := congrArg (fun T => quad T v) N.gram
  rw [quad_compress, quad_plus, quad_one, quad_one] at h
  exact (le_add_of_nonneg_right (quad_nonneg (averagePair_psd _ _) _)).trans h.le

lemma mean_normalized (v : H → ℝ) :
    μ.E (fun x => vnorm (N.L x *ᵥ v)^2) ≤ v ⬝ᵥ v := by
  simp only [L, ← mulVec_mulVec, ← averagePair_gram]
  have h := congrArg (fun T => quad T v) N.gram
  rw [quad_compress, quad_plus, quad_one, quad_one] at h
  exact (le_add_of_nonneg_left (dot_nn _)).trans h.le

lemma average : averagePair μ N.L A = N.D - N.E := by
  have h : averagePair μ N.L A = N.E * averagePair μ A A := by
    simp only [averagePair, L, transpose_mul, N.Esym, Matrix.mul_sum,
      Matrix.mul_smul, Matrix.mul_assoc]
  have he : N.E * (1 + averagePair μ A A) = N.D := by
    rw [← N.sq, ← Matrix.mul_assoc, N.ED, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.mul_one] at he
  rw [h, ← he, add_sub_cancel_left]

lemma average_bound (hP : 0 ≤ P) (hA : ∀ x, 0 < μ x → Op (A x) P) :
    Op (averagePair μ N.L A) P := by
  rw [N.average]
  refine ⟨hP, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg hP (vnorm_nn _)), mul_pow, vnorm_sq, sub_mulVec, dot_sub_sq]
  have hD : (N.D *ᵥ v) ⬝ᵥ (N.D *ᵥ v) = v ⬝ᵥ v + quad (averagePair μ A A) v := by
    rw [← quad_gram, N.Dsym, N.sq, quad_plus, quad_one]
  have hp : quad (averagePair μ A A) v ≤ P^2 * (v ⬝ᵥ v) := by
    rw [averagePair_gram]
    refine μ.E_le_of_forall_le fun x hx => ?_
    rw [vnorm_sq]
    exact (hA x hx).quad v
  rw [hD, mv_dot N.E (N.D *ᵥ v) v, N.Esym,
    mulVec_mulVec, N.ED, one_mulVec]
  linarith only [hp, N.contract.small v]

def active (h : X → H → ℝ) (x : X) :=
  (N.L x)ᵀ *ᵥ (A x *ᵥ h x) + N.E *ᵥ h x

def correction (h : X → H → ℝ) (x : X) :=
  (averagePair μ N.L A - (N.L x)ᵀ * A x) *ᵥ h x

lemma exact_split (h : X → H → ℝ) (x : X) :
    A x *ᵥ h x = N.L x *ᵥ (N.active h x + N.correction h x) := by
  have he : N.active h x + N.correction h x = N.D *ᵥ h x := by
    rw [active, correction, N.average, sub_mulVec, sub_mulVec, ← mulVec_mulVec]
    abel
  rw [he, L, mulVec_mulVec, Matrix.mul_assoc, N.ED, Matrix.mul_one]

lemma active_bound {ν : Law X} {h : X → H → ℝ} (hh : Bdd ν h 1)
    (hF : Bdd ν (fun x => A x *ᵥ h x) B) (hL : ∀ x, 0 < ν x → Op (N.L x) M) :
    Bdd ν (N.active h) (M*B + 1) := by
  intro x hx
  refine (vnorm_add _ _).trans (add_le_add ((hL x hx).transpose.eval (hF x hx)) ?_)
  simpa only [one_mul] using N.contract.eval (hh x hx)

lemma correction_bound {ν : Law X} {h : X → H → ℝ} {c : ℝ} (hh : Bdd ν h 1)
    (hP : 0 ≤ P) (hA : ∀ x, 0 < μ x → Op (A x) P)
    (hL : ∀ x, 0 < ν x → Op (N.L x) M) (g : Shift μ ν c) :
    Bdd ν (N.correction h) (P+M*P) := by
  intro x hx
  have hp := (N.average_bound hP hA).sub
    ((hL x hx).transpose.comp (hA x (g.support hx)))
  simpa only [mul_one, correction] using hp.eval (hh x hx)

open ScaleCuts ScaleTransfer

theorem pencil {C D K R a : ℝ} {L : ℕ} (hop : ScaleCuts.Operator C L)
    (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hlarge : (2+D+1/a+log (2*R))^L ≤ log K)
    (hU : (Fintype.card U : ℝ) ≤ K^D) (hH : (Fintype.card H : ℝ) ≤ K^D)
    (hZ : (Fintype.card Z : ℝ) ≤ K^D)
    {F : Matrix Z (U × H) ℝ} (hF : Op F R) {u : X → U → ℝ}
    (hu : Bdd μ u 1) (hs : Scalar μ K a u)
    (N : Normalization μ (fun x => slice F (u x))) :
    ∃ ν : Law X, Shift μ ν (log 2) ∧
      ∀ x, 0 < ν x → Op (N.L x) (2*multiplier C D a) := by
  let G := F * ((1 : Mat U) ⊗ₖ N.E)
  have hg : Op G R := hF.on_right (by
    simpa only [one_mul] using (Op.one U).kron N.contract)
  have he (x : X) (v : H → ℝ) :
      G *ᵥ prodVec (u x) v = N.L x *ᵥ v := by
    rw [← slice_apply, show G = F * _ from rfl, slice_comp]; rfl
  have hp := hop hK hD hR ha ha' zero_lt_one le_rfl (by simpa only [div_one] using hlarge)
    hU hH hZ μ u G hg.bound hu hs
  have ht : exp (-(K^(a/2))) ≤ (2:ℝ)⁻¹ := by
    have hpow : 1 ≤ K^(a/2) :=
      one_le_rpow (by linarith only [hK]) (by positivity)
    rw [exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (K^(a/2)),hpow])
  generalize hbad : (fun x => ∃ v : H → ℝ, _) = E at hp
  have hm : (2:ℝ)⁻¹ ≤ μ.prob (fun x => ¬ E x) := by
    rw [Stretched.prob_not]
    linarith only [ht,hp]
  obtain ⟨ν, hn, hgood⟩ := Shift.on_weight (by norm_num) hm
  refine ⟨ν, hn, fun x hx => ⟨by unfold multiplier; positivity, fun v => ?_⟩⟩
  have h := hgood x hx
  rw [← hbad] at h
  push Not at h
  specialize h v
  simp only [he, one_pow, one_mul] at h
  rw [vnorm_iff (mul_nonneg (by unfold multiplier; positivity) (vnorm_nn _)),
    mul_pow, mul_pow, vnorm_sq, ← vnorm_sq]
  have hn' := mul_le_mul_of_nonneg_left (N.mean_normalized v)
    (sq_nonneg (multiplier C D a))
  linarith only [h, hn', mul_nonneg (sq_nonneg (multiplier C D a)) (dot_nn v)]

end Normalization
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Trim
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open scoped ComplexOrder

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {a R : ℝ}

lemma Op.frob (A : Matrix Z U ℝ) : Op A (fnorm A) := by
  refine ⟨fnorm_nn _, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (fnorm_nn _) (vnorm_nn _)), mul_pow, fnorm_sq, vnorm_sq]
  simp only [dot_sq, mulVec_apply, hs2, Finset.sum_mul]
  exact sum_le_sum fun i _ => by simpa only [dot_sq, Matrix.row_apply, Finset.sum_mul] using dot_cs (A.row i) v

omit [Fintype Z] in
lemma slice_entry (A : Matrix Z (U × H) ℝ) (v : U → ℝ) (i : Z) (j : H) :
    slice A v i j = (fun k => A i (k,j)) ⬝ᵥ v := by
  simp [slice, Matrix.mul_apply, Fintype.sum_prod_type, inject, Matrix.one_apply, dotProduct]

omit [Fintype Z] in
lemma slice_add (A : Matrix Z (U × H) ℝ) (v w : U → ℝ) :
    slice A (v+w) = slice A v + slice A w := by
  ext i j
  rw [Matrix.add_apply, slice_entry, slice_entry, slice_entry, dotProduct_add]

omit [Fintype Z] in
lemma slice_smul (A : Matrix Z (U × H) ℝ) (r : ℝ) (v : U → ℝ) :
    slice A (r • v) = r • slice A v := by
  ext i j
  rw [Matrix.smul_apply, slice_entry, slice_entry, dotProduct_smul]

lemma Spread.slice (h : Spread μ u a) (A : Matrix Z (U × H) ℝ) :
    μ.E (fun x => hs2 (ScaleModel.slice A (u x))) ≤ a * hs2 A := by
  simp only [hs2, Fintype.sum_prod_type, slice_entry, Law.E_sum_finset, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (f := fun k j => a * A i (k, j) ^ 2)]
  refine sum_le_sum fun j _ => ?_
  simpa only [dot_sq, Finset.mul_sum, dotProduct_comm] using h (fun k => A i (k,j))

lemma slice_error {Δ : Mat U} {A : Matrix Z (U × H) ℝ} (hd : Δ.PosSemidef)
    (ha : 0 ≤ a) (he : Dom (second μ u) (a • (1 : Mat U) + Δ)) (hA : Op A R) :
    ∃ f : X → ℝ, (∀ x, Op (slice A (u x)) (f x)) ∧
      μ.E (fun x => f x ^ 2) ≤ 4 * (a*Fintype.card Z + Δ.trace) * R^2 := by
  obtain ⟨P, _, hp, ht⟩ := spectral_trim μ u hd ha he
  let y := fun x => P *ᵥ u x
  refine ⟨fun x => fnorm (slice A (y x)) + R * vnorm (u x - y x), ?_, ?_⟩
  · intro x
    have h := (Op.frob (slice A (y x))).add (hA.slice (u x - y x))
    rwa [← slice_add, add_sub_cancel] at h
  · calc
      _ ≤ μ.E (fun x => 2 * hs2 (slice A (y x)) + (2 * R^2) * vnorm (u x - y x)^2) := by
        refine μ.E_mono fun x _ => ?_
        rw [← fnorm_sq]
        nlinarith [sq_nonneg (fnorm (slice A (y x)) - R * vnorm (u x - y x))]
      _ ≤ _ := by
        rw [Law.E_add, Law.E_mul_left, Law.E_mul_left]
        have ha' := (hp.slice A).trans (mul_le_mul_of_nonneg_left hA.hs_bound
          (show 0 ≤ 2*a by positivity))
        unfold y
        linarith only [ha', mul_le_mul_of_nonneg_left ht (sq_nonneg R)]

end LogRank.ScaleModel
end

-- LogRank.ScaleAlgebra.Pad
noncomputable section
namespace LogRank.ScaleAlgebra
open SongZhang SongZhang.Gram PowersEntropy CubeJets Matrix Finset Real
open scoped Classical Matrix Kronecker

variable {W I A : Type} {n a b : ℕ}

lemma perm_of_count [Fintype A] (x y : A → W)
    (h : ∀ q : W → ℕ, ∑ k, q (x k) = ∑ k, q (y k)) :
    ∃ σ : Equiv.Perm A, x ∘ σ = y := by
  have hc (w : W) : Fintype.card {k // y k = w} = Fintype.card {k // x k = w} := by
    rw [Fintype.card_subtype,Fintype.card_subtype,card_filter,card_filter]
    exact (h (fun z => if z = w then 1 else 0)).symm
  let e (w : W) := Fintype.equivOfCardEq (hc w)
  refine ⟨(Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x)),?_⟩
  funext k
  exact (e (y k) ⟨k,rfl⟩).property

def pad (x : Graded W n) (k : Fin n) : Option W :=
  if h : k.val < x.1.val then some (x.2 ⟨k.val,h⟩) else none

lemma count_pad (x : Graded W n) (q : Option W → ℕ) :
    ∑ k, q (pad x k) = (∑ k, q (some (x.2 k))) + (n-x.1.val) * q none := by
  let f (k : ℕ) := q (if h : k < x.1.val then some (x.2 ⟨k,h⟩) else none)
  change ∑ k : Fin n, f k.val = _
  rw [Fin.sum_univ_eq_sum_range]
  have hn : x.1.val + (n-x.1.val) = n := by omega
  conv_lhs => rw [← hn,sum_range_add,← Fin.sum_univ_eq_sum_range]
  congr 1
  · exact sum_congr rfl fun k _ => by simp [f,k.isLt]
  · simp [f,not_lt_of_ge]

lemma pad_degree {x y : Graded W n} {σ : Equiv.Perm (Fin n)}
    (h : pad x ∘ σ = pad y) : x.1 = y.1 := by
  let q : Option W → ℕ := fun w => if w.isSome then 1 else 0
  have hh : ∑ k, q (pad x k) = ∑ k, q (pad y k) := by
    rw [← h]
    exact (Equiv.sum_comp σ (fun k => q (pad x k))).symm
  rw [count_pad,count_pad] at hh
  exact Fin.ext (by simpa [q] using hh)

lemma pad_injective : Function.Injective (pad (W := W) (n := n)) := by
  rintro ⟨d,x⟩ ⟨e,y⟩ h
  have he : d = e := pad_degree (σ := Equiv.refl _) h
  subst e
  congr 1
  funext k
  have hk := congrFun h ⟨k.val,by omega⟩
  simpa [pad,k.isLt] using hk

lemma pad_perm_iff (x y : Graded W n) : (∃ σ : Equiv.Perm (Fin n), pad x ∘ σ = pad y) ↔
    ∀ q : W → ℕ, ∑ k, q (x.2 k) = ∑ k, q (y.2 k) ∧ x.1 = y.1 := by
  constructor
  · rintro ⟨σ,hσ⟩ q
    refine ⟨?_,pad_degree hσ⟩
    let r : Option W → ℕ := fun w => Option.elim w 0 q
    have hh : ∑ k, r (pad x k) = ∑ k, r (pad y k) := by
      rw [← hσ]
      exact (Equiv.sum_comp σ (fun k => r (pad x k))).symm
    rw [count_pad,count_pad] at hh
    simpa [r] using hh
  · intro h
    apply perm_of_count
    intro q
    rw [count_pad,count_pad]
    exact congrArg₂ (· + ·) (h (q ∘ some)).1 (by rw [(h (q ∘ some)).2])

lemma pad_symm {u : Graded W n → ℝ}
    (hu : ∀ d : Fin (n+1), ∀ x (σ : Equiv.Perm (Fin d.val)), u ⟨d,x ∘ σ⟩ = u ⟨d,x⟩)
    (x y : Graded W n) (σ : Equiv.Perm (Fin n)) (hs : pad x ∘ σ = pad y) : u x = u y := by
  have had := (pad_perm_iff x y).mp ⟨σ,hs⟩
  rcases x with ⟨d,x⟩
  rcases y with ⟨e,y⟩
  have he : d = e := pad_degree hs
  subst e
  obtain ⟨τ,rfl⟩ := perm_of_count x y (fun q => (had q).1)
  exact (hu d x τ).symm

abbrev appendWord (x : Graded W a) (y : Graded W b) : Graded W (a+b) :=
  ⟨addDegree x.1 y.1,appendEquiv W x.1.val y.1.val (x.2,y.2)⟩

lemma pad_append (x : Graded W a) (y : Graded W b) :
    ∃ σ : Equiv.Perm (Fin (a+b)), pad (appendWord x y) ∘ σ =
      appendEquiv (Option W) a b (pad x,pad y) := by
  apply perm_of_count
  intro q
  rw [count_pad,appendEquiv_apply,Fin.sum_univ_add (f := fun k => q (Fin.append (pad x) (pad y) k))]
  simp only [appendWord,addDegree,appendEquiv_apply,Fin.append_left,Fin.append_right]
  rw [Fin.sum_univ_add]
  rw [count_pad,count_pad]
  simp only [Fin.append_left,Fin.append_right]
  rw [show a+b-(x.1.val+y.1.val) = a-x.1.val+(b-y.1.val) by omega,add_mul]
  omega

end LogRank.ScaleAlgebra
end

-- LogRank.ScaleModel.Power
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype I] {p q : ℕ}

abbrev Word (U : Type) (p : ℕ) := Fin p → U

def power (p : ℕ) (v : U → ℝ) : Word U p → ℝ :=
  pureTensor (fun _ => v)

omit [Fintype U] in
lemma power_apply (v : U → ℝ) (w : Word U p) : power p v w = ∏ i, v (w i) := rfl

omit [Fintype U] in
lemma power_smul (p : ℕ) (r : ℝ) (v : U → ℝ) :
    power p (r • v) = r^p • power p v := by
  ext w
  simp only [power_apply, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin]

lemma power_norm (p : ℕ) (v : U → ℝ) :
    vnorm (power p v) = vnorm v ^ p := by
  have h := product_norm (U := fun _ : Fin p => U) (fun _ => v)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  exact h

lemma power_fixed (p : ℕ) (v : U → ℝ) :
    symm U (Fin p) *ᵥ power p v = power p v := by
  apply symm_fixed
  intro x σ
  exact Equiv.prod_comp σ (fun i => v (x i))

omit [Fintype V] in
lemma power_map (p : ℕ) (A : Matrix V U ℝ) (v : U → ℝ) :
    tensorMap (fun _ : Fin p => A) *ᵥ power p v = power p (A *ᵥ v) :=
  tensorMap_apply _ _

abbrev Coeff (p : ℕ) (U H Z : Type) := Matrix Z (Word U p × H) ℝ

def canonical (A : Coeff p U H Z) : Coeff p U H Z :=
  A * (symm U (Fin p) ⊗ₖ (1 : Mat H))

def atPower (A : Coeff p U H Z) (v : U → ℝ) : Matrix Z H ℝ :=
  slice A (power p v)

omit [Fintype Z] in
lemma canonical_power (A : Coeff p U H Z) (v : U → ℝ) :
    atPower (canonical A) v = atPower A v := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, canonical, atPower, slice_apply, slice_apply, ← mulVec_mulVec,
    kron_prodVec, power_fixed, one_mulVec]

omit [Fintype Z] in
lemma canonical_entry (A : Coeff p U H Z) (z : Z) (w : Word U p) (h : H) :
    canonical A z (w,h) = (symm U (Fin p) *ᵥ (fun x => A z (x,h))) w := by
  rw [canonical, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply, mulVec_apply, dotProduct, mul_comm]
  exact sum_congr rfl fun i _ => congrArg (· * A z (i,h)) (congrFun (congrFun symm_tr w) i)

lemma Op.canonical {A : Coeff p U H Z} {R : ℝ} (h : Op A R) :
    Op (ScaleModel.canonical A) R :=
  h.on_right (by simpa only [mul_one] using
    (Op.of_small (symm_small (W := U) (A := Fin p))).kron (Op.one H))

private def multiplicity (w : Word U p) : U →₀ ℕ := ∑ i, Finsupp.single (w i) 1

omit [Fintype U] in
private lemma mult_eval (w : Word U p) (v : U → ℝ) :
    (multiplicity w).prod (fun j n => v j ^ n) = power p v w := by
  rw [power_apply, multiplicity]
  induction (univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, Finsupp.prod_add_index
      (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun j (n : ℕ) => v j ^ n) (pow_zero _), pow_one, ih]

omit [Fintype U] in
private lemma mult_count (w : Word U p) (f : U → ℕ) :
    (multiplicity w).sum (fun j n => f j * n) = ∑ i, f (w i) := by
  rw [multiplicity]
  induction (univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, Finsupp.sum_add_index
      (fun _ _ => mul_zero _) (fun _ _ _ _ => mul_add _ _ _),
      Finsupp.sum_single_index (mul_zero _), mul_one, ih]

omit [Fintype U] in
private lemma mult_perm {w z : Word U p} (h : multiplicity w = multiplicity z) :
    ∃ σ : Equiv.Perm (Fin p), w ∘ σ = z := by
  apply perm_of_count
  intro f
  rw [← mult_count, ← mult_count, h]

private def asPolynomial (a : Word U p → ℝ) : MvPolynomial U ℝ :=
  ∑ w, MvPolynomial.monomial (multiplicity w) (a w)

private lemma asPolynomial_eval (a : Word U p → ℝ) (v : U → ℝ) :
    MvPolynomial.eval v (asPolynomial a) = a ⬝ᵥ power p v := by
  simp only [asPolynomial, map_sum, MvPolynomial.eval_monomial, mult_eval, dotProduct]

private lemma asPolynomial_coeff {a : Word U p → ℝ}
    (h : ∀ w (σ : Equiv.Perm (Fin p)), a (w ∘ σ) = a w) (w : Word U p) :
    (asPolynomial a).coeff (multiplicity w) =
      ((univ.filter (fun z : Word U p => multiplicity z = multiplicity w)).card : ℝ) * a w := by
  simp only [asPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨σ, hσ⟩ := mult_perm (mem_filter.mp hz).2
  rw [← hσ, h]

lemma power_ext {a b : Word U p → ℝ}
    (ha : ∀ w (σ : Equiv.Perm (Fin p)), a (w ∘ σ) = a w)
    (hb : ∀ w (σ : Equiv.Perm (Fin p)), b (w ∘ σ) = b w)
    (h : ∀ v, a ⬝ᵥ power p v = b ⬝ᵥ power p v) : a = b := by
  have he : asPolynomial a = asPolynomial b := by
    apply MvPolynomial.funext
    intro v
    rw [asPolynomial_eval, asPolynomial_eval, h]
  funext w
  have hw := congrArg (fun Q : MvPolynomial U ℝ => Q.coeff (multiplicity w)) he
  rw [asPolynomial_coeff ha, asPolynomial_coeff hb] at hw
  apply mul_left_cancel₀ _ hw
  have hpos : 0 < (univ.filter (fun z : Word U p => multiplicity z = multiplicity w)).card :=
    card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  positivity

omit [Fintype Z] in
lemma canonical_ext {A B : Coeff p U H Z} (h : ∀ v, atPower A v = atPower B v) :
    canonical A = canonical B := by
  ext z ⟨w,j⟩
  rw [canonical_entry, canonical_entry]
  refine congrFun (power_ext (symm_invariant _) (symm_invariant _) ?_) w
  intro v
  have hv := congrArg (fun M : Matrix Z H ℝ => M z j) (h v)
  rw [atPower, atPower, slice_entry, slice_entry] at hv
  rwa [dotProduct_comm, mv_dot, symm_tr, power_fixed, dotProduct_comm, dotProduct_comm
    (symm _ _ *ᵥ _), mv_dot, symm_tr, power_fixed, dotProduct_comm (power _ _)]

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Split
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R : ℝ}

def popEquiv (U H : Type) (eq : p+q=n) :
    (Word U p × (Word U q × H)) ≃ Word U n × H := by
  subst n
  exact (Equiv.prodAssoc _ _ _).symm.trans ((appendEquiv U p q).prodCongr (Equiv.refl H))

omit [Fintype U] [Fintype H] in
lemma popEquiv_rfl (x : Word U p) (y : Word U q) (h : H) :
    popEquiv U H (rfl : p+q=p+q) (x,y,h) = (Fin.append x y,h) :=
  Prod.ext (appendEquiv_apply x y) rfl

def pop (A : Coeff n U H Z) (eq : p+q=n) :
    Coeff p U (Word U q × H) Z := A * push (popEquiv U H eq)

def pack (A : Coeff p U (Word U q × H) Z) (eq : p+q=n) :
    Coeff n U H Z := A * (push (popEquiv U H eq))ᵀ

lemma Op.pop {A : Coeff n U H Z} (h : Op A R) (eq : p+q=n) :
    Op (ScaleModel.pop A eq) R := h.on_right (Op.push (popEquiv U H eq).injective)

lemma Op.pack {A : Coeff p U (Word U q × H) Z} (h : Op A R) (eq : p+q=n) :
    Op (ScaleModel.pack A eq) R := h.on_right (Op.push (popEquiv U H eq).injective).transpose

omit [Fintype Z] in
lemma pop_entry (A : Coeff (p+q) U H Z) (z : Z) (x : Word U p) (y : Word U q) (h : H) :
    pop A (rfl : p+q=p+q) z (x,y,h) = A z (Fin.append x y,h) := by
  rw [pop, mul_push_apply, popEquiv_rfl]

omit [Fintype Z] in
lemma pop_append (A : Coeff (p+q) U H Z) (x : Fin p → U → ℝ) (y : Fin q → U → ℝ) :
    slice (slice (pop A (rfl : p+q=p+q)) (pureTensor x)) (pureTensor y) =
      slice A (pureTensor (Fin.append x y)) := by
  ext z h
  simp only [slice_entry, dotProduct, pop_entry, Finset.sum_mul]
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (appendEquiv U p q) _ _ ?_
  rintro ⟨i,j⟩
  rw [appendEquiv_apply, pureTensor_append, mul_assoc]
  congr 3
  · exact funext fun t => (Fin.append_left _ _ t).symm
  · exact funext fun t => (Fin.append_right _ _ t).symm

omit [Fintype Z] in
lemma pop_power (A : Coeff n U H Z) (eq : p+q=n) (x : U → ℝ) :
    atPower (atPower (pop A eq) x) x = atPower A x := by
  subst n
  have h : Fin.append (fun _ : Fin p => x) (fun _ : Fin q => x) = fun _ => x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  simpa only [atPower, power, h] using pop_append A (fun _ : Fin p => x) (fun _ : Fin q => x)

omit [Fintype Z] in
lemma pop_pack (A : Coeff p U (Word U q × H) Z) (eq : p+q=n) :
    pop (pack A eq) eq = A := by
  rw [pop, pack, Matrix.mul_assoc, push_gram (popEquiv U H eq).injective, Matrix.mul_one]

omit [Fintype Z] in
lemma pack_power (A : Coeff p U (Word U q × H) Z) (eq : p+q=n) (x : U → ℝ) :
    atPower (pack A eq) x = atPower (atPower A x) x := by
  rw [← pop_power (pack A eq) eq, pop_pack]

omit [Fintype Z] in
lemma canonical_perm (A : Coeff p U H Z) (z : Z) (w : Word U p) (j : H)
    (σ : Equiv.Perm (Fin p)) :
    canonical A z (w ∘ σ,j) = canonical A z (w,j) := by
  rw [canonical_entry, canonical_entry, symm_invariant]

omit [Fintype Z] in
lemma canonical_of_perm {A : Coeff p U H Z}
    (h : ∀ z w j (σ : Equiv.Perm (Fin p)), A z (w ∘ σ,j) = A z (w,j)) :
    canonical A = A := by
  ext z ⟨w,j⟩
  rw [canonical_entry, symm_fixed (v := fun x => A z (x,j)) (fun y σ => h z y j σ)]

omit [Fintype U] in
lemma append_precomp (x : Word U p) (y : Word U q)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    Fin.append (x ∘ σ) (y ∘ τ) = Fin.append x y ∘ appendPerm σ τ := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [appendPerm_left]
  · simp [appendPerm_right]

omit [Fintype Z] in
lemma pop_invariant (A : Coeff n U H Z) (eq : p+q=n) (x : Word U p) (y : Word U q)
    (z : Z) (j : H) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    pop (canonical A) eq z (x ∘ σ,y ∘ τ,j) = pop (canonical A) eq z (x,y,j) := by
  subst n
  rw [pop_entry, pop_entry, append_precomp, canonical_perm]

omit [Fintype Z] in
lemma canonical_slice (A : Coeff n U H Z) (eq : p+q=n) (v : Word U p → ℝ) :
    canonical (slice (pop (canonical A) eq) v) = slice (pop (canonical A) eq) v := by
  apply canonical_of_perm
  intro z w h σ
  rw [slice_entry, slice_entry]
  exact congrArg (· ⬝ᵥ v) (funext fun x => pop_invariant A eq x w z h (Equiv.refl _) σ)

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Taylor
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R : ℝ}

omit [Fintype Z] in
lemma atPower_coef_smul (A : Coeff p U H Z) (a : ℝ) (u : U → ℝ) :
    atPower (a • A) u = a • atPower A u := by
  rw [atPower, atPower, slice, slice, Matrix.smul_mul]

omit [Fintype Z] in
lemma atPower_add (A B : Coeff p U H Z) (u : U → ℝ) :
    atPower (A+B) u = atPower A u + atPower B u := by
  rw [atPower, atPower, atPower, slice, slice, slice, Matrix.add_mul]

omit [Fintype Z] in
lemma atPower_sum {I : Type} (s : Finset I) (A : I → Coeff p U H Z) (u : U → ℝ) :
    atPower (∑ i ∈ s, A i) u = ∑ i ∈ s, atPower (A i) u := by
  simp only [atPower, slice, Matrix.sum_mul]

omit [Fintype Z] in
lemma atPower_smul (A : Coeff p U H Z) (a : ℝ) (u : U → ℝ) :
    atPower A (a • u) = a^p • atPower A u := by
  rw [atPower, atPower, power_smul, slice_smul]

lemma Op.atPower {A : Coeff p U H Z} (h : Op A R) (u : U → ℝ) :
    Op (ScaleModel.atPower A u) (R * vnorm u ^ p) := by
  rw [← power_norm]
  exact h.slice _

omit [Fintype U] in
lemma pureTensor_perm (v : Fin p → U → ℝ) (σ : Equiv.Perm (Fin p)) (x : Word U p) :
    pureTensor (v ∘ σ) (x ∘ σ) = pureTensor v x :=
  Equiv.prod_comp σ (fun i => v i (x i))

omit [Fintype Z] in
lemma slice_perm (A : Coeff p U H Z) (v : Fin p → U → ℝ) (σ : Equiv.Perm (Fin p)) :
    slice (canonical A) (pureTensor (v ∘ σ)) = slice (canonical A) (pureTensor v) := by
  ext z j
  simp only [slice_entry, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl U)) _ _ fun x => ?_
  let y := x ∘ σ.symm
  have he : x = y ∘ σ := (funext fun i => by simp [y]).symm
  change _ = canonical A z (y,j) * pureTensor v y
  conv_lhs => rw [he]
  rw [canonical_perm, pureTensor_perm]

omit [Fintype U] in
lemma pureTensor_add (u v : Fin p → U → ℝ) :
    pureTensor (fun i => u i + v i) =
      ∑ s ∈ (univ : Finset (Fin p)).powerset, pureTensor (fun i => if i ∈ s then v i else u i) := by
  ext x
  simp only [pureTensor, Finset.sum_apply, Pi.add_apply]
  simp_rw [add_comm (u _ _)]
  rw [Finset.prod_add (fun i => v i (x i)) (fun i => u i (x i))]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

omit [Fintype U] in
lemma append_subset (s : Finset (Fin (p+q))) (u v : U → ℝ) (hs : s.card=q) :
    ∃ σ : Equiv.Perm (Fin (p+q)),
      (fun i => if i ∈ s then v else u) ∘ σ =
      Fin.append (fun _ : Fin p => u) (fun _ : Fin q => v) := by
  apply perm_of_count
  intro f
  conv_rhs => rw [Fin.sum_univ_add]
  conv_lhs => rw [← sum_sdiff (subset_univ s)]
  rw [sum_congr rfl (fun i hi => congrArg f (ite_eq_right (mem_sdiff.mp hi).2)),
    sum_congr rfl (fun i hi => congrArg f (ite_eq_left hi))]
  simp [card_sdiff_of_subset (subset_univ s), hs]

def jet (A : Coeff n U H Z) (u : U → ℝ) (p : ℕ) : Coeff p U H Z :=
  if hp : p ≤ n then
    (n.choose p : ℝ) • atPower (pop (canonical A) (Nat.sub_add_cancel hp)) u
  else 0

omit [Fintype Z] in
lemma jet_eq (A : Coeff n U H Z) (u : U → ℝ) (hp : p ≤ n) :
    jet A u p = (n.choose p : ℝ) • atPower (pop (canonical A) (Nat.sub_add_cancel hp)) u :=
  dite_eq_left hp

omit [Fintype Z] in
lemma canonical_jet (A : Coeff n U H Z) (u : U → ℝ) (p : ℕ) :
    canonical (jet A u p) = jet A u p := by
  by_cases hp : p ≤ n
  · rw [jet_eq A u hp, atPower, canonical, Matrix.smul_mul, ← canonical, canonical_slice]
  · simp [jet, hp, canonical]

lemma Op.jet {A : Coeff n U H Z} (h : Op A R) (u : U → ℝ) (hp : p ≤ n) :
    Op (ScaleModel.jet A u p) (n.choose p * (R * vnorm u ^ (n-p))) := by
  rw [jet_eq _ _ hp]
  exact ((h.canonical.pop _).atPower _).scale (by positivity)

omit [Fintype Z] in
lemma subset_power (A : Coeff n U H Z) (eq : p+q=n) (s : Finset (Fin n))
    (hs : s.card = q) (u v : U → ℝ) :
    slice (canonical A) (pureTensor (fun i => if i ∈ s then v else u)) =
      atPower (atPower (pop (canonical A) eq) u) v := by
  subst n
  obtain ⟨σ, hσ⟩ := append_subset s u v hs
  rw [← slice_perm _ _ σ, hσ, ← pop_append]
  rfl

omit [Fintype Z] in
lemma slice_sum {I : Type} (A : Matrix Z (U × H) ℝ) (s : Finset I) (v : I → U → ℝ) :
    slice A (∑ i ∈ s, v i) = ∑ i ∈ s, slice A (v i) := by
  ext z h
  simp only [slice_entry, dotProduct_sum, Matrix.sum_apply]

omit [Fintype Z] in
lemma atPower_taylor (A : Coeff n U H Z) (u v : U → ℝ) :
    atPower A (u+v) = ∑ p ∈ range (n+1), atPower (jet A u p) v := by
  rw [← canonical_power, atPower, power, pureTensor_add (fun _ => u) (fun _ => v), slice_sum,
    sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p ≤ n := by simpa using hp
  rw [jet_eq A u hp', atPower_coef_smul]
  have hc : (powersetCard p (univ : Finset (Fin n))).card = n.choose p := by simp
  rw [← hc, Nat.cast_smul_eq_nsmul, ← sum_const]
  exact sum_congr rfl fun s hs => subset_power A _ s (mem_powersetCard.mp hs).2 u v

omit [Fintype Z] in
lemma atPower_line (A : Coeff n U H Z) (u v : U → ℝ) (t : ℝ) :
    atPower A (u + t • v) = ∑ p ∈ range (n+1), t^p • atPower (jet A u p) v := by
  rw [atPower_taylor]
  exact sum_congr rfl fun i _ => atPower_smul _ _ _

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Representation
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V J : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype J] {p q n : ℕ} {R D : ℝ}

omit [Fintype Z] in
lemma atPower_transform (A : Coeff p U H Z) (B : Matrix U V ℝ) (C : Matrix H J ℝ)
    (v : V → ℝ) :
    atPower (A * (tensorMap (fun _ : Fin p => B) ⊗ₖ C)) v = atPower A (B *ᵥ v) * C := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, atPower, slice_apply, ← mulVec_mulVec, kron_prodVec, power_map,
    ← mulVec_mulVec, slice_apply]

omit [Fintype Z] in
lemma atPower_input (A : Coeff p U H Z) (B : Matrix H J ℝ) (v : U → ℝ) :
    atPower (A * ((1 : Mat (Word U p)) ⊗ₖ B)) v = atPower A v * B :=
  by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, atPower, slice_apply, ← mulVec_mulVec, kron_prodVec, one_mulVec,
    ← mulVec_mulVec, slice_apply]

omit [Fintype V] in
lemma atPower_output (B : Matrix V H ℝ) (A : Coeff p U Z H) (u : U → ℝ) :
    atPower (B*A) u = B * atPower A u := by
  simp only [atPower, slice, Matrix.mul_assoc]

def Rep (p : ℕ) (f : (U → ℝ) → Matrix Z H ℝ) (R : ℝ) : Prop :=
  ∃ A : Coeff p U H Z, Op A R ∧ ∀ v, atPower A v = f v

lemma Op.rep {A : Coeff p U H Z} (h : Op A R) : Rep p (ScaleModel.atPower A) R := ⟨A,h,fun _ => rfl⟩

lemma Op.rep_const {A : Matrix Z H ℝ} (h : Op A R) (U : Type) [Fintype U] :
    Rep 0 (fun _ : U → ℝ => A) R := by
  let e : H → Word U 0 × H := fun i => (Fin.elim0, i)
  refine ⟨A * (ScaleAlgebra.push e)ᵀ, h.on_right (Op.push (f := e)
    (fun _ _ h => congrArg Prod.snd h)).transpose, ?_⟩
  intro v
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [ScaleModel.atPower, slice_apply, ← mulVec_mulVec]
  congr 1
  ext j
  simp [push_tr_apply, e, prodVec, power_apply]

lemma Op.tensorPow {A : Matrix V U ℝ} (h : Op A R) (p : ℕ) :
    Op (tensorMap (fun _ : Fin p => A)) (R^p) := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    Op.product (I := Fin p) (A := fun _ => A) (a := fun _ => R) (fun _ => h)

lemma Op.composePower {A : Coeff p U H Z} {B : Coeff q U J H}
    (h : Op A R) (g : Op B D) (eq : p+q=n) :
    Op (ScaleModel.pack (A * ((1 : Mat (Word U p)) ⊗ₖ B)) eq) (R*D) := by
  simpa only [one_mul] using (h.comp ((Op.one _).kron g)).pack eq

namespace Rep
variable {f g : (U → ℝ) → Matrix Z H ℝ}

lemma nn (h : Rep p f R) : 0 ≤ R := by
  obtain ⟨_, ha, _⟩ := h
  exact ha.nn

lemma mono (h : Rep p f R) (hd : R ≤ D) : Rep p f D := by
  obtain ⟨A, ha, hA⟩ := h
  exact ⟨A, ha.mono hd, hA⟩

lemma congr (h : Rep p f R) (hg : ∀ v, f v = g v) : Rep p g R :=
  funext hg ▸ h

lemma zero (p : ℕ) : Rep p (fun _ : U → ℝ => (0 : Matrix Z H ℝ)) 0 :=
  ⟨0, Op.zero _ _, by simp [atPower, slice]⟩

lemma smul (h : Rep p f R) (a : ℝ) : Rep p (fun v => a • f v) (|a| * R) := by
  obtain ⟨A, ha, hA⟩ := h
  exact ⟨a • A, ha.smul _, fun v => by rw [atPower_coef_smul, hA]⟩

lemma scale (h : Rep p f R) {a : ℝ} (ha : 0 ≤ a) : Rep p (fun v => a • f v) (a*R) := by
  simpa only [abs_of_nonneg ha] using h.smul a

lemma add (h : Rep p f R) (j : Rep p g D) : Rep p (fun v => f v + g v) (R+D) := by
  obtain ⟨A, ha, hA⟩ := h
  obtain ⟨B, hb, hB⟩ := j
  exact ⟨A+B, ha.add hb, fun v => by rw [atPower_add, hA, hB]⟩

lemma output (h : Rep p f R) {A : Matrix V Z ℝ} (ha : Op A D) :
    Rep p (fun v => A * f v) (D*R) := by
  obtain ⟨B, hb, hB⟩ := h
  exact ⟨A*B, ha.comp hb, fun v => by rw [atPower_output, hB]⟩

lemma input (h : Rep p f R) {B : Matrix H J ℝ} (hb : Op B D) :
    Rep p (fun v => f v * B) (R*D) := by
  obtain ⟨A, ha, hA⟩ := h
  refine ⟨A * ((1 : Mat (Word U p)) ⊗ₖ B), ?_, fun v => by rw [atPower_input, hA]⟩
  simpa only [one_mul] using ha.comp ((Op.one _).kron hb)

lemma pre (h : Rep p f R) {B : Matrix U V ℝ} (hb : Op B D) :
    Rep p (fun v => f (B *ᵥ v)) (R*D^p) := by
  obtain ⟨A, ha, hA⟩ := h
  refine ⟨A * (tensorMap (fun _ : Fin p => B) ⊗ₖ (1 : Mat H)), ?_,
    fun v => by rw [atPower_transform, hA, Matrix.mul_one]⟩
  simpa only [mul_one] using ha.comp ((hb.tensorPow p).kron (Op.one _))

lemma mul (h : Rep p f R) {g : (U → ℝ) → Matrix H J ℝ} (j : Rep q g D) (eq : p+q=n) :
    Rep n (fun v => f v * g v) (R*D) := by
  obtain ⟨A, ha, hA⟩ := h
  obtain ⟨B, hb, hB⟩ := j
  refine ⟨_, ha.composePower hb eq, fun v => ?_⟩
  rw [pack_power, atPower_input, atPower_output, hA, hB]

lemma sum {I : Type} {s : Finset I} {F : I → (U → ℝ) → Matrix Z H ℝ} {r : I → ℝ}
    (h : ∀ i ∈ s, Rep p (F i) (r i)) :
    Rep p (fun v => ∑ i ∈ s, F i v) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (U := U) (Z := Z) (H := H) p)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma sum_bound {I : Type} {s : Finset I} {F : I → (U → ℝ) → Matrix Z H ℝ}
    (h : ∀ i ∈ s, Rep p (F i) R) :
    Rep p (fun v => ∑ i ∈ s, F i v) (s.card*R) := by
  simpa only [sum_const, nsmul_eq_mul] using Rep.sum (r := fun _ => R) h

lemma canonical {A : Coeff p U H Z} (h : Rep p (atPower A) R) :
    Op (ScaleModel.canonical A) R := by
  obtain ⟨B, hb, hB⟩ := h
  rw [← canonical_ext hB]
  exact hb.canonical

end Rep
end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Series
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V J I : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype J] {p q n : ℕ} {R D P S : ℝ}

private lemma coeff_match {s : Finset I} {d : I → ℕ} {f : ℕ → ℝ} {g : I → ℝ}
    (h : ∀ t : ℝ, ∑ i ∈ range (n+1), t^i * f i = ∑ i ∈ s, t^(d i) * g i)
    (hp : p ≤ n) : f p = ∑ i ∈ s with d i = p, g i := by
  have he : ∑ i ∈ range (n+1), Polynomial.monomial i (f i) =
      ∑ i ∈ s, Polynomial.monomial (d i) (g i) := by
    apply Polynomial.funext
    intro t
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using h t
  have hh := congrArg (fun Q : Polynomial ℝ => Q.coeff p) he
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply] at hh
  simpa [sum_filter, hp] using hh

omit [Fintype Z] [Fintype H] in
lemma matrix_coeff {s : Finset I} {d : I → ℕ} {f : ℕ → Matrix Z H ℝ} {g : I → Matrix Z H ℝ}
    (h : ∀ t : ℝ, ∑ i ∈ range (n+1), t^i • f i = ∑ i ∈ s, t^(d i) • g i)
    (hp : p ≤ n) : f p = ∑ i ∈ s with d i = p, g i := by
  ext z j
  rw [Matrix.sum_apply]
  refine coeff_match (f := fun i => f i z j) (g := fun i => g i z j) ?_ hp
  intro t
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun A : Matrix Z H ℝ => A z j) (h t)

omit [Fintype Z] in
lemma jet_coeff {A : Coeff n U H Z} {u v : U → ℝ}
    {s : Finset I} {d : I → ℕ} {g : I → Matrix Z H ℝ}
    (h : ∀ t : ℝ, atPower A (u + t • v) = ∑ i ∈ s, t^(d i) • g i)
    (hp : p ≤ n) : atPower (jet A u p) v = ∑ i ∈ s with d i = p, g i :=
  matrix_coeff (f := fun i => atPower (jet A u i) v) (fun t =>
    (atPower_line A u v t).symm.trans (h t)) hp

omit [Fintype Z] in
lemma jet_unique {A : Coeff n U H Z} {u v : U → ℝ} {g : ℕ → Matrix Z H ℝ}
    (h : ∀ t : ℝ, atPower A (u + t • v) = ∑ i ∈ range (n+1), t^i • g i)
    (hp : p ≤ n) : atPower (jet A u p) v = g p := by
  simpa [hp] using jet_coeff (d := id) h hp

lemma jet_bound {A : Coeff n U H Z} {u : U → ℝ} {p : ℕ}
    (h : Rep p (atPower (jet A u p)) R) : Op (jet A u p) R := by
  simpa only [canonical_jet] using h.canonical

lemma jet_estimate {A : Coeff n U H Z} {u : U → ℝ} {s : Finset I}
    {d : I → ℕ} {F : I → (U → ℝ) → Matrix Z H ℝ} {r : I → ℝ}
    (h : ∀ v (t : ℝ), atPower A (u + t • v) = ∑ i ∈ s, t^(d i) • F i v)
    (hp : p ≤ n) (hr : ∀ i ∈ s, d i = p → Rep p (F i) (r i)) :
    Op (jet A u p) (∑ i ∈ s with d i = p, r i) := by
  have hs : ∀ i ∈ s.filter (fun i => d i = p), Rep p (F i) (r i) :=
    fun i hi => hr i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  apply jet_bound
  exact (Rep.sum hs).congr fun v => (jet_coeff (d := d) (g := fun i => F i v) (h v) hp).symm

lemma jet_estimate_count {A : Coeff n U H Z} {u : U → ℝ} {s : Finset I}
    {d : I → ℕ} {F : I → (U → ℝ) → Matrix Z H ℝ}
    (h : ∀ v (t : ℝ), atPower A (u + t • v) = ∑ i ∈ s, t^(d i) • F i v)
    (hp : p ≤ n) (hR : 0 ≤ R) (hr : ∀ i ∈ s, d i = p → Rep p (F i) R) :
    Op (jet A u p) (s.card * R) := by
  apply (jet_estimate (r := fun _ => R) h hp hr).mono
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) hR

omit [Fintype Z] in
lemma jet_zero (A : Coeff n U H Z) (u v : U → ℝ) :
    atPower (jet A u 0) v = atPower A u := by
  have h := subset_power A (Nat.sub_add_cancel (Nat.zero_le n)) ∅ rfl u v
  rw [jet_eq _ _ (Nat.zero_le n), atPower_coef_smul, ← h, ← canonical_power A]
  simp [atPower, power]

omit [Fintype Z] in
lemma jet_top (A : Coeff n U H Z) (u v : U → ℝ) :
    atPower (jet A u n) v = atPower A v := by
  have h := subset_power A (Nat.sub_add_cancel (le_refl n)) univ (by simp) u v
  rw [jet_eq _ _ le_rfl, atPower_coef_smul, ← h, ← canonical_power A]
  simp [atPower, power]

omit [Fintype Z] in
lemma jet_top_eq (A : Coeff n U H Z) (u : U → ℝ) :
    jet A u n = canonical A := by
  simpa only [canonical_jet] using canonical_ext (jet_top A u)

lemma op_jet_zero_iff (A : Coeff n U H Z) (u : U → ℝ) :
    Op (jet A u 0) P ↔ Op (atPower A u) P := by
  refine ⟨fun h => ?_, fun h => jet_bound ((h.rep_const U).congr fun v => (jet_zero A u v).symm)⟩
  simpa only [jet_zero, pow_zero, mul_one] using h.atPower u

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Caps
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V J : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype J] {p q n : ℕ} {R D P S M : ℝ}

def Caps (A : Coeff p U H Z) (u : U → ℝ) (P S : ℝ) : Prop :=
  ∀ i, i ≤ p → Op (jet A u i) (P*S^i)

variable {A B : Coeff p U H Z} {u : U → ℝ}

lemma Caps.value (h : Caps A u P S) : Op (atPower A u) P := by
  simpa only [pow_zero, mul_one, op_jet_zero_iff] using h 0 (Nat.zero_le _)

lemma Caps.nn (h : Caps A u P S) : 0 ≤ P := h.value.nn

lemma Caps.raw (h : Caps A u P S) : Op (canonical A) (P*S^p) :=
  (jet_top_eq A u) ▸ h _ le_rfl

lemma Caps.mono (h : Caps A u P S) (hP : P ≤ R) (hs : 0 ≤ S) (hS : S ≤ D) :
    Caps A u R D := by
  intro i hi
  exact (h i hi).mono (mul_le_mul hP (pow_le_pow_left₀ hs hS _)
    (pow_nonneg hs _) (h.nn.trans hP))

omit [Fintype Z] in
lemma jet_congr (h : ∀ v, atPower A v = atPower B v) (u : U → ℝ) (i : ℕ) :
    jet A u i = jet B u i := by
  simp only [jet, canonical_ext h]

lemma Caps.congr (h : Caps A u P S) (e : ∀ v, atPower A v = atPower B v) :
    Caps B u P S := fun i hi => jet_congr e _ i ▸ h i hi

lemma Caps.canonical (h : Caps A u P S) : Caps (ScaleModel.canonical A) u P S :=
  h.congr fun v => (canonical_power A v).symm

omit [Fintype Z] in
lemma jet_at_smul (A : Coeff p U H Z) (u v : U → ℝ) (c : ℝ) (hi : n ≤ p) :
    atPower (jet (c • A) u n) v = c • atPower (jet A u n) v := by
  refine jet_unique (g := fun i => c • atPower (jet A u i) v) ?_ hi
  intro t
  rw [atPower_coef_smul, atPower_line, Finset.smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

lemma Caps.smul (h : Caps A u P S) (a : ℝ) : Caps (a • A) u (|a| * P) S := by
  intro i hi
  rw [mul_assoc]
  exact jet_bound (((h i hi).rep.smul a).congr fun v => (jet_at_smul A u v a hi).symm)

lemma Caps.scale (h : Caps A u P S) (ha : 0 ≤ R) : Caps (R • A) u (R*P) S := by
  simpa only [abs_of_nonneg ha] using h.smul R

omit [Fintype Z] in
lemma jet_at_add (A B : Coeff p U H Z) (u v : U → ℝ) (hi : n ≤ p) :
    atPower (jet (A+B) u n) v = atPower (jet A u n) v + atPower (jet B u n) v := by
  refine jet_unique (g := fun i => atPower (jet A u i) v + atPower (jet B u i) v) ?_ hi
  intro t
  rw [atPower_add]
  simp only [atPower_line, smul_add, sum_add_distrib]

lemma Caps.add (h : Caps A u P S) (g : Caps B u D S) : Caps (A+B) u (P+D) S := by
  intro i hi
  rw [add_mul]
  exact jet_bound (((h i hi).rep.add (g i hi).rep).congr fun v => (jet_at_add A B u v hi).symm)

omit [Fintype Z] in
lemma jet_at_input (A : Coeff p U H Z) (C : Matrix H J ℝ) (u v : U → ℝ) (hi : n ≤ p) :
    atPower (jet (A * ((1 : Mat (Word U p)) ⊗ₖ C)) u n) v =
      atPower (jet A u n) v * C := by
  refine jet_unique (g := fun i => atPower (jet A u i) v * C) ?_ hi
  intro t
  rw [atPower_input]
  simp only [atPower_line, Matrix.sum_mul, Matrix.smul_mul]

lemma Caps.input (h : Caps A u P S) {C : Matrix H J ℝ} (hc : Op C D) :
    Caps (A * ((1 : Mat (Word U p)) ⊗ₖ C)) u (P*D) S := by
  intro i hi
  rw [mul_right_comm]
  exact jet_bound (((h i hi).rep.input hc).congr fun v => (jet_at_input A C u v hi).symm)

omit [Fintype V] in
lemma jet_at_output (A : Coeff p U H Z) (C : Matrix V Z ℝ) (u v : U → ℝ) (hi : n ≤ p) :
    atPower (jet (C*A) u n) v = C * atPower (jet A u n) v := by
  refine jet_unique (g := fun i => C * atPower (jet A u i) v) ?_ hi
  intro t
  rw [atPower_output]
  simp only [atPower_line, Matrix.mul_sum, Matrix.mul_smul]

lemma Caps.output (h : Caps A u P S) {C : Matrix V Z ℝ} (hc : Op C D) :
    Caps (C*A) u (D*P) S := by
  intro i hi
  rw [mul_assoc]
  exact jet_bound (((h i hi).rep.output hc).congr fun v => (jet_at_output A C u v hi).symm)

def pre (A : Coeff p U H Z) (C : Matrix U V ℝ) : Coeff p V H Z :=
  A * (tensorMap (fun _ : Fin p => C) ⊗ₖ (1 : Mat H))

omit [Fintype Z] in
lemma atPower_pre (A : Coeff p U H Z) (C : Matrix U V ℝ) (v : V → ℝ) :
    atPower (pre A C) v = atPower A (C *ᵥ v) := by
  rw [pre, atPower_transform, Matrix.mul_one]

omit [Fintype Z] in
lemma jet_at_pre (A : Coeff p U H Z) (C : Matrix U V ℝ) (u v : V → ℝ) (hi : n ≤ p) :
    atPower (jet (pre A C) u n) v = atPower (jet A (C *ᵥ u) n) (C *ᵥ v) := by
  refine jet_unique (g := fun i => atPower (jet A (C *ᵥ u) i) (C *ᵥ v)) ?_ hi
  intro t
  rw [atPower_pre, Matrix.mulVec_add, Matrix.mulVec_smul, atPower_line]

lemma Caps.pre {C : Matrix U V ℝ} {v : V → ℝ} (h : Caps A (C *ᵥ v) P S) (hc : Op C D) :
    Caps (ScaleModel.pre A C) v P (S*D) := by
  intro i hi
  rw [mul_pow, ← mul_assoc]
  exact jet_bound (((h i hi).rep.pre hc).congr fun w => (jet_at_pre A C v w hi).symm)

def compose (A : Coeff p U H Z) (B : Coeff q U J H) (eq : p+q=n) : Coeff n U J Z :=
  pack (A * ((1 : Mat (Word U p)) ⊗ₖ B)) eq

omit [Fintype Z] in
lemma atPower_compose (A : Coeff p U H Z) (B : Coeff q U J H) (eq : p+q=n) (u : U → ℝ) :
    atPower (compose A B eq) u = atPower A u * atPower B u := by
  rw [compose, pack_power, atPower_input, atPower_output]

omit [Fintype Z] in
lemma compose_line (A : Coeff p U H Z) (B : Coeff q U J H) (eq : p+q=n)
    (u v : U → ℝ) (t : ℝ) :
    atPower (compose A B eq) (u + t • v) =
      ∑ ij ∈ range (p+1) ×ˢ range (q+1), t^(ij.1+ij.2) •
        (atPower (jet A u ij.1) v * atPower (jet B u ij.2) v) := by
  rw [atPower_compose, atPower_line, atPower_line, Finset.sum_product, Matrix.sum_mul]
  simp only [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, pow_add, mul_comm (t ^ _) (t ^ _)]

lemma Caps.mul {B : Coeff q U J H} (ha : Caps A u P S) (hb : Caps B u D S) (hs : 0 ≤ S) (eq : p+q=n) :
    Caps (compose A B eq) u (((p:ℝ)+1)*(q+1)*(P*D)) S := by
  intro i hi
  have hnn := mul_nonneg (mul_nonneg ha.nn hb.nn) (pow_nonneg hs i)
  rw [mul_assoc (_*_) (P*D)]
  have hc : (((range (p+1) ×ˢ range (q+1)).card):ℝ) = (p+1:ℝ)*(q+1) := by simp
  rw [← hc]
  apply jet_estimate_count (s := range (p+1) ×ˢ range (q+1))
    (d := fun ij => ij.1 + ij.2)
    (F := fun ij v => atPower (jet A u ij.1) v * atPower (jet B u ij.2) v)
    (compose_line A B eq u) hi hnn
  rintro ⟨j,k⟩ hjk rfl
  simp only [mem_product,mem_range,Nat.lt_succ_iff] at hjk
  rw [pow_add, mul_mul_mul_comm]
  exact (ha j hjk.1).rep.mul (hb k hjk.2).rep rfl

lemma Caps.upgrade (h : Caps A u P S) (hP : 1 ≤ P) (hs : 0 ≤ S)
    (hm : 1 ≤ M) (hv : Op (atPower A u) M) : Caps A u M (P*S) := by
  intro i hi
  cases i with
  | zero => simpa only [pow_zero, mul_one, op_jet_zero_iff] using hv
  | succ j =>
    apply (h _ hi).mono
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs _)
    exact (le_self_pow₀ hP (Nat.succ_ne_zero j)).trans
      (le_mul_of_one_le_left (pow_nonneg h.nn _) hm)

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.MeanPower
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {X U V H Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {a b : ℝ}

lemma E_square (μ : Law X) (f : X → ℝ) : (μ.E f)^2 ≤ μ.E (fun x => (f x)^2) := by
  have h := μ.E_nonneg fun x => sq_nonneg (μ.E f - f x)
  simp only [sub_sq, Law.E_add, Law.E_sub, Law.E_mul_left, Law.E_const] at h
  linarith only [h]

lemma Bdd.mean (h : Bdd μ u a) : vnorm (Gram.mean μ u) ≤ a :=
  (vnorm_mean μ u).trans (μ.E_le_of_forall_le h)

lemma Op.average {A : X → Matrix Z H ℝ} (ha : 0 ≤ a)
    (h : ∀ x, 0 < μ x → Op (A x) a) : Op (∑ x, μ x • A x) a := by
  refine ⟨ha, fun v => ?_⟩
  rw [sum_mulVec]
  simp only [smul_mulVec]
  exact (vnorm_mean μ (fun x => A x *ᵥ v)).trans (μ.E_le_of_forall_le fun x hx => (h x hx).apply v)

lemma Spread.mean (h : Spread μ u (a^2)) (ha : 0 ≤ a) :
    vnorm (Gram.mean μ u) ≤ a := by
  let y := Gram.mean μ u
  have hy : μ.E (fun x => u x ⬝ᵥ y) = y ⬝ᵥ y := by
    conv_rhs => lhs; unfold y
    simp only [Gram.mean, sum_dotProduct, smul_dotProduct, smul_eq_mul, Law.E, y]
  have he := (E_square μ (fun x => u x ⬝ᵥ y)).trans (h y)
  rw [hy] at he
  rw [vnorm_iff ha]
  exact le_of_not_gt fun hc => by
    have hp := (sq_nonneg a).trans_lt hc
    exact (not_lt_of_ge he) (by rw [sq (y ⬝ᵥ y)]; exact mul_lt_mul_of_pos_right hc hp)

lemma Spread.mean_product (h : Spread μ u (a^2)) (ha : 0 ≤ a)
    (hB : Bdd μ v b) (hb : 0 ≤ b) :
    vnorm (Gram.mean μ (fun x => prodVec (u x) (v x))) ≤ a*b := by
  let A := moment μ v u
  have hid : asMat (Gram.mean μ (fun x => prodVec (u x) (v x))) = Aᵀ := by
    ext i j
    simp only [asMat, of_apply, A, moment, Gram.mean, transpose_apply, Finset.sum_apply,
      Matrix.sum_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_apply, prodVec,
      mul_comm]
  have hsq : hs2 A = μ.E (fun x => v x ⬝ᵥ (A *ᵥ u x)) := by
    rw [hs2_tr, trace_mul_comm]
    simpa only [transpose_transpose] using moment_test μ v u Aᵀ
  have hdom : μ.E (fun x => (v x ⬝ᵥ (A *ᵥ u x))^2) ≤
      b^2 * μ.E (fun x => vnorm (A *ᵥ u x)^2) := by
    rw [← Law.E_mul_left]
    refine μ.E_mono fun x hx => ?_
    rw [vnorm_sq]
    exact (dot_cs _ _).trans (mul_le_mul_of_nonneg_right
      ((vnorm_iff hb).mp (hB x hx)) (dot_nn _))
  have hcost := (E_square μ (fun x => v x ⬝ᵥ (A *ᵥ u x))).trans
    (hdom.trans (mul_le_mul_of_nonneg_left (h.image A) (sq_nonneg _)))
  rw [← hsq, sq (hs2 A), ← mul_assoc, mul_comm (b^2), ← mul_pow] at hcost
  rw [vnorm_iff (mul_nonneg ha hb), ← asMat_cost, hid, hs2_transpose]
  exact le_of_not_gt fun hc => (not_lt_of_ge hcost)
    (mul_lt_mul_of_pos_right hc ((sq_nonneg _).trans_lt hc))

omit [Fintype U] [Fintype V] in
lemma centered_product (μ : Law X) (u : X → U → ℝ) (v : X → V → ℝ) :
    Gram.mean μ (fun x => prodVec (u x) (v x)) -
      prodVec (Gram.mean μ u) (Gram.mean μ v) =
        Gram.mean μ (fun x => prodVec (u x - Gram.mean μ u) (v x)) := by
  ext i
  simp only [Gram.mean, prodVec, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [Fintype V] in
lemma mean_matrix (μ : Law X) (A : Matrix V U ℝ) (u : X → U → ℝ) :
    Gram.mean μ (fun x => A *ᵥ u x) = A *ᵥ Gram.mean μ u := by
  simp only [Gram.mean, mulVec_sum, Matrix.mulVec_smul]

lemma power_succ (p : ℕ) (u : U → ℝ) :
    power (p+1) u = push (Fin.consEquiv (fun _ : Fin (p+1) => U)) *ᵥ prodVec u (power p u) := by
  funext x
  rw [push_apply, power_apply, Fin.prod_univ_succ]
  rfl

lemma vnorm_triangle (x y z : U → ℝ) :
    vnorm (x-z) ≤ vnorm (x-y) + vnorm (y-z) := by
  simpa only [sub_add_sub_cancel] using vnorm_add (x-y) (y-z)

lemma vnorm_prod_change (u : U → ℝ) (v w : V → ℝ) :
    vnorm (prodVec u v - prodVec u w) = vnorm u * vnorm (v-w) := by
  rw [← vnorm_prod]
  congr 1
  funext i
  simp [prodVec, mul_sub]

lemma Bdd.power (h : Bdd μ u 1) (p : ℕ) :
    Bdd μ (fun x => ScaleModel.power p (u x)) 1 := by
  intro x hx
  rw [power_norm]
  exact pow_le_one₀ (vnorm_nn _) (h x hx)

lemma mean_power_error (hu : Bdd μ u 1)
    (h : Spread μ (fun x => u x - mean μ u) (a^2)) (ha : 0 ≤ a) (p : ℕ) :
    vnorm (mean μ (fun x => power p (u x)) - power p (mean μ u)) ≤ p*a := by
  induction p with
  | zero =>
    have hh : mean μ (fun x => power 0 (u x)) = power 0 (mean μ u) := by
      funext w
      simp [mean, Finset.sum_apply, power_apply, μ.total]
    simp [hh]
  | succ p ih =>
    simp only [power_succ, mean_matrix, ← Matrix.mulVec_sub]
    refine (vnorm_small (push_small (Fin.consEquiv _).injective) _).trans ?_
    refine (vnorm_triangle _ (prodVec (mean μ u) (mean μ (fun x => power p (u x)))) _).trans ?_
    rw [centered_product, vnorm_prod_change]
    have hh := h.mean_product ha (hu.power p) zero_le_one
    have hq := (mul_le_of_le_one_left (vnorm_nn _) hu.mean).trans ih
    push_cast
    linarith only [hh,hq]

omit [Fintype Z] in
lemma slice_mean (μ : Law X) (A : Matrix Z (U × H) ℝ) (u : X → U → ℝ) :
    slice A (mean μ u) = ∑ x, μ x • slice A (u x) := by
  simp only [mean, slice_sum, slice_smul]

omit [Fintype Z] in
lemma slice_sub (A : Matrix Z (U × H) ℝ) (u v : U → ℝ) :
    slice A (u-v) = slice A u - slice A v := by
  ext i j
  rw [Matrix.sub_apply, slice_entry, slice_entry, slice_entry, dotProduct_sub]

lemma Op.shift_center {p : ℕ} {A : Coeff p U H Z} (hA : Op A b)
    (hu : Bdd μ u 1) (h : Spread μ (fun x => u x - Gram.mean μ u) (a^2)) (ha : 0 ≤ a) :
    Op ((∑ x, μ x • ScaleModel.atPower A (u x)) - ScaleModel.atPower A (Gram.mean μ u))
      (b*(p*a)) := by
  simp only [ScaleModel.atPower, ← slice_mean, ← slice_sub]
  exact (hA.slice _).mono (mul_le_mul_of_nonneg_left (mean_power_error hu h ha p) hA.nn)

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Shifted
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {u : X → U → ℝ} {a b P S : ℝ} {p q i j : ℕ} {A : Coeff p U H Z}

lemma choose_bound (n i : ℕ) : (n.choose i : ℝ) ≤ 2^n := by
  exact_mod_cast Nat.choose_le_two_pow n i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma jet_mean_diff (hA : Op (canonical A) b)
    (hu : Bdd μ u 1) (h : Spread μ (fun x => u x - mean μ u) (a^2)) (ha : 0 ≤ a)
    (hi : i ≤ p) :
    Op ((∑ x, μ x • jet A (u x) i) - jet A (mean μ u) i) (2^p * (b*(p*a))) := by
  let B := pop (canonical A) (Nat.sub_add_cancel hi)
  have hB : Op B b := hA.pop (Nat.sub_add_cancel hi)
  have hshift : Op ((∑ x, μ x • atPower B (u x)) - atPower B (mean μ u))
      (b * ((p-i : ℕ) * a)) := Op.shift_center (A := B) hB hu h ha
  have hchoose : 0 ≤ (p.choose i : ℝ) := Nat.cast_nonneg _
  have hh := hshift.scale hchoose
  rw [smul_sub, Finset.smul_sum] at hh
  have he : (∑ x, μ x • jet A (u x) i) =
      ∑ x, (p.choose i : ℝ) • μ x • atPower B (u x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [jet_eq _ _ hi]
    exact smul_comm _ _ _
  rw [he, jet_eq _ _ hi]
  refine hh.mono ?_
  apply mul_le_mul (choose_bound _ _) _ _ (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) ha) hA.nn
  · exact mul_nonneg hA.nn (by positivity)

lemma caps_mean (hu : Bdd μ u 1) (h : Spread μ (fun x => u x - mean μ u) (a^2))
    (ha : 0 ≤ a) (hp : 1 ≤ P) (hs : 1 ≤ S)
    (hsmall : 2^p * (P*S^p*(p*a)) ≤ 1)
    (hc : ∀ x, 0 < μ x → Caps A (u x) P S) :
    Caps A (mean μ u) (2*P) S := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  intro i hi
  have hg := jet_mean_diff (hc x hx).raw hu h ha hi
  have hm := Op.average (μ := μ) (A := fun x => jet A (u x) i)
    (show 0 ≤ P*S^i by positivity) (fun x hx => hc x hx i hi)
  have hh := hm.sub (hg.mono hsmall)
  rw [sub_sub_cancel] at hh
  apply hh.mono
  have hi' := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hs (n := i))
  linarith only [hi']

omit [Fintype Z] in
lemma jet_large (A : Coeff p U H Z) (u : U → ℝ) (hi : p < i) :
    jet A u i = 0 := dite_eq_right (not_le.mpr hi)

omit [Fintype Z] in
lemma jet_smul_arg (A : Coeff p U H Z) (u : U → ℝ) (r : ℝ) (i : ℕ) :
    jet A (r • u) i = r^(p-i) • jet A u i := by
  by_cases hi : i ≤ p
  · rw [jet_eq _ _ hi, jet_eq _ _ hi, atPower_smul, smul_comm]
  · simp only [jet_large _ _ (lt_of_not_ge hi), smul_zero]

omit [Fintype Z] in
lemma atPower_affine (A : Coeff p U H Z) (u v : U → ℝ) (r t : ℝ) :
    atPower A (r • u + t • v) =
      ∑ i ∈ range (p+1), (r^(p-i) * t^i) • atPower (jet A u i) v := by
  rw [atPower_line]
  refine sum_congr rfl fun i _ => ?_
  rw [jet_smul_arg, atPower_coef_smul, smul_smul, mul_comm]

omit [Fintype Z] in
lemma atPower_line_long (A : Coeff p U H Z) (u v : U → ℝ) (t : ℝ) (hp : p ≤ q) :
    atPower A (u + t • v) = ∑ i ∈ range (q+1), t^i • atPower (jet A u i) v := by
  rw [atPower_line]
  refine sum_subset (range_mono (Nat.succ_le_succ hp)) fun i _ hi => ?_
  simp only [mem_range,not_lt] at hi
  simp [jet_large _ _ hi, atPower, slice]

omit [Fintype Z] in
lemma canonical_sum {I : Type} (s : Finset I) (B : I → Coeff p U H Z) :
    canonical (∑ i ∈ s, B i) = ∑ i ∈ s, canonical (B i) := by
  simp only [canonical, Matrix.sum_mul]

omit [Fintype Z] in

lemma jet_translate (A : Coeff p U H Z) (x y : U → ℝ) (hi : i ≤ p) :
    jet A x i = ∑ j ∈ range (p+1), jet (jet A y j) (x-y) i := by
  have he (v : U → ℝ) :
      atPower (jet A x i) v =
        atPower (∑ j ∈ range (p+1), jet (jet A y j) (x-y) i) v := by
    rw [atPower_sum]
    refine jet_unique (g := fun i => ∑ j ∈ range (p+1),
      atPower (jet (jet A y j) (x-y) i) v) ?_ hi
    intro t
    have hh : x + t • v = y + ((x-y) + t • v) := by abel
    rw [hh, atPower_taylor]
    simp only [Finset.smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j hj =>
      atPower_line_long _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [canonical_sum, canonical_jet] using canonical_ext he

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Linear
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R D : ℝ}

lemma power_dot (v w : U → ℝ) (p : ℕ) :
    power p v ⬝ᵥ power p w = (v ⬝ᵥ w)^p := by
  have h := product_dot (U := fun _ : Fin p => U) (fun _ => v) (fun _ => w)
  simp only [prod_const, card_univ, Fintype.card_fin] at h
  exact h

lemma atPower_inject (u v : U → ℝ) (p : ℕ) (H : Type) [Fintype H] [DecidableEq H] :
    atPower (inject (power p u) (1 : Mat H))ᵀ v = (u ⬝ᵥ v)^p • (1 : Mat H) := by
  ext i j
  rw [atPower, slice_entry, ← power_dot]
  simp only [dotProduct, transpose_apply, inject, of_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  by_cases he : i = j <;> simp [he, Ne.symm]

lemma Rep.scalar {u : U → ℝ} (hu : vnorm u ≤ D)
    (p : ℕ) (H : Type) [Fintype H] [DecidableEq H] :
    Rep p (fun v => (u ⬝ᵥ v)^p • (1 : Mat H)) (D^p) := by
  refine ⟨_, (Op.inject (power p u) H).transpose.mono ?_, fun v => atPower_inject u v p H⟩
  rw [power_norm]
  exact pow_le_pow_left₀ (vnorm_nn _) hu _

lemma Rep.scalePower {f : (U → ℝ) → Matrix Z H ℝ} {u : U → ℝ} (h : Rep p f R)
    (hu : vnorm u ≤ D) (eq : q+p=n) :
    Rep n (fun v => (u ⬝ᵥ v)^q • f v) (D^q*R) := by
  apply ((Rep.scalar hu q Z).mul h eq).congr
  intro v
  rw [Matrix.smul_mul, Matrix.one_mul]

omit [Fintype U] in
lemma outer_apply (v : U → ℝ) (w x : V → ℝ) :
    vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec]
  ext i
  simp [mul_comm]

lemma Op.outer {v : U → ℝ} {w : V → ℝ} (hv : vnorm v ≤ R) (hw : vnorm w ≤ D) :
    Op (vecMulVec v w) (R*D) := by
  have hr := (vnorm_nn _).trans hv
  have hd := (vnorm_nn _).trans hw
  refine ⟨mul_nonneg hr hd, fun x => ?_⟩
  rw [outer_apply, vnorm_scale, mul_comm, mul_assoc]
  apply mul_le_mul hv _ (abs_nonneg _) hr
  exact (dot_bound w x).trans (mul_le_mul_of_nonneg_right hw (vnorm_nn _))

def padVec (u : U → ℝ) : Option U → ℝ
  | none => 1/2
  | some i => u i / 2

def scalarCoord (U : Type) : Option U → ℝ
  | none => 2
  | some _ => 0

def tailCoord (U : Type) : Matrix U (Option U) ℝ := (2:ℝ) • (push some)ᵀ

lemma padVec_unit {u : U → ℝ} (h : vnorm u ≤ 1) : vnorm (padVec u) ≤ 1 := by
  have he : padVec u ⬝ᵥ padVec u = 1/4 + (u ⬝ᵥ u)/4 := by
    rw [dot_sq, Fintype.sum_option, dot_sq, Finset.sum_div]
    simp [padVec, div_pow]
    norm_num
  rw [vnorm_iff zero_le_one, he]
  linarith only [(vnorm_iff zero_le_one).mp h]

lemma tailCoord_apply (u : U → ℝ) : tailCoord U *ᵥ padVec u = u := by
  funext i
  rw [tailCoord, smul_mulVec, Pi.smul_apply, push_tr_apply, padVec, smul_eq_mul]
  ring

lemma tailCoord_op (U : Type) [Fintype U] : Op (tailCoord U) 2 := by
  simpa only [mul_one, tailCoord] using
    (Op.push (f := some) (@Option.some_injective U)).transpose.scale (show (0:ℝ) ≤ 2 by norm_num)

lemma scalarCoord_apply (u : U → ℝ) : scalarCoord U ⬝ᵥ padVec u = 1 := by
  simp [scalarCoord, padVec, dotProduct, Fintype.sum_option]

lemma scalarCoord_norm (U : Type) [Fintype U] : vnorm (scalarCoord U) ≤ 2 := by
  rw [vnorm_iff (by norm_num)]
  simp [scalarCoord, dotProduct, Fintype.sum_option]
  norm_num

def direction (C : Matrix U V ℝ) (ℓ : V → ℝ) (u : U → ℝ) := C - vecMulVec u ℓ

omit [Fintype U] in
lemma direction_apply (C : Matrix U V ℝ) (ℓ : V → ℝ) (u : U → ℝ) (v : V → ℝ) :
    direction C ℓ u *ᵥ v = C *ᵥ v - (ℓ ⬝ᵥ v) • u := by
  rw [direction, sub_mulVec, outer_apply]

lemma direction_op {C : Matrix U V ℝ} {ℓ : V → ℝ} {u : U → ℝ}
    (hC : Op C 2) (hl : vnorm ℓ ≤ 2) (hu : vnorm u ≤ 1) :
    Op (direction C ℓ u) 4 := by
  exact (hC.sub (Op.outer hu hl)).mono (by norm_num)

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Homogeneous
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R D : ℝ}

abbrev Family (U H Z : Type) := ∀ i : ℕ, Coeff i U H Z

def homogenize (q : ℕ) (A : Family U H Z) (r : ℝ) (u : U → ℝ) : Matrix Z H ℝ :=
  ∑ i ∈ range (q+1), r^(q-i) • atPower (A i) u

def translate (q : ℕ) (A : Family U H Z) (x : U → ℝ) : Family U H Z :=
  fun j => ∑ i ∈ range (q+1), jet (A i) x j

omit [Fintype Z] in
lemma homogenize_at (q : ℕ) (A : Family U H Z) (x : U → ℝ) :
    homogenize q A 1 x = ∑ i ∈ range (q+1), atPower (A i) x := by
  simp only [homogenize, one_pow, one_smul]

omit [Fintype Z] in
lemma weighted_shift (A : Coeff p U H Z) (hp : p ≤ q) (x v : U → ℝ) (r : ℝ) :
    r^(q-p) • atPower A (r • x + v) =
      ∑ j ∈ range (q+1), r^(q-j) • atPower (jet A x j) v := by
  rw [atPower_taylor, Finset.smul_sum]
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hp)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [jet_smul_arg, atPower_coef_smul, smul_smul, ← pow_add, show q-p+(p-i)=q-i by omega]
  · intro i _ hi
    simp only [mem_range, not_lt] at hi
    simp [jet_large _ _ hi, atPower, slice]

omit [Fintype Z] in
lemma homogenize_shift (q : ℕ) (A : Family U H Z) (x v : U → ℝ) (r : ℝ) :
    homogenize q A r (r • x + v) = homogenize q (translate q A x) r v := by
  simp only [homogenize, translate, atPower_sum, Finset.smul_sum]
  rw [sum_comm (s := range (q+1)) (t := range (q+1))]
  exact sum_congr rfl fun i hi => weighted_shift _ (Nat.le_of_lt_succ (mem_range.mp hi)) _ _ _

lemma homogenize_rep (q : ℕ) (A : Family U H Z) (C : Matrix U V ℝ)
    (ℓ : V → ℝ) (x : U → ℝ) :
    ∃ B : Coeff q V H Z, ∀ v,
      atPower B v = homogenize q A (ℓ ⬝ᵥ v) (direction C ℓ x *ᵥ v) := by
  let r := fun i => vnorm ℓ ^ (q-i) * (fnorm (A i) * fnorm (direction C ℓ x)^i)
  have h : Rep q (fun v => homogenize q A (ℓ ⬝ᵥ v) (direction C ℓ x *ᵥ v))
      (∑ i ∈ range (q+1), r i) := by
    unfold homogenize
    refine Rep.sum (F := fun i v => (ℓ ⬝ᵥ v)^(q-i) • atPower (A i) (direction C ℓ x *ᵥ v))
      (r := r) ?_
    intro i hi
    exact (((Op.frob (A i)).rep.pre (Op.frob (direction C ℓ x))).scalePower
      le_rfl (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))))
  obtain ⟨B,_,hB⟩ := h
  exact ⟨B,hB⟩

omit [Fintype U] in
lemma direction_change (C : Matrix U V ℝ) (ℓ : V → ℝ) (x y : U → ℝ) (v : V → ℝ) :
    direction C ℓ y *ᵥ v = (ℓ ⬝ᵥ v) • (x-y) + direction C ℓ x *ᵥ v := by
  rw [direction_apply, direction_apply, smul_sub]
  abel

omit [Fintype Z] in
lemma homogenize_recenter {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ : V → ℝ} {y : U → ℝ} {B : Coeff q V H Z}
    (hB : ∀ v, atPower B v = homogenize q A (ℓ ⬝ᵥ v) (direction C ℓ y *ᵥ v))
    (x : U → ℝ) (v : V → ℝ) :
    atPower B v = homogenize q (translate q A (x-y)) (ℓ ⬝ᵥ v) (direction C ℓ x *ᵥ v) := by
  rw [hB, direction_change C ℓ x, homogenize_shift]

lemma scalar_expansion (q i : ℕ) (t a : ℝ) :
    (1+t*a)^(q-i) * t^i = ∑ j ∈ range (q+1),
      t^(j+i) * ((q-i).choose j * a^j) := by
  rw [add_comm, add_pow, Finset.sum_mul]
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ (Nat.sub_le q i))) ?_)
  · refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_pow, pow_add]
    ring
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [Nat.choose_eq_zero_of_lt hj]

omit [Fintype Z] in
lemma homogenize_line {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ v : V → ℝ} {B : Coeff q V H Z}
    (hB : ∀ z, atPower B z = homogenize q A (ℓ ⬝ᵥ z) (C *ᵥ z))
    (hv : ℓ ⬝ᵥ v = 1) (hC : C *ᵥ v = 0) (w : V → ℝ) (t : ℝ) :
    atPower B (v + t • w) =
      ∑ ij ∈ range (q+1) ×ˢ range (q+1), t^(ij.2+ij.1) •
        (((q-ij.1).choose ij.2:ℝ) • ((ℓ ⬝ᵥ w)^ij.2 • atPower (A ij.1) (C *ᵥ w))) := by
  rw [hB, dotProduct_add, dotProduct_smul, smul_eq_mul, hv, Matrix.mulVec_add,
    hC, zero_add, Matrix.mulVec_smul, homogenize, Finset.sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [atPower_smul, smul_smul, scalar_expansion, Finset.sum_smul]
  exact sum_congr rfl fun j _ => by simp only [smul_smul]

lemma homogenize_caps {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ v : V → ℝ} {B : Coeff q V H Z}
    (hB : ∀ z, atPower B z = homogenize q A (ℓ ⬝ᵥ z) (C *ᵥ z))
    (hv : ℓ ⬝ᵥ v = 1) (hC : C *ᵥ v = 0)
    (hl : vnorm ℓ ≤ 2) (hc : Op C 4)
    (hr : 0 ≤ R) (hd : 1 ≤ D) (ha : ∀ i, i ≤ q → Op (A i) (R*D^i)) :
    Caps B v (((q:ℝ)+1)^2 * (2^q*R)) (4*D) := by
  intro k hk
  let s := range (q+1) ×ˢ range (q+1)
  have fees : (s.card : ℝ) = ((q:ℝ)+1)^2 := by simp [s, sq]
  rw [← fees, mul_assoc]
  apply jet_estimate_count (s := s) (d := fun ij => ij.2+ij.1)
    (F := fun ij w => ((q-ij.1).choose ij.2:ℝ) •
      ((ℓ ⬝ᵥ w)^ij.2 • atPower (A ij.1) (C *ᵥ w)))
    (homogenize_line hB hv hC) hk (by positivity)
  rintro ⟨i,j⟩ hij rfl
  have hi : i ≤ q := by simpa using (mem_product.mp hij).1
  apply ((((ha i hi).rep.pre hc).scalePower hl (rfl : j+i=j+i)).scale
    (show 0 ≤ ((q-i).choose j : ℝ) by positivity)).mono
  have hm : ((q-i).choose j:ℝ) ≤ 2^q :=
    (choose_bound _ _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have hp : (2:ℝ)^j ≤ (4*D)^j :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hd]) j
  change _ ≤ 2^q * R * (4*D)^(j+i)
  calc
    _ ≤ 2^q * ((4*D)^j * (R*D^i*4^i)) := by gcongr
    _ = _ := by rw [pow_add, mul_pow]; ring

lemma homogenize_bound {A : Family U H Z} {C : Matrix U V ℝ}
    {ℓ v : V → ℝ} {B : Coeff q V H Z} {y : U → ℝ}
    (hB : ∀ z, atPower B z = homogenize q A (ℓ ⬝ᵥ z) (direction C ℓ y *ᵥ z))
    (hv : ℓ ⬝ᵥ v = 1) (hC : vnorm (C *ᵥ v) ≤ 1)
    (hl : vnorm ℓ ≤ 2) (hc : Op C 2)
    (hr : 0 ≤ R) (hd : 1 ≤ D)
    (ha : ∀ i, i ≤ q → Op (translate q A (C *ᵥ v-y) i) (R*D^i)) :
    Caps B v (((q:ℝ)+1)^2 * (2^q*R)) (4*D) := by
  exact homogenize_caps (homogenize_recenter hB (C *ᵥ v)) hv
    (by rw [direction_apply, hv, one_smul, sub_self])
    hl (direction_op hc hl hC) hr hd ha

end LogRank.ScaleModel
end

-- LogRank.ScaleModel.Truncate
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z]
  {p q m i j : ℕ} {R D P S ε : ℝ} {A : Coeff p U H Z} {x y : U → ℝ}

def TailSmall (A : Coeff p U H Z) (q m : ℕ) (y x : U → ℝ) (ε : ℝ) : Prop :=
  ∀ i, q < i → i ≤ p → ∀ j, j+m ≤ q → Op (jet (jet A y i) (x-y) j) ε

def cut (A : Coeff p U H Z) (q : ℕ) (y x : U → ℝ) : Matrix Z H ℝ :=
  homogenize q (jet A y) 1 (x-y)

omit [Fintype Z] in
lemma cut_exact (A : Coeff p U H Z) (x y : U → ℝ) :
    cut A p y x = atPower A x := by
  rw [cut, homogenize_at, ← atPower_taylor, add_sub_cancel]

lemma TailSmall.error (h : TailSmall A q m y x ε) (he : 0 ≤ ε) (hq : q ≤ p)
    (hj : j+m ≤ q) :
    Op (jet A x j - translate q (jet A y) (x-y) j) ((p+1:ℝ)*ε) := by
  have hq' : range (q+1) ⊆ range (p+1) := range_mono (by omega)
  rw [jet_translate A x y (show j ≤ p by omega), translate, ← sum_sdiff_eq_sub hq']
  have ht (i : ℕ) (hi : i ∈ range (p+1) \ range (q+1)) :
      Op (jet (jet A y i) (x-y) j) ε := by
    simp only [mem_sdiff, mem_range] at hi
    exact h i (by omega) (by omega) j hj
  apply (Op.sum_bound ht).mono
  apply mul_le_mul_of_nonneg_right _ he
  simpa using (show ((range (p+1) \ range (q+1)).card:ℝ) ≤ (range (p+1)).card by
    exact_mod_cast card_le_card sdiff_subset)

lemma TailSmall.value (h : TailSmall A q m y x ε) (he : 0 ≤ ε) (hq : q ≤ p)
    (hm : m ≤ q) :
    Op (atPower A x - cut A q y x) ((p+1:ℝ)*ε) := by
  have hh := (h.error he hq (show 0+m ≤ q by omega)).atPower x
  have heq (B C : Coeff 0 U H Z) : atPower (B-C) x = atPower B x - atPower C x := by
    simp only [atPower, slice, Matrix.sub_mul]
  simpa only [heq, jet_zero, translate, atPower_sum, cut, homogenize_at, pow_zero, mul_one] using hh

lemma high_jet_bound {B : Coeff i U H Z} (h : Op B R)
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) (hi : i ≤ q) (j : ℕ) :
    Op (jet B (x-y) j) (4^q * R) := by
  have hr := h.nn
  by_cases hj : j ≤ i
  · apply (h.jet _ hj).mono
    have ht : vnorm (x-y) ≤ 2 :=
      (vnorm_sub _ _).trans (by linarith only [hx,hy])
    have h1 := (choose_bound i j).trans (pow_le_pow_right₀ (by norm_num) hi)
    have h2 := (pow_le_pow_left₀ (vnorm_nn _) ht (i-j)).trans
      (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le i j).trans hi))
    have hn := vnorm_nn (x-y)
    calc
      _ ≤ 2^q * (R * 2^q) := by gcongr
      _ = _ := by rw [mul_left_comm, ← mul_pow]; norm_num; ring
  · rw [jet_large _ _ (lt_of_not_ge hj)]
    exact (Op.zero _ _).mono (by positivity)

lemma high_translate_bound (h : Caps A y (2*P) S)
    (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1) (hq : q ≤ p)
    (hs : 1 ≤ S) (hD : S^q ≤ D^j) :
    Op (translate q (jet A y) (x-y) j) (((q+1:ℝ)*4^q*2*P)*D^j) := by
  have ht (i : ℕ) (hi : i ∈ range (q+1)) :
      Op (jet (jet A y i) (x-y) j) (4^q * (2*P*D^j)) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hh := (pow_le_pow_right₀ hs hi').trans hD
    exact high_jet_bound ((h i (hi'.trans hq)).mono
      (mul_le_mul_of_nonneg_left hh h.nn)) hx hy hi' j
  simpa only [translate, card_range, Nat.cast_add, Nat.cast_one, mul_assoc] using Op.sum_bound ht

def truncationFactor (q : ℕ) : ℝ := ((q:ℝ)+1)^2 * (2^q * ((q+1:ℝ)*4^q*2))

lemma truncationFactor_one (q : ℕ) : 1 ≤ truncationFactor q := by
  unfold truncationFactor
  have h : 1 ≤ (q:ℝ)+1 := by simp
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h
        (one_le_pow₀ (by norm_num))) (by norm_num)))

lemma translate_bound (h : TailSmall A q m y x ε) (ha : Caps A x P S)
    (hb : Caps A y (2*P) S) (hx : vnorm x ≤ 1) (hy : vnorm y ≤ 1)
    (hq : q ≤ p) (hp : 1 ≤ P) (hs : 1 ≤ S) (hd : S ≤ D)
    (he : 0 ≤ ε) (he' : (p+1:ℝ)*ε ≤ 1) (hD : ∀ j, q < j+m → S^q ≤ D^j) (j : ℕ) (hj : j ≤ q) :
    Op (translate q (jet A y) (x-y) j) (((q+1:ℝ)*4^q*2*P)*D^j) := by
  by_cases hm : j+m ≤ q
  · have ht := (ha j (hj.trans hq)).sub ((h.error he hq hm).mono he')
    rw [sub_sub_cancel] at ht
    apply ht.mono
    have h1 : 1 ≤ P*S^j := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hs)
    have hq' : 1 ≤ (q+1:ℝ)*4^q :=
      one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))
    calc
      _ ≤ 2*P*S^j := by linarith only [h1]
      _ ≤ ((q+1:ℝ)*4^q*2*P)*D^j := by
        have hg : 2 ≤ (q+1:ℝ)*4^q*2 := le_mul_of_one_le_left (by norm_num) hq'
        gcongr
  · exact high_translate_bound hb hx hy hq hs (hD _ (lt_of_not_ge hm))

theorem truncate (A : Coeff p U H Z) (y : U → ℝ) (hb : Caps A y (2*P) S)
    (hy : vnorm y ≤ 1) (hq : q ≤ p) (hm : m ≤ q) (hp : 1 ≤ P) (hs : 1 ≤ S) (hd : S ≤ D)
    (he : 0 ≤ ε) (he' : (p+1:ℝ)*ε ≤ 1) (hD : ∀ j, q < j+m → S^q ≤ D^j) :
    ∃ B : Coeff q (Option U) H Z, ∀ x, vnorm x ≤ 1 → Caps A x P S → TailSmall A q m y x ε →
      Caps B (padVec x) (truncationFactor q * P) (4*D) ∧
      Op (atPower A x - atPower B (padVec x)) ((p+1:ℝ)*ε) := by
  obtain ⟨B,hB⟩ := homogenize_rep q (jet A y) (tailCoord U) (scalarCoord U) y
  refine ⟨B, fun x hx ha ht => ⟨?_,?_⟩⟩
  · have hh := homogenize_bound (R := (q+1:ℝ)*4^q*2*P) hB (scalarCoord_apply x)
      (by rw [tailCoord_apply]; exact hx) (scalarCoord_norm U) (tailCoord_op U)
      (by positivity) (hs.trans hd)
    rw [tailCoord_apply] at hh
    simpa only [truncationFactor,mul_assoc] using
      hh (translate_bound ht ha hb hx hy hq hp hs hd he he' hD)
  · rw [hB, direction_apply, tailCoord_apply, scalarCoord_apply, one_smul]
    exact ht.value he hq hm

end LogRank.ScaleModel
end
