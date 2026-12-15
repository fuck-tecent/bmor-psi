import Conjectures.LogRank.SzProduct.PostJoint
import Conjectures.LogRank.SzProduct.PostTransfer

/- Joint observation and trace update in Song and Zhang, Lemma 3.11.
Only the cumulative cost and trace need to be kept during the iteration. -/
namespace SZC.Post
open Matrix Finset
open scoped MatrixOrder
noncomputable section
variable {X Y Z V D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V] [Fintype D]
  {q : Y → ℝ} {v : Y → D → ℝ} {A B : Matrix D D ℝ} {I T b t : ℝ}

def Stage (q : Y → ℝ) (v : Y → D → ℝ) (A : Matrix D D ℝ) (I T : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (P : Trace.View q Z),
    P.info ≤ I ∧ trace (A * covariance P.wt P.row v (P.mean v)) ≤ T

lemma post_trace_mono {C : Matrix D D ℝ} (ha : A.PosSemidef) (h : B ≤ C) :
    trace (A * B) ≤ trace (A * C) := by
  classical
  let R := CFC.sqrt A
  have hp : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have ht : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq
  have hr : R * R = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have hpos := Trace.quad_nonneg (Matrix.le_iff.mp h) R
  rw [Trace.quad,ht,trace_mul_cycle,hr,Matrix.mul_sub,trace_sub] at hpos
  exact sub_nonneg.mp hpos

lemma refined_cov (P : Trace.View q Z) (R : Trace.View q V) (f : V → Z)
    (hf : ∀ g : Z → Y → ℝ,
      (∑ u, R.wt u * ∑ y, R.row u y * g (f u) y) = ∑ z, P.wt z * ∑ y, P.row z y * g z y)
    (v : Y → D → ℝ) (pred : Z → D → ℝ) :
    covariance R.wt R.row v (R.mean v) ≤ covariance P.wt P.row v pred := by
  refine Trace.le_qf (Trace.cov_psd R v (R.mean v)) (Trace.cov_psd P v pred) fun u => ?_
  rw [cov_form,cov_form]
  exact (R.estimate v u (fun t => u ⬝ᵥ pred (f t))).trans_eq
    (hf (fun z y => (u ⬝ᵥ v y - u ⬝ᵥ pred z)^2))

lemma joint_cov (P : Trace.View q Z) (Q : Trace.View q V) (hq : Full q) (v : Y → D → ℝ)
    (p : Z → D → ℝ) (r : V → D → ℝ) :
    ∃ R : Trace.View q (Z × V), R.info ≤ P.info + Q.info ∧
      covariance R.wt R.row v (R.mean v) ≤ covariance P.wt P.row v p ∧
      covariance R.wt R.row v (R.mean v) ≤ covariance Q.wt Q.row v r := by
  obtain ⟨R,hi,hl,hr⟩ := common_info P Q hq
  exact ⟨R,hi,refined_cov P R Prod.fst hl v p,refined_cov Q R Prod.snd hr v r⟩

lemma Stage.mono (h : Stage q v A I T) (hi : I ≤ b) (ht : T ≤ t) :
    Stage q v A b t := by
  obtain ⟨Z,f,P,h₁,h₂⟩ := h
  exact ⟨Z,f,P,h₁.trans hi,h₂.trans ht⟩

lemma Stage.add (h : Stage q v A I T) (hq : Full q) (ha : A.PosSemidef)
    (hb : B.PosSemidef) (Q : Trace.View q Z) (pred : Z → D → ℝ)
    (hi : Q.info ≤ b) (ht : trace (B * covariance Q.wt Q.row v pred) ≤ t) :
    Stage q v (A+B) (I+b) (T+t) := by
  obtain ⟨W,f,P,hI,hT⟩ := h
  obtain ⟨R,hR,hP,hQ⟩ := joint_cov P Q hq v (P.mean v) pred
  refine ⟨W × Z,inferInstance,R,hR.trans (add_le_add hI hi),?_⟩
  rw [Matrix.add_mul,trace_add]
  exact add_le_add ((post_trace_mono ha hP).trans hT) ((post_trace_mono hb hQ).trans ht)

lemma Stage.scale (h : Stage q v A I T) (hq : Full q) (ha : A.PosSemidef)
    (hb : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (Q : Trace.View q Z) (pred : Z → D → ℝ)
    (hi : Q.info ≤ b) (ht : trace (B * covariance Q.wt Q.row v pred) ≤ t) :
    Stage q v (A+c • B) (I+b) (T+c*t) := by
  apply h.add hq ha (hb.smul hc) Q pred hi
  rw [smul_mul_assoc,trace_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ht hc

variable [DecidableEq D]

lemma cov_le_one (P : Trace.View q Z)
    (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0) :
    covariance P.wt P.row v (P.mean v) ≤ 1 := by
  refine Trace.le_qf (Trace.cov_psd P v (P.mean v)) PosSemidef.one fun u => ?_
  rw [cov_form,one_mulVec]
  refine (P.estimate v u (fun _ => 0)).trans_eq ?_
  simp only [sub_zero]
  exact (P.integrate (fun x => (u ⬝ᵥ v x)^2)).trans (Trace.ortho_sq hv u)

lemma Stage.start (hq : Full q)
    (hv : ∀ i j, ∑ x, q x * v x i * v x j = if i = j then 1 else 0) :
    Stage q v 1 0 (Fintype.card D) := by
  let P := Trace.View.trivial hq.law
  refine ⟨Unit,inferInstance,P,(Trace.View.info_trivial hq).le,?_⟩
  refine (post_trace_mono PosSemidef.one (cov_le_one P hv)).trans_eq ?_
  rw [Matrix.one_mul,trace_one]

lemma rank_one_cost (ha : A.PosDef) (s : D → ℝ) :
    vecMulVec s s ≤ (s ⬝ᵥ (A⁻¹ *ᵥ s)) • A := by
  obtain ⟨R,hp,hr,he⟩ := Trace.symm_root ha
  have hn : 0 ≤ s ⬝ᵥ (A⁻¹ *ᵥ s) := Trace.qf_nonneg ha.inv.posSemidef.nonneg s
  have hps : (vecMulVec s s).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star s
  refine Trace.le_qf hps (ha.posSemidef.smul hn) fun u => ?_
  rw [dotProduct_mulVec,vecMul_vecMulVec,smul_dotProduct,smul_eq_mul,dotProduct_comm u s,
    smul_mulVec,dotProduct_smul,smul_eq_mul,← sq]
  have hh := sum_mul_sq_le_sq_mul_sq univ (R⁻¹ *ᵥ s) (R *ᵥ u)
  rw [Trace.sq_dot,Trace.sq_dot] at hh
  have hx : (R⁻¹ *ᵥ s) ⬝ᵥ (R *ᵥ u) = s ⬝ᵥ u := by
    rw [dotProduct_comm, Trace.qf_inv hp hr, dotProduct_comm]
  have hy : (R⁻¹ *ᵥ s) ⬝ᵥ (R⁻¹ *ᵥ s) = s ⬝ᵥ (A⁻¹ *ᵥ s) := by
    rw [← he, Matrix.mul_inv_rev, ← mulVec_mulVec, Trace.qf_shift hr s (R⁻¹ *ᵥ s)]
  have hz : (R *ᵥ u) ⬝ᵥ (R *ᵥ u) = u ⬝ᵥ (A *ᵥ u) := by
    rw [← he,← mulVec_mulVec,dotProduct_mulVec u R,← mulVec_transpose,hr]
  rw [← hx,← hy,← hz]
  exact hh

lemma estimated_form (ha : A.PosDef) (hb : B.PosSemidef) (s : D → ℝ) :
    s ⬝ᵥ (B *ᵥ s) ≤ (s ⬝ᵥ (A⁻¹ *ᵥ s)) * trace (A*B) := by
  have h := post_trace_mono hb (rank_one_cost ha s)
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      Matrix.mul_smul,trace_smul,smul_eq_mul,trace_mul_comm B A] at h
  exact h

theorem Stage.finish (h : Stage q v A I T)
    (d : ℕ) (S : Matrix X Y ℝ) (s : X → D → ℝ) (p₀ p : X → ℝ) (G : Finset X) (P : ℝ)
    (ha : A.PosDef) (ht : T ≤ (d:ℝ)+1)
    (hs : ∀ i j, S i j ^ 2 = 1) (hd : 0 < d) (hr : S.rank ≤ d)
    (hp₀ : Full p₀) (hp : Law p) (hP : KL p p₀ ≤ P) (hq : Full q)
    (hG : 1/2 ≤ ∑ i ∈ G, p i) (hsv : ∀ i j, S i j = s i ⬝ᵥ v j)
    (he : ∀ i ∈ G, s i ⬝ᵥ (A⁻¹ *ᵥ s i) ≤ (1/(16*(d:ℝ)))^2) :
    HasRect S p₀ q (Real.exp (-(8*P+4*I+12))) := by
  obtain ⟨Z,f,Q,hI,hT⟩ := h
  refine cov_recover_KL S d p₀ p q Q.wt Q.row s v (Q.mean v) G P I hs hd hr
    hp₀ hp hP hq Q.law Q.valid hG hI hsv ?_
  intro i hi
  refine (estimated_form ha (Trace.cov_psd Q v _) (s i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hT.trans ht)
    (Trace.qf_nonneg ha.inv.posSemidef.nonneg (s i))).trans ?_
  refine (mul_le_mul_of_nonneg_right (he i hi) (by positivity)).trans_eq ?_
  rw [div_pow,one_pow,mul_comm,← mul_div_assoc,mul_one]

end
end SZC.Post
