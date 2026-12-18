import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Conjectures.LogRank.SzQuarter.Part03

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.PowersEntropy.Tests.Classical
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J ι X : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype ι] [DecidableEq ι] [Fintype X]

lemma string_lower {P Q : Law (I → J)} {p : Law J} {q : J → ℝ} {ε : ℝ}
    (hac : P.AC Q) (hm : ∀ i : I, P.push (fun z => z i) = p)
    (hw : ∀ j, 0 < q j + ε)
    (hq : ∀ z : I → J, Q z ≤ 2 * ∏ i, (q (z i) + ε)) :
    (Fintype.card I:ℝ) * testKL p q ε ≤ P.KL Q + log 2 := by
  have hp (z : I → J) (hz : 0 < P z) (i : I) : 0 < p (z i) := by
    rw [← hm i]
    exact (P.push_pos_iff _ _).mpr ⟨z,hz,rfl⟩
  have ha : P.AC (p.samples I) := by
    intro z hz
    rw [Law.samples_apply]
    exact prod_pos fun i _ => hp z hz i
  let L (j : J) := log (p j / (q j + ε))
  have he : P.E (fun z => ∑ i, L (z i)) = (Fintype.card I:ℝ) * testKL p q ε := by
    rw [Law.E_sum]
    have hx (i : I) : P.E (fun z => L (z i)) = testKL p q ε := by
      rw [← Law.E_push P (fun z => z i) L,hm i]
      rfl
    simp only [hx,sum_const,card_univ,nsmul_eq_mul]
  have hc : P.E (fun z => ∑ i, L (z i)) + P.KL (p.samples I) ≤ P.KL Q + log 2 := by
    rw [Law.KL,Law.KL,← Law.E_add]
    nth_rw 1 [← P.E_const (log 2)]
    rw [← Law.E_add]
    apply P.E_mono
    intro z hz
    have hl := log_le_log (hac z hz) (hq z)
    rw [log_mul (by norm_num) (prod_pos (fun i _ => hw (z i))).ne',
      log_prod (fun i _ => (hw (z i)).ne')] at hl
    have hf : ∑ i, L (z i) = (∑ i, log (p (z i))) - ∑ i, log (q (z i) + ε) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => log_div (hp z hz i).ne' (hw (z i)).ne'
    rw [hf,Law.samples_apply,log_prod (fun i _ => (hp z hz i).ne')]
    linarith only [hl]
  rw [he] at hc
  exact (le_add_of_nonneg_right (Law.KL_nonneg ha)).trans hc

namespace Measurement

def deviation (M : Measurement J ι) (e : Ensemble X ι) (q : J → ℝ) (ε : ℝ) (x : X) : Prop :=
  ∃ j, q j + ε < e.test (M.F j) x

lemma string_upper (M : Measurement J ι) (e : Ensemble X ι) {q : J → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hq : ∀ j, 0 ≤ q j)
    (hbad : e.μ.prob (M.deviation e q ε) ≤ ε ^ Fintype.card I)
    (z : I → J) :
    (M.repeated I).law (e.copies I).state z ≤ 2 * ∏ i, (q (z i) + ε) := by
  let T := ∏ i, (q (z i) + ε)
  have ht : ε ^ Fintype.card I ≤ T := by
    have he : ε ^ Fintype.card I = ∏ _ : I, ε := by simp
    rw [he]
    exact Finset.prod_le_prod₀ (fun _ _ => hε.le) fun _ _ => le_add_of_nonneg_left (hq _)
  have ht0 : 0 ≤ T := (pow_nonneg hε.le _).trans ht
  change (M.repeated I).mass (e.copies I).state z ≤ 2 * T
  rw [M.repeated_mass,two_mul]
  refine le_trans ?_ (add_le_add_left (hbad.trans ht) T)
  rw [Law.prob_E,← e.μ.E_const T,← e.μ.E_add]
  apply e.μ.E_mono
  intro x hx
  have hn (i : I) (_ : i ∈ univ) : 0 ≤ e.test (M.F (z i)) x :=
    quad_nonneg (M.contractive _).1 _
  split
  next =>
    refine le_trans ?_ (le_add_of_nonneg_right ht0)
    have h := Finset.prod_le_prod₀ hn (fun i _ => ((M.contractive (z i)).le _).trans_eq (e.unit x hx))
    simpa only [prod_const_one] using h
  next h =>
    rw [zero_add]
    exact Finset.prod_le_prod₀ hn fun i _ => le_of_not_gt fun hi => h ⟨z i,hi⟩

theorem compare (M : Measurement J ι) {Y : Type} [Fintype Y]
    (a : Ensemble X ι) (b : Ensemble Y ι) {q : J → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hq : ∀ j, 0 ≤ q j)
    (hbad : b.μ.prob (M.deviation b q ε) ≤ ε ^ Fintype.card I)
    (ha : (a.copies I).state.AC (b.copies I).state) :
    (Fintype.card I:ℝ) * testKL (M.mass a.state) q ε ≤
      (a.copies I).state.rel (b.copies I).state + log 2 := by
  refine (string_lower ((M.repeated I).law_ac ha) (M.repeated_coord a)
    (fun j => add_pos_of_nonneg_of_pos (hq j) hε) (M.string_upper b hε hq hbad)).trans ?_
  exact add_le_add ((M.repeated I).dpi ha) le_rfl

end Measurement
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Tests.Compress
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {ι κ X : Type} [Fintype ι] [Fintype κ] [Fintype X]
  [DecidableEq ι] [DecidableEq κ]

omit [Fintype ι] [Fintype κ] in
lemma Contractive.reindex {F : Mat ι} (h : Contractive F) (g : κ ≃ ι) :
    Contractive (F.submatrix g g) := by
  refine ⟨h.1.submatrix _,?_⟩
  have hs := h.2.submatrix g
  rwa [submatrix_sub,Pi.sub_apply,Pi.sub_apply,submatrix_one _ g.injective] at hs

def pairVec (v : ι → ℝ) (w : κ → ℝ) (i : ι × κ) := v i.1 * w i.2

omit [DecidableEq ι] [DecidableEq κ] in
lemma pair_dot (v : ι → ℝ) (w : κ → ℝ) :
    pairVec v w ⬝ᵥ pairVec v w = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
  simp only [dotProduct,Fintype.sum_prod_type,pairVec,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Contractive.compress {F : Mat ι} (h : Contractive F) (T : Matrix ι κ ℝ)
    (ht : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ v) : Contractive (Tᵀ * F * T) := by
  have hs : (Tᵀ * F * T).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.1.conjTranspose_mul_mul_same T
  refine ⟨hs,Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub hs.isHermitian) ?_⟩
  intro v
  rw [star_trivial]
  change 0 ≤ quad _ v
  rw [quad_sub,quad_one,quad_compress]
  exact sub_nonneg.mpr ((h.le _).trans_eq (ht v))

def appendVec (w : κ → ℝ) : Matrix (ι × κ) ι ℝ :=
  Matrix.of fun z i => if i = z.1 then w z.2 else 0

omit [Fintype κ] [DecidableEq κ] in
lemma appendVec_mul (v : ι → ℝ) (w : κ → ℝ) :
    appendVec w *ᵥ v = pairVec v w := by
  ext ⟨i,j⟩
  simp [appendVec,mulVec,dotProduct,pairVec,mul_comm]

def fixRight (F : Mat (ι × κ)) (w : κ → ℝ) : Mat ι :=
  (appendVec w)ᵀ * F * appendVec w

omit [DecidableEq κ] in
lemma fixRight_quad (F : Mat (ι × κ)) (v : ι → ℝ) (w : κ → ℝ) :
    quad (fixRight F w) v = quad F (pairVec v w) := by
  rw [fixRight,quad_compress,appendVec_mul]

omit [DecidableEq κ] in
lemma fixRight_trace (F : Mat (ι × κ)) (w : κ → ℝ) :
    (fixRight F w).trace = quad (ptr F) w := by
  rw [quad_ptr]
  exact sum_congr rfl fun i _ => (quad_col F (appendVec w) i).symm

lemma Contractive.fixRight {F : Mat (ι × κ)} (h : Contractive F)
    {w : κ → ℝ} (hw : w ⬝ᵥ w = 1) : Contractive (fixRight F w) := by
  apply h.compress
  intro v
  rw [appendVec_mul,pair_dot,hw,mul_one]

def flipMat (F : Mat (ι × κ)) : Mat (κ × ι) :=
  F.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

def fixLeft (F : Mat (ι × κ)) (v : ι → ℝ) : Mat κ := fixRight (flipMat F) v

omit [DecidableEq ι] in
lemma fixLeft_quad (F : Mat (ι × κ)) (v : ι → ℝ) (w : κ → ℝ) :
    quad (fixLeft F v) w = quad F (pairVec v w) := by
  rw [fixLeft,fixRight_quad,flipMat,quad_submatrix]
  congr 1
  funext z
  exact mul_comm _ _

omit [DecidableEq ι] in
lemma fixLeft_trace (F : Mat (ι × κ)) (v : ι → ℝ) :
    (fixLeft F v).trace = quad (ptr (flipMat F)) v := fixRight_trace _ _

lemma Contractive.fixLeft {F : Mat (ι × κ)} (h : Contractive F)
    {v : ι → ℝ} (hv : v ⬝ᵥ v = 1) : Contractive (fixLeft F v) :=
  (h.reindex (Equiv.prodComm _ _)).fixRight hv

def average (μ : Law X) (F : X → Mat ι) : Mat ι := ∑ x, μ x • F x

omit [DecidableEq ι] in
lemma quad_average (μ : Law X) (F : X → Mat ι) (v : ι → ℝ) :
    quad (average μ F) v = μ.E (fun x => quad (F x) v) := by
  simp only [average,quad_sum,quad_smul,Law.E]

omit [Fintype ι] [DecidableEq ι] in
lemma psd_average (μ : Law X) (F : X → Mat ι) (h : ∀ x, 0 < μ x → (F x).PosSemidef) :
    (average μ F).PosSemidef := by
  refine posSemidef_sum _ fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_smul]
    exact PosSemidef.zero
  exact (h x hx).smul hx.le

omit [Fintype ι] in
lemma Contractive.of_average {μ : Law X} {F : X → Mat ι} (h : ∀ x, 0 < μ x → Contractive (F x)) :
    Contractive (average μ F) := by
  have he : 1 - average μ F = average μ (fun x => 1 - F x) := by
    simp only [average,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,μ.total,one_smul]
  exact ⟨psd_average _ _ (fun x hx => (h x hx).1),
    he.symm ▸ psd_average _ _ (fun x hx => (h x hx).2)⟩

end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Support
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι X : Type} [Fintype ι] [Fintype X]

lemma Ensemble.col_state (e : Ensemble X ι) (i : ι) :
    e.state.A.col i = ∑ x, (e.μ x * e.s x i) • e.s x := by
  ext j
  simp only [Matrix.col,transpose_apply,Ensemble.state,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    projector,vecMulVec_apply,Finset.sum_apply,Pi.smul_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma Ensemble.rank_le (e : Ensemble X ι) (V : Submodule ℝ (ι → ℝ))
    (h : ∀ x, 0 < e.μ x → e.s x ∈ V) :
    e.state.A.rank ≤ Module.finrank ℝ V := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  rw [e.col_state]
  refine V.sum_mem fun x _ => ?_
  rcases (e.μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_smul]
    exact V.zero_mem
  exact V.smul_mem _ (h x hx)

lemma Ensemble.rank_le_span (e : Ensemble X ι) :
    e.state.A.rank ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range e.s)) :=
  e.rank_le _ fun x _ => Submodule.subset_span (Set.mem_range_self x)

variable [DecidableEq ι]

def yesNo (F : Mat ι) (hs : Fᵀ = F) (he : F * F = F) : Measurement Bool ι where
  F b := if b then F else 1 - F
  symm b := by cases b <;> simp [transpose_sub,hs]
  idem b := by cases b <;> simp [sub_mul,mul_sub,he]
  orth b c h := by cases b <;> cases c <;> simp_all [sub_mul,mul_sub]
  total := by simp

namespace State

variable (ρ : State ι)

def supportDiag (i : ι) : ℝ := if ρ.eigen i ≠ 0 then 1 else 0

def support : Mat ι := ρ.U * diagonal ρ.supportDiag * ρ.Uᵀ

lemma support_symm : ρ.supportᵀ = ρ.support := by
  rw [support,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
    Matrix.mul_assoc]

lemma support_idem : ρ.support * ρ.support = ρ.support := by
  rw [support,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.U * diagonal _),ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal]
  have he : (fun i => ρ.supportDiag i * ρ.supportDiag i) = ρ.supportDiag := by
    ext i
    simp [supportDiag]
  rw [he]

lemma support_full : ρ.support * ρ.A = ρ.A := by
  rw [← ρ.spectral,support,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (ρ.U * diagonal _),ρ.U_left,Matrix.mul_one,
    Matrix.mul_assoc ρ.U,diagonal_mul_diagonal]
  have he : (fun i => ρ.supportDiag i * ρ.eigen i) = ρ.eigen := by
    ext i
    by_cases h : ρ.eigen i = 0 <;> simp [supportDiag,h]
  rw [he]

lemma trace_support : ρ.support.trace = (ρ.A.rank:ℝ) := by
  rw [support,trace_mul_cycle,ρ.U_left,one_mul,trace_diagonal,rank_eq]
  simp only [supportDiag,Finset.sum_boole]

def test : Measurement Bool ι := yesNo ρ.support ρ.support_symm ρ.support_idem

lemma test_mass_true : ρ.test.mass ρ true = 1 := by
  change (ρ.support * ρ.A).trace = 1
  rw [ρ.support_full,ρ.tr]

lemma test_mass_false : ρ.test.mass ρ false = 0 := by
  change ((1 - ρ.support) * ρ.A).trace = 0
  rw [sub_mul,ρ.support_full,one_mul,sub_self,trace_zero]

lemma test_trace : (ρ.test.F true).trace = (ρ.A.rank:ℝ) := ρ.trace_support

lemma rel_nonneg (σ : State ι) (h : ρ.AC σ) : 0 ≤ ρ.rel σ :=
  (Law.KL_nonneg (ρ.test.law_ac h)).trans (ρ.test.dpi h)

end State
end LogRank.PowersEntropy
end

-- LogRank.SongZhang.Hadamard
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι]

def mask (d : X → ℝ) (A : Mat X) : Mat X := Matrix.of fun x y => d x * A x y * d y

omit [Fintype X] in
lemma mask_apply (d : X → ℝ) (A : Mat X) (x y : X) :
    mask d A x y = d x * A x y * d y := rfl

lemma mask_eq (d : X → ℝ) (A : Mat X) [DecidableEq X] :
    mask d A = (diagonal d)ᵀ * A * diagonal d := by
  ext x y
  rw [mask_apply,diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma Dom.mask {A B : Mat X} (h : Dom A B) (d : X → ℝ) :
    Dom (Gram.mask d A) (Gram.mask d B) := by
  rw [mask_eq,mask_eq]
  exact h.compress _

lemma mask_psd (d : X → ℝ) {A : Mat X} (h : A.PosSemidef) : (mask d A).PosSemidef := by
  rw [mask_eq]
  exact psd_compress h _

lemma quad_mask (d : X → ℝ) (A : Mat X) (v : X → ℝ) :
    quad (mask d A) v = quad A (fun x => d x * v x) := by
  rw [mask_eq,quad_compress]
  exact congrArg _ (funext (mulVec_diagonal d v))

omit [Fintype X] in
lemma mask_mask (d e : X → ℝ) (A : Mat X) :
    mask d (mask e A) = mask (fun x => d x * e x) A := by
  ext x y
  simp only [mask_apply]
  ring

lemma pair_psd {A B : Mat X} (h : A.PosSemidef) (k : B.PosSemidef) :
    (A ⊙ B).PosSemidef := by
  have eq : A ⊙ B = ∑ i, mask ((root h).row i) B := by
    ext x y
    rw [hadamard_apply,← congrFun (congrFun (root_gram h) x) y,Matrix.mul_apply,Finset.sum_mul,
      Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [mask_apply,transpose_apply,row_apply]
    ring
  rw [eq]
  exact posSemidef_sum _ fun i _ => mask_psd _ k

lemma Dom.pair_right {A B C : Mat X} (h : Dom A B) (k : C.PosSemidef) :
    Dom (A ⊙ C) (B ⊙ C) := by
  have eq (D : Mat X) : D ⊙ C = ∑ i, Gram.mask ((root k).row i) D := by
    ext x y
    rw [hadamard_apply,← congrFun (congrFun (root_gram k) x) y,Matrix.mul_apply,Finset.mul_sum,
      Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    simp only [mask_apply,transpose_apply,row_apply]
    ring
  rw [eq,eq]
  exact Dom.sum _ fun i _ => h.mask _

lemma Dom.pair_left {A B C : Mat X} (h : Dom A B) (k : C.PosSemidef) :
    Dom (C ⊙ A) (C ⊙ B) := by
  rw [hadamard_comm,hadamard_comm C B]
  exact h.pair_right k

def pwr (A : Mat X) (m : ℕ) : Mat X := Matrix.of fun x y => (A x y)^m

omit [Fintype X] in
lemma pwr_apply (A : Mat X) (m : ℕ) (x y : X) : pwr A m x y = (A x y)^m := rfl

omit [Fintype X] in
lemma pwr_add (A : Mat X) (m n : ℕ) : pwr A (m+n) = pwr A m ⊙ pwr A n := by
  ext x y
  rw [hadamard_apply,pwr_apply,pwr_apply,pwr_apply,pow_add]

omit [Fintype X] in
lemma pwr_one (A : Mat X) : pwr A 1 = A := by ext; rw [pwr_apply,pow_one]

omit [Fintype X] in
lemma pwr_zero (A : Mat X) : pwr A 0 = projector (fun _ => 1) := by
  ext
  rw [pwr_apply,pow_zero,projector,vecMulVec_apply,one_mul]

lemma pwr_psd {A : Mat X} (h : A.PosSemidef) (m : ℕ) : (pwr A m).PosSemidef := by
  induction m with
  | zero => rw [pwr_zero]; exact posSemidef_projector _
  | succ m ih => rw [pwr_add,pwr_one]; exact pair_psd ih h

lemma Dom.pwr {A B : Mat X} (h : Dom A B) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (m : ℕ) : Dom (Gram.pwr A m) (Gram.pwr B m) := by
  induction m with
  | zero => rw [pwr_zero,pwr_zero]; exact Dom.refl _
  | succ m ih =>
    rw [pwr_add,pwr_add,pwr_one,pwr_one]
    exact (ih.pair_right ha).trans (h.pair_left (pwr_psd hb _))

def box (A : Mat X) (a : ℝ) : Mat X := Matrix.of fun x y => exp (a * A x y)

def coeff (a : ℝ) (m : ℕ) := a^m / (m.factorial:ℝ)

lemma coeff_nn {a : ℝ} (ha : 0 ≤ a) (m : ℕ) : 0 ≤ coeff a m := by
  unfold coeff
  positivity

lemma box_series (A : Mat X) (a : ℝ) (v : X → ℝ) :
    HasSum (fun m : ℕ => quad (coeff a m • pwr A m) v) (quad (box A a) v) := by
  simp only [quad,mulVec,dotProduct]
  refine hasSum_sum fun x _ => HasSum.mul_left _ (hasSum_sum fun y _ => HasSum.mul_right _ ?_)
  simp only [box,of_apply,Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp _).congr_fun fun n => ?_
  rw [Matrix.smul_apply,smul_eq_mul,coeff,pwr_apply,mul_pow,div_mul_eq_mul_div]

lemma box_bound {A : Mat X} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a)
    (s : Finset ℕ) : Dom (∑ m ∈ s, coeff a m • pwr A m) (box A a) := by
  intro v
  have H := box_series A a v
  rw [quad_sum,← H.tsum_eq]
  exact H.summable.sum_le_tsum _ fun i _ =>
    quad_nonneg ((pwr_psd h i).smul (coeff_nn ha i)) _

lemma box_single {A : Mat X} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a)
    (m : ℕ) : Dom (coeff a m • pwr A m) (box A a) := by
  simpa only [sum_singleton] using box_bound h ha {m}

omit [Fintype X] in
lemma box_symm {A : Mat X} (h : A.PosSemidef) (a : ℝ) : (box A a)ᵀ = box A a := by
  ext x y
  have t := congrFun (congrFun (symm_of_psd h) x) y
  simp only [transpose_apply] at t
  simp only [transpose_apply,box,of_apply,t]

lemma box_psd {A : Mat X} (h : A.PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (box A a).PosSemidef := by
  apply psd_of_quad (box_symm h _)
  intro v
  exact le_trans (quad_nonneg ((pwr_psd h 0).smul (coeff_nn ha 0)) _)
    (box_single h ha 0 v)

def gram (z : X → ι → ℝ) : Mat X := Matrix.of fun x y => z x ⬝ᵥ z y

omit [Fintype X] in
lemma gram_apply (z : X → ι → ℝ) (x y : X) : gram z x y = z x ⬝ᵥ z y := rfl

omit [Fintype X] in
lemma psd_gram (z : X → ι → ℝ) : (gram z).PosSemidef := cogram_psd (Matrix.of z)

lemma quad_gram_vec (z : X → ι → ℝ) (v : X → ℝ) :
    quad (gram z) v = (∑ x, v x • z x) ⬝ᵥ (∑ x, v x • z x) := by
  simp only [quad,sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [dotProduct]
  refine sum_congr rfl fun x _ => ?_
  change v x * ∑ y, gram z x y * v y = _
  simp only [gram_apply,mul_comm,dotProduct_comm]

end LogRank.SongZhang.Gram
end

-- LogRank.CubePower.Signals
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  {μ : Law X}

structure Signal {X : Type} [Fintype X] (μ : Law X) (ι : Type) [Fintype ι] where
  v : X → ι → ℝ
  unit : ∀ x, 0 < μ x → v x ⬝ᵥ v x = 1

namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

def ensemble : Ensemble X ι := ⟨μ,a.v,a.unit⟩
def H [DecidableEq ι] : ℝ := a.ensemble.state.H

def prod : Signal μ (ι × κ) where
  v x := pairVec (a.v x) (b.v x)
  unit x hx := by rw [pair_dot,a.unit x hx,b.unit x hx,one_mul]

def copies (N : ℕ) : Signal μ (Fin N → ι) :=
  ⟨(a.ensemble.copies (Fin N)).s,(a.ensemble.copies (Fin N)).unit⟩

def independent : Signal (μ.samples Bool) (ι × κ) where
  v f := pairVec (a.v (f true)) (b.v (f false))
  unit f hf := by
    rw [pair_dot,a.unit _ (Law.tensor_pos (fun _ => μ) hf true),
      b.unit _ (Law.tensor_pos (fun _ => μ) hf false),one_mul]

def II [DecidableEq ι] [DecidableEq κ] : ℝ := a.H + b.H - (a.prod b).H

def slot (ι κ : Type) : Bool → Type
  | true => ι
  | false => κ

instance (ι κ : Type) [Fintype ι] [Fintype κ] (i : Bool) :
    Fintype (slot ι κ i) := match i with
  | true => inferInstanceAs (Fintype ι)
  | false => inferInstanceAs (Fintype κ)

instance (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (i : Bool) :
    DecidableEq (slot ι κ i) := match i with
  | true => inferInstanceAs (DecidableEq ι)
  | false => inferInstanceAs (DecidableEq κ)

def pairEquiv (ι κ : Type) : ι × κ ≃ (∀ i, slot ι κ i) where
  toFun z
    | true => z.1
    | false => z.2
  invFun f := (f true,f false)
  left_inv _ := rfl
  right_inv f := funext fun i => by cases i <;> rfl

def bundle : Bundle μ (slot ι κ) where
  v
    | true => a.v
    | false => b.v
  unit i := by cases i; exact b.unit; exact a.unit

lemma paired :
    (a.prod b).ensemble.state = (a.bundle b).common.state.pull (pairEquiv ι κ) := by
  apply Ensemble.state_pull
  · rfl
  intro x i
  change _ = ∏ j, (a.bundle b).v j x (pairEquiv ι κ i j)
  rw [Fintype.prod_bool]
  rfl

lemma crossed :
    (a.independent b).ensemble.state = (a.bundle b).independent.state.pull (pairEquiv ι κ) := by
  apply Ensemble.state_pull
  · rfl
  intro x i
  change _ = ∏ j, (a.bundle b).v j (x j) (pairEquiv ι κ i j)
  rw [Fintype.prod_bool]
  rfl

lemma ac : (a.prod b).ensemble.state.AC (a.independent b).ensemble.state := by
  rw [a.paired,a.crossed]
  exact State.pull_ac _ _ _ (a.bundle b).ac

variable [DecidableEq ι] [DecidableEq κ]

lemma rel_eq :
    (a.prod b).ensemble.state.rel (a.independent b).ensemble.state = a.II b := by
  rw [a.paired,a.crossed,State.pull_rel,Bundle.rel,Fintype.sum_bool,II,H,H,H,a.paired,
    State.pull_H]
  rfl

lemma nonneg : 0 ≤ a.II b := by rw [← rel_eq]; exact State.rel_nonneg _ _ (a.ac b)

lemma H_nonneg : 0 ≤ a.H := a.ensemble.state.H_nonneg

lemma H_le : a.H ≤ log (Fintype.card ι:ℝ) := by
  have ht := a.ensemble.state.rank_pos
  exact a.ensemble.state.H_le_log_rank.trans (log_le_log (by positivity)
    (Nat.cast_le.mpr (rank_le_card_width _)))

lemma H_pull (e : ι ≃ κ) (h : ∀ x i, a.v x i = b.v x (e i)) : a.H = b.H := by
  rw [H,H,Ensemble.state_pull a.ensemble b.ensemble e rfl h,State.pull_H]

lemma comm : a.II b = b.II a := by
  have ht : (a.prod b).H = (b.prod a).H :=
    H_pull _ _ (Equiv.prodComm ι κ) fun x i => mul_comm _ _
  rw [II,II,ht,add_comm a.H b.H]

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.EffectNorm
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

lemma of_dom_one {F : Mat ι} (hf : F.PosSemidef) (h : Dom F 1) : Contractive F :=
  ⟨hf,h.psd (symm_of_psd hf) transpose_one⟩

lemma compress_effect {F : Mat ι} (h : Contractive F)
    {T : Matrix ι κ ℝ} (ht : Small T) : Contractive (Tᵀ * F * T) := by
  refine of_dom_one (psd_compress h.1 _) fun v => ?_
  rw [quad_compress,quad_one]
  exact (h.le _).trans (ht _)

lemma fixRight_effect {F : Mat (ι × κ)} (h : Contractive F)
    {v : κ → ℝ} (hv : v ⬝ᵥ v ≤ 1) : Contractive (fixRight F v) := by
  refine compress_effect h (fun x => ?_)
  rw [appendVec_mul,pair_dot]
  exact mul_le_of_le_one_right (dot_nn _) hv

lemma fixLeft_effect {F : Mat (ι × κ)} (h : Contractive F)
    {v : ι → ℝ} (hv : v ⬝ᵥ v ≤ 1) : Contractive (fixLeft F v) :=
  fixRight_effect (h.reindex (Equiv.prodComm _ _)) hv

lemma effect_sq {F : Mat ι} (h : Contractive F) : Dom (Fᵀ * F) F := by
  let R := root h.1
  have hr : Rᵀ * F * R = Fᵀ * F := by
    rw [show Rᵀ = R from root_symm _,symm_of_psd h.1]
    calc
      R * F * R = R * (R * R) * R := by rw [show R * R = F from root_mul _]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (R * R),
        show R * R = F from root_mul _]
  have hv := (Dom.of_psd h.2).compress R
  rwa [hr,Matrix.mul_one,show Rᵀ * R = F from root_gram _] at hv

lemma effect_norm {F : Mat ι} (h : Contractive F) : Small F := by
  intro v
  rw [← quad_gram]
  exact (effect_sq h _).trans (h.le _)

omit [DecidableEq ι] in
lemma project_norm {P : Mat ι} (hs : Pᵀ = P) (hi : P * P = P) (v : ι → ℝ) :
    (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = quad P v := by rw [← quad_gram,hs,hi]

omit [DecidableEq ι] in
lemma dot_add_sq (v w : ι → ℝ) :
    (v + w) ⬝ᵥ (v + w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
  have h := dot_nn (v-w)
  rw [dot_sub_sq] at h
  rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm w v]
  linarith

omit [DecidableEq ι] in
lemma dot_sub_bound (v w : ι → ℝ) :
    (v - w) ⬝ᵥ (v - w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
  simpa only [sub_eq_add_neg,neg_dotProduct,dotProduct_neg,neg_neg] using dot_add_sq v (-w)

omit [DecidableEq ι] [DecidableEq κ] in
lemma pair_dot_full (u v : ι → ℝ) (w z : κ → ℝ) :
    pairVec u w ⬝ᵥ pairVec v z = (u ⬝ᵥ v) * (w ⬝ᵥ z) := by
  simp only [dotProduct,Fintype.sum_prod_type,pairVec,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.CubePower
end

-- LogRank.CubePower.Cut
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A W F : Mat ι} {θ : ℝ}

structure Cut (A : Mat ι) (θ : ℝ) (W : Mat ι) : Prop where
  symm : Wᵀ = W
  idem : W * W = W
  high : Dom (θ • W) A
  low : Dom ((1 - W)ᵀ * A * (1 - W)) (θ • (1 : Mat ι))

theorem cut_exists (h : A.PosSemidef) (ht : 0 ≤ θ) : ∃ W, Cut A θ W := by
  let e := frame h.isHermitian
  let f := h.isHermitian.eigenvalues
  let g := fun i => if θ ≤ f i then (1:ℝ) else 0
  have he : e.op f = A := spectral _
  refine ⟨e.op g,e.op_symm g,?_,?_,?_⟩
  · rw [e.op_mul]
    exact congrArg _ (funext fun i => by simp [g])
  · rw [e.op_scale,← he]
    exact e.op_dom fun i => by
      unfold g
      split
      next hi => simpa using hi
      next => rw [mul_zero]; exact spectral_nn h _
  rw [← e.op_one,e.op_sub,e.op_symm,← he,e.op_mul,e.op_mul,e.op_scale]
  refine e.op_dom fun i => ?_
  unfold g
  split
  next => simpa using ht
  next hi => simpa using (le_of_not_ge hi)

namespace Cut
variable (h : Cut A θ W)

include h
lemma effect : Contractive W := contractive_of_projection h.symm h.idem

lemma symm_low : (1 - W)ᵀ = 1 - W := by rw [transpose_sub,transpose_one,h.symm]

lemma idem_low : (1-W) * (1-W) = 1-W := by
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,Matrix.mul_one,h.idem,sub_self,sub_zero]

lemma effect_low : Contractive (1-W) := contractive_of_projection h.symm_low h.idem_low

lemma cost : θ * W.trace ≤ A.trace := by simpa only [trace_smul,smul_eq_mul] using h.high.trace_le

lemma pair_low (hf : F.PosSemidef) :
    ((1-W)ᵀ * F * (1-W) * A).trace ≤ θ * F.trace := by
  have ht := h.low.pair hf
  rw [h.symm_low,trace_mul_cycle,← Matrix.mul_assoc,trace_mul_cycle]
  rw [h.symm_low,Matrix.smul_mul,one_mul,trace_smul,smul_eq_mul] at ht
  simpa only [Matrix.mul_assoc] using ht

end Cut

omit [DecidableEq ι] in
lemma transpose_bound {T : Matrix ι κ ℝ} (ht : 0 ≤ θ)
    (h : ∀ v, (T *ᵥ v) ⬝ᵥ (T *ᵥ v) ≤ θ * (v ⬝ᵥ v)) (w : ι → ℝ) :
    (Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w) ≤ θ * (w ⬝ᵥ w) := by
  let v := Tᵀ *ᵥ w
  have hs := (dot_cs w (T *ᵥ v)).trans (mul_le_mul_of_nonneg_left (h v) (dot_nn _))
  rw [mv_dot] at hs
  change (v ⬝ᵥ v)^2 ≤ _ at hs
  by_contra! hh
  change θ * (w ⬝ᵥ w) < v ⬝ᵥ v at hh
  have hv := mul_lt_mul_of_pos_right hh ((mul_nonneg ht (dot_nn w)).trans_lt hh)
  linarith

end LogRank.CubePower
end

-- LogRank.CubePower.Site
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

def copiesVec (J : Type) [Fintype J] (v : κ → ℝ) := productVec (fun _ : J => v)

variable [DecidableEq J]
lemma copies_unit (v : κ → ℝ) (hv : v ⬝ᵥ v = 1) :
    copiesVec J v ⬝ᵥ copiesVec J v = 1 := by
  rw [copiesVec,productVec_dot]
  simp [hv]

lemma embed_action (Q : Mat κ) (f : J → ℝ) (v : κ → ℝ) :
    embedMat Q *ᵥ pairVec f v = pairVec f (Q *ᵥ v) := by
  ext ⟨i,j⟩
  simp [embedMat,pairVec,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma embed_positive [DecidableEq κ] {Q : Mat κ} (h : Q.PosSemidef) :
    (embedMat (ι := J) Q).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial,← embed_transpose,← embed_mul,root_gram] using
    posSemidef_conjTranspose_mul_self (embedMat (ι := J) (root h))

lemma embed_effect [DecidableEq κ] {Q : Mat κ} (h : Contractive Q) :
    Contractive (embedMat (ι := J) Q) := by
  have he : (1 : Mat (J × κ)) - embedMat Q = embedMat (1-Q) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    by_cases hi : i = k <;> simp [embedMat,Matrix.one_apply,hi]
  exact ⟨embed_positive h.1,he.symm ▸ embed_positive h.2⟩

def separate (i : J) : ι × (J → κ) ≃ ({j : J // j ≠ i} → κ) × (ι × κ) :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt i (fun _ => κ))).trans
    (Equiv.prodAssoc _ _ _).symm).trans (Equiv.prodComm _ _)

def site [DecidableEq κ] (i : J) (Q : Mat (ι × κ)) : Mat (ι × (J → κ)) :=
  (embedMat Q).submatrix (separate i) (separate i)

lemma site_effect [DecidableEq ι] [DecidableEq κ] (i : J)
    {Q : Mat (ι × κ)} (h : Contractive Q) : Contractive (site i Q) :=
  (embed_effect h).reindex (separate i)

def insertAt (i : J) (v : κ → ℝ) (z : ι × κ → ℝ) : ι × (J → κ) → ℝ :=
  pairVec (copiesVec _ v) z ∘ separate i

omit [Fintype ι] [Fintype κ] in
lemma insertAt_sub (i : J) (v : κ → ℝ) (z w : ι × κ → ℝ) :
    insertAt i v (z-w) = insertAt i v z - insertAt i v w := by
  ext
  simp only [insertAt,Function.comp_apply,pairVec,Pi.sub_apply,mul_sub]

omit [Fintype ι] [Fintype κ] in
lemma insertAt_simple (i : J) (v : κ → ℝ) (f : ι → ℝ) :
    insertAt i v (pairVec f v) = pairVec f (copiesVec J v) := by
  funext z
  change (∏ j : {j // j ≠ i}, v (z.2 j)) * (f z.1 * v (z.2 i)) =
    f z.1 * ∏ j, v (z.2 j)
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => v (z.2 j)) i]
  ring

lemma site_action [DecidableEq κ] (i : J) (Q : Mat (ι × κ)) (f : ι → ℝ) (v : κ → ℝ) :
    site i Q *ᵥ pairVec f (copiesVec J v) = insertAt i v (Q *ᵥ pairVec f v) := by
  rw [← insertAt_simple i,site,Matrix.submatrix_mulVec_equiv,insertAt,
    Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,embed_action]
  rfl

omit [Fintype ι] [Fintype κ] in
lemma insertAt_eq (i : J) (v : κ → ℝ) (z : ι × κ → ℝ) (t : ι) (y : J → κ) :
    insertAt i v z (t,y) =
      productVec (β := fun _ : J => κ) (fun j => if j = i then fun b => z (t,b) else v) y := by
  rw [productVec,Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [ite_true,ne_eq]
  change (∏ j : {j // j ≠ i}, v (y j)) * z (t,y i) = z (t,y i) * _
  rw [mul_comm]
  apply congrArg
  exact prod_congr rfl fun j _ => by rw [ite_eq_right j.property]

lemma insertAt_orth (i j : J) (h : i ≠ j) (v : κ → ℝ) (z w : ι × κ → ℝ)
    (hz : ∀ t, (fun b => z (t,b)) ⬝ᵥ v = 0) :
    insertAt i v z ⬝ᵥ insertAt j v w = 0 := by
  rw [dotProduct,Fintype.sum_prod_type]
  refine sum_eq_zero fun t _ => ?_
  simp only [insertAt_eq]
  rw [← dotProduct,productVec_dot]
  apply prod_eq_zero (mem_univ i)
  rw [ite_eq_left rfl,ite_eq_right h]
  exact hz t

end LogRank.CubePower
end

-- LogRank.CubePower.Variance
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq J]

lemma insertAt_dot (i : J) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) (z w : ι × κ → ℝ) :
    insertAt i v z ⬝ᵥ insertAt i v w = z ⬝ᵥ w := by
  rw [insertAt,insertAt]
  change (∑ t, (fun s => pairVec (copiesVec _ v) z s * pairVec (copiesVec _ v) w s)
    (separate i t)) = _
  refine ((separate (ι := ι) (κ := κ) i).sum_comp
    (fun s => pairVec (copiesVec _ v) z s * pairVec (copiesVec _ v) w s)).trans ?_
  rw [← dotProduct,pair_dot_full,copies_unit v hv,one_mul]

variable [DecidableEq ι]

omit [DecidableEq J] in
lemma append_adjoint (v : κ → ℝ) (z : ι × κ → ℝ) (t : ι) :
    (appendVec v)ᵀ.mulVec z t = (fun b => z (t,b)) ⬝ᵥ v := by
  simp [appendVec,mulVec,dotProduct,Fintype.sum_prod_type,mul_comm]

omit [DecidableEq J] in
lemma error_orth (Q : Mat (ι × κ)) (f : ι → ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) (t : ι) :
    (fun b => (Q *ᵥ pairVec f v - pairVec (fixRight Q v *ᵥ f) v) (t,b)) ⬝ᵥ v = 0 := by
  rw [← append_adjoint,mulVec_sub,Pi.sub_apply]
  conv_lhs =>
    rhs
    rw [append_adjoint]
    change ((fixRight Q v *ᵥ f) t • v) ⬝ᵥ v
    rw [smul_dotProduct,hv,smul_eq_mul,mul_one]
  rw [fixRight,← mulVec_mulVec,← mulVec_mulVec,appendVec_mul,sub_self]

variable [DecidableEq κ]

lemma one_site_eq (i : J) (Q : Mat (ι × κ)) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) :
    fixRight (site i Q) (copiesVec J v) = fixRight Q v := by
  have ha (f g : ι → ℝ) :
      (fixRight (site i Q) (copiesVec J v) *ᵥ f) ⬝ᵥ g = (fixRight Q v *ᵥ f) ⬝ᵥ g := by
    simp only [fixRight,← mulVec_mulVec,← mv_dot,appendVec_mul,site_action]
    rw [← insertAt_simple i v g,insertAt_dot i hv]
  apply Matrix.ext_of_mulVec_single
  intro t
  ext s
  simpa only [dotProduct_single,mul_one] using ha (Pi.single t 1) (Pi.single s 1)

def residual (i : J) (Q : Mat (ι × κ)) (f : ι → ℝ) (v : κ → ℝ) :=
  site i Q *ᵥ pairVec f (copiesVec J v) - pairVec (fixRight Q v *ᵥ f) (copiesVec J v)

lemma residual_orth {i j : J} (h : i ≠ j) (Q : Mat (ι × κ))
    (f : ι → ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) :
    residual i Q f v ⬝ᵥ residual j Q f v = 0 := by
  have he (k : J) : residual k Q f v =
      insertAt k v (Q *ᵥ pairVec f v - pairVec (fixRight Q v *ᵥ f) v) := by
    rw [residual,site_action,insertAt_sub,insertAt_simple]
  rw [he,he]
  exact insertAt_orth _ _ h _ _ _ (error_orth Q f hv)

lemma residual_norm (i : J) {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : ι → ℝ) {v : κ → ℝ} (hv : v ⬝ᵥ v = 1) :
    residual i Q f v ⬝ᵥ residual i Q f v ≤ f ⬝ᵥ f := by
  let u := copiesVec J v
  let p := pairVec f u
  let g := fixRight Q v *ᵥ f
  have hu : u ⬝ᵥ u = 1 := copies_unit v hv
  have he : (site i Q *ᵥ p) ⬝ᵥ pairVec g u = g ⬝ᵥ g := by
    rw [← appendVec_mul,mv_dot]
    have hm := one_site_eq i Q hv
    unfold p u
    rw [← appendVec_mul,mulVec_mulVec,mulVec_mulVec,← fixRight,hm]
  have h := effect_norm (site_effect i hq) p
  have hp : p ⬝ᵥ p = f ⬝ᵥ f := by rw [show p = pairVec f u from rfl,pair_dot,hu,mul_one]
  change (site i Q *ᵥ p - pairVec g u) ⬝ᵥ (site i Q *ᵥ p - pairVec g u) ≤ _
  rw [dot_sub_sq,he,pair_dot,hu,mul_one]
  linarith [dot_nn g]

end LogRank.CubePower
end

-- LogRank.CubePower.Amplify
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {Q : Mat (ι × κ)} {v : κ → ℝ}

def amplify (n : ℕ) (Q : Mat (ι × κ)) : Mat (ι × (Fin n → κ)) :=
  (n:ℝ)⁻¹ • ∑ i : Fin n, site i Q

lemma amplify_effect (hn : 0 < n) (h : Contractive Q) : Contractive (amplify n Q) := by
  have : NeZero n := ⟨hn.ne'⟩
  have ht := Contractive.of_average (μ := Law.uniform (Fin n)) (F := fun i => site i Q)
    (fun i _ => site_effect i h)
  simpa only [average,Law.uniform,Fintype.card_fin,one_div,amplify,Finset.smul_sum] using ht

lemma amplify_eq (hn : 0 < n) (hv : v ⬝ᵥ v = 1) :
    fixRight (amplify n Q) (copiesVec (Fin n) v) = fixRight Q v := by
  rw [amplify,fixRight,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  change (n:ℝ)⁻¹ • (∑ i : Fin n, fixRight (site i Q) (copiesVec (Fin n) v)) = _
  simp only [one_site_eq _ _ hv,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (show (n:ℝ) ≠ 0 by positivity),one_smul]

def noise (n : ℕ) (Q : Mat (ι × κ)) (f : ι → ℝ) (v : κ → ℝ) :=
  amplify n Q *ᵥ pairVec f (copiesVec (Fin n) v) -
    pairVec (fixRight Q v *ᵥ f) (copiesVec (Fin n) v)

omit [DecidableEq ι] [DecidableEq κ] in
lemma variance_bound {J : Type} [Fintype J] (a : J → ι → ℝ) {c : ℝ}
    (h : ∀ i, a i ⬝ᵥ a i ≤ c)
    (ho : ∀ i j, i ≠ j → a i ⬝ᵥ a j = 0) :
    (∑ i, a i) ⬝ᵥ (∑ i, a i) ≤ Fintype.card J * c := by
  simp only [sum_dotProduct,dotProduct_sum]
  refine le_trans ?_ (show (∑ _i : J, c) = Fintype.card J * c by simp).le
  refine sum_le_sum fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => ho j i hj)]
  exact h i

lemma noise_bound (hn : 0 < n) (h : Contractive Q) (hv : v ⬝ᵥ v = 1)
    (f : ι → ℝ) : noise n Q f v ⬝ᵥ noise n Q f v ≤ (f ⬝ᵥ f)/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  let a (i : Fin n) := residual i Q f v
  have he : noise n Q f v = (n:ℝ)⁻¹ • (∑ i, a i) := by
    simp only [a,residual,noise,amplify,smul_mulVec,Matrix.sum_mulVec,sum_sub_distrib,
      sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_sub,smul_smul,
      inv_mul_cancel₀ hn'.ne',one_smul]
  rw [he,dot_scale]
  have ht := variance_bound a (fun i => residual_norm i h f hv)
    (fun _ _ hij => residual_orth hij Q f hv)
  rw [Fintype.card_fin] at ht
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  field_simp
  exact le_rfl

end LogRank.CubePower
end

-- LogRank.CubePower.Project
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma projected_image {B G : Mat ι} {P : Mat ι} {θ : ℝ}
    (hb : Contractive B) (hp : Pᵀ = P) (ht : 0 ≤ θ)
    (hg : Cut (Pᵀ * B * P) θ G) (w : ι → ℝ) :
    let v := (1-G) *ᵥ (P *ᵥ (B *ᵥ w))
    v ⬝ᵥ v ≤ θ * (w ⬝ᵥ w) := by
  have he (x : ι → ℝ) : ((B*P*(1-G)) *ᵥ x) ⬝ᵥ ((B*P*(1-G)) *ᵥ x) ≤ θ * (x ⬝ᵥ x) := by
    have hh := (effect_sq hb).compress (P*(1-G)) x
    rw [quad_compress,quad_gram,mulVec_mulVec,← Matrix.mul_assoc] at hh
    refine hh.trans ?_
    have hu := hg.low x
    rw [quad_smul,quad_one] at hu
    simpa only [transpose_mul,Matrix.mul_assoc] using hu
  have h := transpose_bound ht he w
  rwa [transpose_mul,transpose_mul,symm_of_psd hb.1,hp,hg.symm_low,← mulVec_mulVec,
    ← mulVec_mulVec] at h

omit [DecidableEq ι] [DecidableEq κ] in
lemma kron_pair (A : Mat ι) (B : Mat κ) (v : ι → ℝ) (w : κ → ℝ) :
    (A ⊗ₖ B) *ᵥ pairVec v w = pairVec (A *ᵥ v) (B *ᵥ w) := by
  funext x
  exact pair_dot_full (A.row x.1) v (B.row x.2) w

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
lemma kron_symm {L : Mat ι} (hl : Lᵀ = L) :
    (L ⊗ₖ (1 : Mat κ))ᵀ = L ⊗ₖ (1 : Mat κ) := by
  change Lᵀ ⊗ₖ (1 : Mat κ)ᵀ = _
  rw [hl,transpose_one]

omit [DecidableEq ι] in
lemma kron_idem {L : Mat ι} (hl : L * L = L) :
    (L ⊗ₖ (1 : Mat κ)) * (L ⊗ₖ 1) = L ⊗ₖ 1 := by rw [← mul_kronecker_mul,hl,one_mul]

lemma kron_append (L : Mat ι) (w : κ → ℝ) :
    (L ⊗ₖ (1 : Mat κ)) * appendVec (ι := ι) w = appendVec w * L := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec,appendVec_mul,kron_pair,one_mulVec,appendVec_mul]

lemma fixRight_kron (L : Mat ι) (B : Mat (ι × κ)) (w : κ → ℝ) :
    fixRight ((L ⊗ₖ 1)ᵀ * B * (L ⊗ₖ 1)) w = Lᵀ * fixRight B w * L := by
  trans ((L ⊗ₖ (1 : Mat κ)) * appendVec (ι := ι) w)ᵀ * B * ((L ⊗ₖ (1 : Mat κ)) * appendVec (ι := ι) w)
  · simp only [fixRight,transpose_mul,Matrix.mul_assoc]
  rw [kron_append]
  simp only [fixRight,transpose_mul,Matrix.mul_assoc]

lemma restricted_trace {L : Mat ι} (hl : Lᵀ = L) (hi : L*L=L)
    {F : Mat ι} (hf : F.PosSemidef) : (Lᵀ * F * L).trace ≤ F.trace := by
  have ht := (Dom.of_psd (contractive_of_projection hl hi).2).pair hf
  rw [trace_mul_cycle,hl,hi]
  rwa [one_mul] at ht

lemma projected_trace {L : Mat ι} {B G : Mat (ι × κ)} {θ : ℝ}
    (hb : Contractive B) (hl : Lᵀ = L) (hi : L*L=L)
    (hg : Cut ((L ⊗ₖ 1)ᵀ * B * (L ⊗ₖ 1)) θ G) {w : κ → ℝ} (hw : w ⬝ᵥ w = 1) :
    θ * (fixRight G w).trace ≤ (fixRight B w).trace := by
  have ht := (hg.high.compress (appendVec w)).trace_le
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,← fixRight,← fixRight,
    fixRight_kron] at ht
  exact ht.trans (restricted_trace hl hi (hb.fixRight hw).1)

end LogRank.CubePower
end

-- LogRank.CubePower.Direction
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def direction (v : ι → ℝ) := (√(v ⬝ᵥ v))⁻¹ • v

lemma direction_unit {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) : direction v ⬝ᵥ direction v = 1 := by
  rw [direction,dot_scale,inv_pow,sq_sqrt hv.le,inv_mul_cancel₀ hv.ne']

lemma direction_quad {v : ι → ℝ} (hv : 0 < v ⬝ᵥ v) (F : Mat ι) :
    (v ⬝ᵥ v) * quad F (direction v) = quad F v := by
  rw [direction,quad_scale,inv_pow,sq_sqrt hv.le,mul_inv_cancel_left₀ hv.ne']

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
lemma direction_trace {v : κ → ℝ} (hv : 0 < v ⬝ᵥ v) (Q : Mat (ι × κ)) :
    (v ⬝ᵥ v) * (fixRight Q (direction v)).trace = (fixRight Q v).trace := by
  rw [fixRight_trace,fixRight_trace]
  exact direction_quad hv _

lemma direction_raises {v : κ → ℝ} {f : ι → ℝ} {Q : Mat (ι × κ)}
    (h : Contractive Q) (hv : 0 < v ⬝ᵥ v) (hv' : v ⬝ᵥ v ≤ 1) :
    quad Q (pairVec f v) ≤ quad Q (pairVec f (direction v)) := by
  rw [← fixLeft_quad,← direction_quad hv (fixLeft Q f),fixLeft_quad]
  exact mul_le_of_le_one_left (quad_nonneg h.1 _) hv'

omit [DecidableEq ι] [DecidableEq κ] in
lemma response_lower {τ : ℝ} {f g : ι → ℝ} (ht : 0 ≤ τ) (hf : f ⬝ᵥ f ≤ 1)
    (h : τ ≤ f ⬝ᵥ g) : τ^2 ≤ g ⬝ᵥ g :=
  (pow_le_pow_left₀ ht h 2).trans ((dot_cs f g).trans (mul_le_of_le_one_left (dot_nn _) hf))

lemma remove_low_mass {τ : ℝ} {f g : ι → ℝ} {W : Mat ι}
    (ht : 0 < τ) (hf : f ⬝ᵥ f ≤ 1) (hg : g ⬝ᵥ g ≤ 1) (h : τ ≤ f ⬝ᵥ g)
    (hs : Wᵀ = W) (hi : W*W=W) (hw : quad W f ≤ τ^2/4) :
    τ^2/4 ≤ ((1-W) *ᵥ g) ⬝ᵥ ((1-W) *ᵥ g) := by
  have hb := (dot_cs (W *ᵥ f) g).trans (mul_le_of_le_one_right (dot_nn _) hg)
  rw [project_norm hs hi] at hb
  have ha : τ/2 ≤ f ⬝ᵥ ((1-W) *ᵥ g) := by
    rw [sub_mulVec,one_mulVec,dotProduct_sub,mv_dot W,hs]
    nlinarith
  simpa only [div_pow,show (2:ℝ)^2 = 4 from by norm_num] using
    response_lower (half_pos ht).le hf ha

omit [DecidableEq ι] in
lemma direction_rare {τ ε : ℝ} {g : ι → ℝ} {L F : Mat ι}
    (hg : 0 < g ⬝ᵥ g) (hg' : g ⬝ᵥ g ≤ 1) (hf : F.PosSemidef) (he : 0 < ε)
    (hy : τ^2/4 ≤ (L *ᵥ g) ⬝ᵥ (L *ᵥ g))
    (hp : 0 < (L *ᵥ g) ⬝ᵥ (L *ᵥ g))
    (hr : ε < quad F (direction (L *ᵥ g))) :
    ε * (τ^2/4) ≤ quad (Lᵀ * F * L) (direction g) := by
  have hh := mul_le_mul hy hr.le he.le hp.le
  rw [direction_quad hp,mul_comm _ ε] at hh
  rw [← quad_compress,← direction_quad hg] at hh
  exact hh.trans (mul_le_of_le_one_left (quad_nonneg (psd_compress hf L) _) hg')

end LogRank.CubePower
end

-- LogRank.CubePower.Common
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {Q : Mat (ι × κ)} {L : Mat ι} {G : Mat (ι × (Fin n → κ))}
  {v : κ → ℝ} {f : ι → ℝ}

def lifted (L : Mat ι) (n : ℕ) (Q : Mat (ι × κ)) : Mat (ι × (Fin n → κ)) :=
  let P := L ⊗ₖ (1 : Mat (Fin n → κ))
  Pᵀ * amplify n Q * P

lemma lifted_pos (hn : 0 < n) (hq : Contractive Q) :
    (lifted L n Q).PosSemidef := psd_compress (amplify_effect hn hq).1 _

lemma amplified_loss (hn : 0 < n) (hq : Contractive Q)
    (hl : Lᵀ = L) (hi : L * L = L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1) :
    quad (1-G) (pairVec (L *ᵥ (fixRight Q v *ᵥ f)) (copiesVec (Fin n) v)) ≤ 4/n := by
  let c := copiesVec (Fin n) v
  let u := pairVec f c
  let B := amplify n Q
  let P := L ⊗ₖ (1 : Mat (Fin n → κ))
  let R := 1-G
  let y := pairVec (L *ᵥ (fixRight Q v *ᵥ f)) c
  have ht : u ⬝ᵥ u ≤ 1 := by
    rw [show u = pairVec f c from rfl,pair_dot,show c ⬝ᵥ c = 1 from copies_unit v hv,mul_one]
    exact hf
  have h₁ : (R *ᵥ (P *ᵥ (B *ᵥ u))) ⬝ᵥ (R *ᵥ (P *ᵥ (B *ᵥ u))) ≤ (n:ℝ)⁻¹ :=
    (projected_image (amplify_effect hn hq) (kron_symm hl) (by positivity) hg u).trans
      (mul_le_of_le_one_right (by positivity) ht)
  have hr : Small R := effect_norm hg.effect_low
  have hp : Small P := small_of_projection (kron_symm hl) (kron_idem hi)
  have h₂ : (R *ᵥ (P *ᵥ noise n Q f v)) ⬝ᵥ (R *ᵥ (P *ᵥ noise n Q f v)) ≤ 1/n :=
    (hr _).trans ((hp _).trans ((noise_bound hn hq hv f).trans
      (div_le_div_of_nonneg_right hf (Nat.cast_nonneg _))))
  have he : y = (P *ᵥ (B *ᵥ u)) - (P *ᵥ noise n Q f v) := by
    unfold noise
    rw [mulVec_sub]
    change y = (P *ᵥ (B *ᵥ u)) - (P *ᵥ (B *ᵥ u) - P *ᵥ pairVec (fixRight Q v *ᵥ f) c)
    rw [sub_sub_cancel]
    unfold P y
    rw [kron_pair,one_mulVec]
  change quad R y ≤ _
  rw [← project_norm hg.symm_low hg.idem_low,he,mulVec_sub]
  refine (dot_sub_bound _ _).trans ?_
  rw [div_eq_mul_inv] at h₂ ⊢
  unfold R at h₁ h₂
  linarith only [h₁,h₂]

lemma amplified_success {τ : ℝ} (ht : 0 < τ) (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hq : Contractive Q) (hl : Lᵀ = L) (hi : L * L = L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1)
    (hy : τ^2/4 ≤ (L *ᵥ (fixRight Q v *ᵥ f)) ⬝ᵥ (L *ᵥ (fixRight Q v *ᵥ f))) :
    3/4 ≤ quad G (pairVec (direction (L *ᵥ (fixRight Q v *ᵥ f))) (copiesVec (Fin n) v)) := by
  let y := L *ᵥ (fixRight Q v *ᵥ f)
  have hp : 0 < y ⬝ᵥ y := lt_of_lt_of_le (by positivity) hy
  have hh := amplified_loss hn hq hl hi hg hv hf
  rw [quad_sub,quad_one,pair_dot,copies_unit v hv,mul_one,← fixRight_quad] at hh
  rw [← fixRight_quad]
  apply le_of_mul_le_mul_left _ hp
  rw [direction_quad hp]
  have hu : 4/(n:ℝ) ≤ τ^2/16 := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith
  unfold y
  linarith

lemma amplified_trace (hn : 0 < n) (hq : Contractive Q)
    (hl : Lᵀ = L) (hi : L * L = L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) :
    (fixRight G (copiesVec (Fin n) v)).trace ≤ n * (fixRight Q v).trace := by
  have h := projected_trace (amplify_effect hn hq) hl hi hg (copies_unit v hv)
  rw [amplify_eq hn hv] at h
  exact (inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))).mp h

end LogRank.CubePower
end

-- LogRank.CubePower.Effect
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

lemma scalar_effect {p q h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < p → 0 < q)
    (hh : 0 ≤ h) (hu : h ≤ 1) :
    h * p ≤ 2 * (h * q) + 2 * (p * (log p - log q) - p + q) := by
  rcases hp.eq_or_lt with h0|hp'
  · rw [← h0]
    nlinarith
  have hq' := ha hp'
  have ht : 0 < 1+h := by positivity
  have h₁ : h/2 ≤ log (1+h) := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos ht)
    field_simp
    nlinarith
  have h₂ := log_le_sub_one_of_pos (show 0 < q*(1+h)/p by positivity)
  rw [log_div (by positivity) hp'.ne',log_mul hq'.ne' ht.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hp
  rw [mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hp'.ne'] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left h₁ hp]

lemma classical_effect {p q : Law X} (ha : p.AC q) (f : X → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1) :
    (∑ x, f x * p x) ≤ 2 * (∑ x, f x * q x) + 2 * p.KL q := by
  have hs := Finset.sum_le_sum (s := univ) (fun x _ =>
    scalar_effect (p.nn x) (q.nn x) (ha x) (hn x) (hu x))
  simp only [sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,p.total,q.total,sub_add_cancel]
    at hs
  exact hs

def basisTest (e : Frame ι) : Measurement ι ι where
  F i := e.op (fun j => if j = i then 1 else 0)
  symm i := e.op_symm _
  idem i := by
    rw [e.op_mul]
    exact congrArg _ (funext fun j => by split <;> norm_num)
  orth i j h := by
    rw [e.op_mul,← e.op_zero]
    apply congrArg
    funext k
    by_cases hk : k = i
    · simp [hk,h]
    simp [hk]
  total := by
    rw [← e.op_one]
    simp only [Frame.op,← Matrix.sum_mul,← Matrix.mul_sum]
    exact congrArg (fun F => e.U * F * e.Uᵀ) (by
      ext i j; simp [Matrix.sum_apply,diagonal_apply])

lemma measure_basis (e : Frame ι) (ρ : State ι) (i : ι) :
    (basisTest e).law ρ i = quad ρ.A (e.U.col i) := by
  change (e.op (fun j => if j = i then 1 else 0) * ρ.A).trace = _
  rw [trace_mul_comm,e.trace_op]
  simp

theorem effect_bound {ρ σ : State ι} (ha : ρ.AC σ) {F : Mat ι} (h : Contractive F) :
    (F * ρ.A).trace ≤ 2 * (F * σ.A).trace + 2 * ρ.rel σ := by
  let e := frame h.1.isHermitian
  let f := h.1.isHermitian.eigenvalues
  have hf : e.op f = F := spectral _
  have hu (i : ι) : f i ≤ 1 := by
    rw [← e.op_basis f i,hf]
    exact (h.le _).trans_eq (e.col_unit i)
  have hm := classical_effect ((basisTest e).law_ac ha) f (spectral_nn h.1) hu
  simp only [measure_basis,← e.trace_op,hf] at hm
  rw [trace_mul_comm,trace_mul_comm F σ.A]
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((basisTest e).dpi ha) (by norm_num)))

end LogRank.CubePower
end

-- LogRank.CubePower.Restriction
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  {μ : Law X}

variable (μ : Law X) (A B : X → Prop)

lemma event_ac : (μ.condition A).AC μ := by
  by_cases h : 0 < μ.prob A
  · exact fun x hx => ((μ.condition_pos_iff _ h x).mp hx).1
  rw [Law.condition,dite_eq_right h]
  exact fun _ hx => hx

lemma event_mass (x : X) :
    μ.prob A * μ.condition A x = if A x then μ x else 0 := by
  rcases (μ.prob_nn A).eq_or_lt with h|h
  · rw [← h,zero_mul]
    split
    next hx => exact (μ.nn x).antisymm ((μ.prob_ge _ hx).trans h.ge)
    rfl
  rw [μ.condition_apply A h,mul_div_cancel₀ _ h.ne']

lemma event_prob :
    μ.prob A * (μ.condition A).prob B = μ.prob (fun x => A x ∧ B x) := by
  conv_lhs => arg 2; rw [Law.prob]
  conv_rhs => rw [Law.prob]
  simp only [mul_sum,mul_ite,event_mass,mul_zero]
  exact sum_congr rfl fun x _ => by split_ifs <;> tauto

lemma event_condition (h : 0 < μ.prob A) (hb : 0 < (μ.condition A).prob B) :
    (μ.condition A).condition B = μ.condition (fun x => A x ∧ B x) := by
  have ht := mul_pos h hb
  rw [event_prob] at ht
  apply Law.ext
  intro x
  rw [μ.condition_apply _ ht,(μ.condition A).condition_apply B hb,
    μ.condition_apply _ h,← event_prob]
  by_cases ha : A x <;> by_cases hb' : B x <;> simp [ha,hb']
  ring

lemma event_full : μ.prob (fun _ => True) = 1 := by
  simp only [Law.prob,ite_true,μ.total]

lemma event_expect (g : X → ℝ) :
    μ.prob A * (μ.condition A).E g = μ.E (fun x => if A x then g x else 0) := by
  simp only [Law.E,mul_sum,← mul_assoc,event_mass,ite_mul,mul_ite,zero_mul,mul_zero]

lemma event_split (g : X → ℝ) :
    μ.prob A * (μ.condition A).E g +
    μ.prob (fun x => ¬A x) * (μ.condition (fun x => ¬A x)).E g = μ.E g := by
  rw [event_expect,event_expect,← Law.E_add]
  exact μ.E_congr fun x _ => by by_cases hx : A x <;> simp [hx]

lemma event_add :
    μ.prob A + μ.prob (fun x => ¬A x) = 1 := by
  simpa only [Law.E_const,mul_one] using event_split μ A (fun _ => 1)

lemma event_kl (h : 0 < μ.prob A) : (μ.condition A).KL μ = -log (μ.prob A) := by
  rw [Law.KL,← (μ.condition A).E_const (-log (μ.prob A))]
  refine Law.E_congr _ ?_
  intro x hx
  obtain ⟨hh,hx'⟩ := (μ.condition_pos_iff _ h _).mp hx
  rw [μ.condition_apply _ h,ite_eq_left hx',log_div hh.ne' h.ne']
  ring

namespace Signal
variable {μ} (a : Signal μ ι)

def onEvent (A : X → Prop) : Signal (μ.condition A) ι :=
  ⟨a.v,fun x hx => a.unit x (event_ac μ A x hx)⟩

lemma event_abs : (a.onEvent A).ensemble.state.AC a.ensemble.state := by
  intro v hv
  rw [quad_state] at hv ⊢
  change μ.E (fun x => (a.v x ⬝ᵥ v)^2) = 0 at hv
  change (μ.condition A).E (fun x => (a.v x ⬝ᵥ v)^2) = 0
  rw [← (μ.condition A).E_const 0]
  apply Law.E_congr
  intro x hx
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (μ.nn i) (sq_nonneg (a.v i ⬝ᵥ v)))).mp hv x (mem_univ x))).resolve_left
      (event_ac μ A x hx).ne'

variable [DecidableEq ι]

lemma rel_onEvent : (a.onEvent A).ensemble.state.rel a.ensemble.state =
    -(a.onEvent A).H - (μ.condition A).E (a.ensemble.test a.ensemble.state.logM) := by
  rw [State.rel_eq,trace_mul_comm,← Ensemble.mean_test]
  rfl

lemma rel_complement :
    μ.prob A * (a.onEvent A).ensemble.state.rel a.ensemble.state +
    μ.prob (fun x => ¬ A x) * (a.onEvent (fun x => ¬ A x)).ensemble.state.rel a.ensemble.state =
    a.H - μ.prob A * (a.onEvent A).H -
      μ.prob (fun x => ¬ A x) * (a.onEvent (fun x => ¬ A x)).H := by
  rw [rel_onEvent,rel_onEvent]
  have he := event_split μ A (a.ensemble.test a.ensemble.state.logM)
  have hh : μ.E (a.ensemble.test a.ensemble.state.logM) = -a.H := by
    rw [show μ.E _ = _ from a.ensemble.mean_test _,trace_mul_comm,State.trace_log_self]
    rfl
  linarith

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.Balance
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

namespace Signal
variable (a : Signal μ ι)

lemma H_congr {ν : Law X} (b : Signal ν ι) (h : μ = ν) (hv : a.v = b.v) : a.H = b.H := by
  subst ν
  cases a
  cases b
  cases hv
  rfl

def Balanced (K : ℝ) : Prop := ∀ A : X → Prop, 0 < μ.prob A →
  K * (a.H - (a.onEvent A).H) ≤ -log (μ.prob A)

theorem select {K : ℝ} (hk : 0 ≤ K) : ∃ A : X → Prop,
    0 < μ.prob A ∧ -log (μ.prob A) ≤ K * log (Fintype.card ι:ℝ) ∧
    (a.onEvent A).Balanced K := by
  let S : Finset (X → Prop) := univ.filter (fun A => 0 < μ.prob A)
  let V (A : X → Prop) := -log (μ.prob A) + K * (a.onEvent A).H
  have ht : (fun _ => True) ∈ S := by simp [S,event_full]
  obtain ⟨A,hA,hm⟩ := S.exists_min_image V ⟨_,ht⟩
  have hp := (mem_filter.mp hA).2
  refine ⟨A,hp,?_,?_⟩
  · have hv := hm _ ht
    simp only [V,event_full,log_one,neg_zero,zero_add] at hv
    exact (le_add_of_nonneg_right (mul_nonneg hk (a.onEvent A).H_nonneg)).trans
      (hv.trans (mul_le_mul_of_nonneg_left (a.onEvent _).H_le hk))
  intro B hB
  have hi : μ.prob (fun x => A x ∧ B x) = μ.prob A * (μ.condition A).prob B :=
    (event_prob μ A B).symm
  have hh := hm _ (mem_filter.mpr ⟨mem_univ _,hi.symm ▸ mul_pos hp hB⟩)
  have he := ((a.onEvent A).onEvent B).H_congr (a.onEvent (fun x => A x ∧ B x))
    (event_condition μ A B hp hB) rfl
  rw [he]
  unfold V at hh
  rw [hi,log_mul hp.ne' hB.ne'] at hh
  linarith

lemma balanced_drop {K : ℝ} (h : a.Balanced K) (A : X → Prop) :
    K * (μ.prob A * (a.H - (a.onEvent A).H)) ≤ μ.prob A * (-log (μ.prob A)) := by
  rcases (μ.prob_nn A).eq_or_lt with h₀|h₀
  · simp [← h₀]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h A h₀) h₀.le

lemma balanced_rel {K : ℝ} (hk : 0 ≤ K) (h : a.Balanced K)
    {A : X → Prop} (ha : 0 < μ.prob A) :
    K * (a.onEvent A).ensemble.state.rel a.ensemble.state ≤ 1 - log (μ.prob A) := by
  let B := fun x => ¬A x
  have ht : μ.prob A + μ.prob B = 1 := event_add μ A
  have hl : μ.prob B * (-log (μ.prob B)) ≤ μ.prob A := by
    rcases (μ.prob_nn B).eq_or_lt with he|he
    · rw [← he,zero_mul]; exact ha.le
    have hu := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos he) he.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ he.ne'] at hu
    linarith
  have hb := (a.balanced_drop h B).trans hl
  have hv := mul_nonneg hk (mul_nonneg (μ.prob_nn B)
    (State.rel_nonneg _ _ (a.event_abs B)))
  have he := congrArg (fun t => K * t) (a.rel_complement A)
  change K * (_ + μ.prob B * (a.onEvent B).ensemble.state.rel a.ensemble.state) =
    K * (a.H - _ - μ.prob B * (a.onEvent B).H) at he
  apply le_of_mul_le_mul_left _ ha
  linarith only [hv,hb,he,a.balanced_drop h A,congrArg (fun t => K * t * a.H) ht]

theorem onEvent_test {K : ℝ} (hk : 0 < K) (h : a.Balanced K)
    {A : X → Prop} (ha : 0 < μ.prob A) {F : Mat ι} (hf : Contractive F) :
    (μ.condition A).E (fun x => quad F (a.v x)) ≤
      2 * (F * a.ensemble.state.A).trace + 2 * ((1 - log (μ.prob A))/K) := by
  have ht := effect_bound (a.event_abs A) hf
  rw [← Ensemble.mean_test] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [le_div_iff₀ hk,mul_comm]
  exact a.balanced_rel hk.le h ha

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.Independent
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

lemma tail_log {t ε : ℝ} {N : ℕ} (he : 0 < ε) (hh : ε^N / 2 ≤ t) :
    1 - log t ≤ 1 + log 2 - N * log ε := by
  have h := log_le_log (by positivity : 0 < ε^N/2) hh
  rw [log_div (by positivity) (by norm_num),log_pow] at h
  linarith

lemma tail_event {A B : X → Prop} {ε : ℝ} {N : ℕ} (he : 0 < ε)
    (ha : 1/2 ≤ μ.prob A) (hb : ε^N < (μ.condition A).prob B) :
    ε^N / 2 ≤ μ.prob (fun x => A x ∧ B x) := by
  rw [← event_prob,div_eq_inv_mul,← one_div]
  exact mul_le_mul ha hb.le (by positivity) (μ.prob_nn _)

theorem independent_tail (a : Signal μ ι) {K D τ ε : ℝ} {N : ℕ} {W F : Mat ι}
    (hk : 0 < K) (ht : 0 < τ) (he : 0 < ε)
    (hb : a.Balanced K) (hw : Cut a.ensemble.state.A D W)
    (hf : Contractive F) (g : X → ι → ℝ)
    (ha : ∀ x, a.v x = direction (g x))
    (hu : ∀ x, 0 < μ x → 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1)
    (A : X → Prop) (hs : 1/2 ≤ μ.prob A)
    (hy : ∀ x, 0 < μ x → A x → τ^2/4 ≤ ((1-W) *ᵥ g x) ⬝ᵥ ((1-W) *ᵥ g x))
    (hc : 2 * (D * F.trace) + 2 * ((1 + log 2 - N * log ε)/K) < ε * (τ^2/4)) :
    (μ.condition A).prob (fun x => ε < quad F (direction ((1-W) *ᵥ g x))) ≤ ε^N := by
  by_contra! h
  let B := fun x => A x ∧ ε < quad F (direction ((1-W) *ᵥ g x))
  have hz : ε^N / 2 ≤ μ.prob B := tail_event he hs h
  have hp : 0 < μ.prob B := lt_of_lt_of_le (by positivity) hz
  let T := (1-W)ᵀ * F * (1-W)
  have hT : Contractive T := compress_effect hf (effect_norm hw.effect_low)
  have h₁ : ε * (τ^2/4) ≤ (μ.condition B).E (fun x => quad T (a.v x)) := by
    rw [← (μ.condition B).E_const (ε * (τ^2/4))]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hA,hB⟩ := (μ.condition_pos_iff _ hp _).mp hx
    obtain ⟨hg,hg'⟩ := hu x hx
    have h' := hy x hx hA
    rw [ha]
    exact direction_rare hg hg' hf.1 he h' (lt_of_lt_of_le (by positivity) h') hB
  refine hc.not_ge ((h₁.trans (a.onEvent_test hk hb hp hT)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (hw.pair_low hf.1) (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tail_log he hz) hk.le)
      (by norm_num))

end LogRank.CubePower
end

-- LogRank.CubePower.Registers
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  {μ : Law X}

namespace Signal

lemma forget (a : Signal μ (ι × κ)) (b : Signal μ κ) (u : X → ι → ℝ)
    (hu : ∀ x, 0 < μ x → u x ⬝ᵥ u x = 1)
    (he : ∀ x i j, a.v x (i,j) = u x i * b.v x j) :
    a.ensemble.state.marginal = b.ensemble.state := by
  apply State.ext
  ext j k
  change (∑ i, a.ensemble.state.A (i,j) (i,k)) = _
  simp only [Ensemble.state_apply,ensemble,he]
  rw [← Law.E_sum]
  refine μ.E_congr fun x hx => ?_
  calc
    _ = ∑ i, (u x i * u x i) * (b.v x j * b.v x k) := sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← Finset.sum_mul,← dotProduct,hu x hx,one_mul]

def pull (b : Signal μ κ) (e : ι ≃ κ) : Signal μ ι where
  v x i := b.v x (e i)
  unit x hx := (Equiv.sum_comp e (fun j => b.v x j * b.v x j)).trans (b.unit x hx)

lemma pull_state (b : Signal μ κ) (e : ι ≃ κ) :
    (b.pull e).ensemble.state = b.ensemble.state.pull e :=
  Ensemble.state_pull (b.pull e).ensemble b.ensemble e rfl fun _ _ => rfl

def across (m n : ℕ) (ι κ : Type) := (Fin m → ι) × (Fin n → κ)

variable (a : Signal μ ι) (b : Signal μ κ) (c : Signal μ τ)

def blocks (m n : ℕ) := (a.copies m).prod (b.copies n)

def join (ι κ : Type) (m n r s : ℕ) :
    ((Fin m → ι) × (Fin n → κ)) × ((Fin r → ι) × (Fin s → κ)) ≃
      ((Fin (m+r) → ι) × (Fin (n+s) → κ)) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    ((Fin.appendEquiv m r).prodCongr (Fin.appendEquiv n s))

lemma joined (m n r s : ℕ) (x : X)
    (i : ((Fin m → ι) × (Fin n → κ)) × ((Fin r → ι) × (Fin s → κ))) :
    ((a.blocks b m n).prod (a.blocks b r s)).v x i =
      (a.blocks b (m+r) (n+s)).v x (join ι κ m n r s i) := by
  change _ = (∏ k : Fin (m+r), a.v x (Fin.append i.1.1 i.2.1 k)) *
    (∏ k : Fin (n+s), b.v x (Fin.append i.1.2 i.2.2 k))
  rw [Fin.prod_univ_add,Fin.prod_univ_add (a := n)]
  simp only [Fin.append_left,Fin.append_right]
  exact mul_mul_mul_comm _ _ _ _

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

lemma II_pull (e : τ ≃ ι) :
    (a.pull e).II b = a.II b := by
  rw [II,II,H_pull (a.pull e) a e (fun _ _ => rfl),
    H_pull _ (a.prod b) (e.prodCongr (Equiv.refl κ)) (fun _ _ => rfl)]

theorem discard : a.II b ≤ (c.prod a).II b := by
  let e := (Equiv.prodAssoc τ ι κ).symm
  have ht := State.rel_dpi (State.pull_ac _ _ e ((c.prod a).ac b))
  rw [State.pull_rel,rel_eq,← pull_state,← pull_state] at ht
  have hf := forget ((((c.prod a).prod b).pull e)) (a.prod b) c.v c.unit
    (fun x i j => mul_assoc _ _ _)
  have hg := forget (((c.prod a).independent b).pull e) (a.independent b)
    (fun f => c.v (f true)) (fun f hf => c.unit _ (Law.tensor_pos _ hf true))
    (fun x i j => mul_assoc _ _ _)
  rw [hf,hg,rel_eq] at ht
  exact ht

def S (m n : ℕ) : ℝ := (a.blocks b m n).H

lemma S_mono (m n r s : ℕ) :
    a.S b m n + a.S b r s ≥ a.S b (m+r) (n+s) := by
  have h := (a.blocks b m n).nonneg (a.blocks b r s)
  rw [II,H_pull _ _ (join ι κ m n r s) (a.joined b m n r s)] at h
  exact sub_nonneg.mp h

lemma S_II (m n r s : ℕ) :
    (a.blocks b m n).II (a.blocks b r s) =
      a.S b m n + a.S b r s - a.S b (m+r) (n+s) := by
  rw [II,H_pull _ _ (join ι κ m n r s) (a.joined b m n r s)]
  rfl

lemma S_more (m n r s i j : ℕ) :
    a.S b m n + a.S b r s - a.S b (m+r) (n+s) ≤
      a.S b (i+m) (j+n) + a.S b r s - a.S b (i+m+r) (j+n+s) := by
  rw [← S_II,← S_II]
  have ht := discard (a.blocks b m n) (a.blocks b r s) (a.blocks b i j)
  have he : (a.blocks b i j).prod (a.blocks b m n) =
      (a.blocks b (i+m) (j+n)).pull (join ι κ i j m n) := by
    have eq (x) : ((a.blocks b i j).prod (a.blocks b m n)).v x =
        ((a.blocks b (i+m) (j+n)).pull (join ι κ i j m n)).v x :=
      funext (a.joined b i j m n x)
    have ext {ι : Type} [Fintype ι] {u v : Signal μ ι} (h : u.v = v.v) : u = v := by
      cases u; cases v; congr
    exact ext (funext eq)
  rw [he,II_pull] at ht
  exact ht

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.Blocks
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

lemma S_left (m : ℕ) : a.S b m 0 = (a.copies m).H := by
  apply H_pull _ _ (Equiv.prodUnique _ _)
  intro x i
  change (a.copies m).v x i.1 * (∏ j : Fin 0, b.v x (i.2 j)) = (a.copies m).v x i.1
  simp

lemma S_right (n : ℕ) : a.S b 0 n = (b.copies n).H := by
  apply H_pull _ _ (Equiv.uniqueProd _ _)
  intro x i
  change (∏ j : Fin 0, a.v x (i.1 j)) * (b.copies n).v x i.2 = (b.copies n).v x i.2
  simp

lemma S_zero : a.S b 0 0 = 0 := by rw [S_left]; exact a.ensemble.H_zero

lemma S_nonneg (m n : ℕ) : 0 ≤ a.S b m n := (a.blocks b m n).H_nonneg

lemma S_mult (m n t : ℕ) : a.S b (t*m) (t*n) ≤ (t:ℝ) * a.S b m n := by
  induction t with
  | zero => simp [S_zero]
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (a.S_mono b _ _ _ _).trans (add_le_add_left ih _)

lemma S_cond (m n t : ℕ) :
    a.S b (t*m) n - a.S b 0 n ≤ (t:ℝ) * (a.S b m n - a.S b 0 n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht := a.S_more b 0 n m 0 (t*m) 0
    simp only [zero_add,add_zero] at ht
    rw [Nat.succ_mul,Nat.cast_succ]
    linarith

lemma S_compare (m n : ℕ) :
    a.S b m 0 + a.S b 0 n - a.S b m n ≤ 2*a.S b m n - a.S b (2*m) (2*n) := by
  have h := a.S_more b m 0 0 n 0 n
  have h' := a.S_more b 0 n m n m 0
  simp only [zero_add,add_zero] at h h'
  rw [two_mul m,two_mul n]
  linarith

def gain (n : ℕ) := (a.copies n).II (b.copies n)

lemma gain_eq (n : ℕ) : a.gain b n = a.S b n 0 + a.S b 0 n - a.S b n n := by
  rw [S_left,S_right]
  rfl

def potential (d n : ℕ) := (d:ℝ) * a.S b n 0 + 2 * a.S b (d*n) n

lemma potential_nonneg (d n : ℕ) : 0 ≤ a.potential b d n :=
  (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (a.S_nonneg b n 0)))
    (mul_nonneg (by norm_num) (a.S_nonneg b _ _))

lemma potential_first {d : ℕ} (hcard : Fintype.card κ ≤ Fintype.card ι ^ d) :
    a.potential b d 1 ≤ 5 * d * log (Fintype.card ι:ℝ) := by
  have hn (α : Type) [Fintype α] (u : Signal μ α) : 0 < (Fintype.card α:ℝ) :=
    Nat.cast_pos.mpr (u.ensemble.state.rank_pos.trans_le (rank_le_card_width _))
  have hb := b.H_le.trans (log_le_log (hn κ b)
    (by exact_mod_cast hcard : (Fintype.card κ:ℝ) ≤ (Fintype.card ι:ℝ)^d))
  rw [log_pow] at hb
  have hs := a.S_mono b d 0 0 1
  have hm := a.S_mult b 1 0 d
  simp only [zero_add,add_zero,mul_zero,mul_one] at hs hm
  have h₁ : a.S b 1 0 = a.H := by rw [S_left]; exact a.ensemble.H_one
  have h₂ : a.S b 0 1 = b.H := by rw [S_right]; exact b.ensemble.H_one
  rw [potential,mul_one]
  rw [h₂] at hs
  have ht := mul_le_mul_of_nonneg_left (h₁.le.trans a.H_le) (Nat.cast_nonneg (α := ℝ) d)
  linarith

lemma potential_step (d n : ℕ) :
    a.potential b d (2*d*n) ≤ 2*(d:ℝ) * (a.potential b d n - d*a.gain b n) := by
  have hu := a.S_mult b (d*n) 0 2
  have hv := a.S_mult b (2*(d*n)) (2*n) d
  simp only [Nat.cast_ofNat,mul_zero,← Nat.mul_assoc] at hu hv
  rw [show d*2*n = 2*d*n by ring,show d*2*d*n = d*(2*d*n) by ring] at hv
  have h := a.S_compare b (d*n) n
  rw [← Nat.mul_assoc] at h
  rw [potential,potential,gain_eq]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d),hv,
    mul_le_mul_of_nonneg_left (a.S_cond b n n d) (Nat.cast_nonneg (α := ℝ) d)]

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.Telescope
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

theorem telescope {d J : ℕ} {c : ℝ} (hd : 0 < d)
    (hcard : Fintype.card κ ≤ Fintype.card ι ^ d)
    (hg : ∀ j < J, ((2*d:ℕ)^j:ℝ) * c ≤ a.gain b ((2*d)^j)) :
    (J:ℝ) * c ≤ 5 * log (Fintype.card ι:ℝ) := by
  have h (j : ℕ) (hj : j ≤ J) : a.potential b d ((2*d)^j) ≤
      ((2*d:ℕ)^j:ℝ) * (a.potential b d 1 - j*d*c) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',Nat.cast_succ]
      refine (a.potential_step b d _).trans ?_
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ := mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg (α := ℝ) d)
      push_cast
      push_cast at h₁ h₂
      have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂)
        (show (0:ℝ) ≤ 2*d by positivity)
      linarith
  have h₀ := le_trans (a.potential_nonneg b _ _) (h J le_rfl)
  have h' : 0 ≤ a.potential b d 1 - J*d*c :=
    nonneg_of_mul_nonneg_right h₀ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  linarith [a.potential_first b hcard]

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.Strings
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

def refMass (ε : ℝ) (b : Bool) : ℝ := if b then 0 else 1-ε

lemma binary_lower (p : Law Bool) {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1)
    (hp : 3/4 ≤ p true) :
    (3/4)*(-log ε) - log 2 ≤ testKL p (refMass ε) ε := by
  have ht : 0 < p true := lt_of_lt_of_le (by norm_num) hp
  have hh := p.H_le_log_card univ (fun x _ => mem_univ _)
  simp only [Law.H,Law.E,Fintype.sum_bool,card_univ,Fintype.card_bool,Nat.cast_ofNat] at hh
  simp only [testKL,refMass,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,zero_add,
    sub_add_cancel,div_one,log_div ht.ne' he.ne']
  linarith [mul_le_mul_of_nonneg_right hp (neg_nonneg.mpr (log_nonpos he.le h1))]

lemma samples_bool (μ : Law X) (g : X → X → ℝ) :
    (μ.samples Bool).E (fun ω => g (ω true) (ω false)) = μ.E (fun z => μ.E fun x => g x z) := by
  simp only [Law.E,Law.samples_apply,Fintype.prod_bool,mul_sum]
  rw [← Fintype.sum_prod_type (fun z : X × X => μ z.1 * (μ z.2 * g z.2 z.1))]
  exact Fintype.sum_equiv (Equiv.boolArrowEquivProd X) _ _ fun ω =>
    show _ = μ (ω false) * (μ (ω true) * g (ω true) (ω false)) by ring

namespace Signal
variable (a : Signal μ ι) (b : Signal μ κ)

omit [DecidableEq ι] [DecidableEq κ] in
lemma copies_pair (n : ℕ) :
    ((a.prod b).ensemble.copies (Fin n)).state =
      ((a.copies n).prod (b.copies n)).ensemble.state.pull
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)) := by
  refine Ensemble.state_pull _ _ _ rfl ?_
  intro x i
  change (∏ j : Fin n, a.v x (i j).1 * b.v x (i j).2) = _
  rw [prod_mul_distrib]; rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma copies_independent (n : ℕ) :
    ((a.independent b).ensemble.copies (Fin n)).state =
      ((a.copies n).independent (b.copies n)).ensemble.state.pull
        (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => ι) (fun _ => κ)) := by
  refine Ensemble.state_pull _ _ _ rfl ?_
  intro x i
  change (∏ j : Fin n, a.v (x true) (i j).1 * b.v (x false) (i j).2) = _
  rw [prod_mul_distrib]; rfl

lemma deviation_prob (M : Measurement Bool (ι × κ)) {ε t : ℝ}
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad (M.F true) (pairVec (a.v x) (b.v z))) ≤ t) :
    (μ.samples Bool).prob (M.deviation (a.independent b).ensemble (refMass ε) ε) ≤ t := by
  let B := (a.independent b).ensemble
  let T := fun x z => ε < quad (M.F true) (pairVec (a.v x) (b.v z))
  refine le_trans (b := (μ.samples Bool).prob (fun ω => T (ω true) (ω false))) ?_ ?_
  · rw [Law.prob_E,Law.prob_E]
    refine Law.E_mono _ ?_
    intro ω hω
    split
    next hω' =>
      rcases hω' with ⟨j,hj⟩
      cases j with
      | false =>
        have hl : B.test (M.F false) ω ≤ 1 :=
          ((M.contractive _).le _).trans_eq (B.unit _ hω)
        have hu : 1 < B.test (M.F false) ω := by simpa [refMass,B] using hj
        exact (hu.not_ge hl).elim
      | true =>
        have hu : T (ω true) (ω false) := by
          change refMass ε true + ε < quad (M.F true)
            (pairVec (a.v (ω true)) (b.v (ω false))) at hj
          simpa [T,refMass] using hj
        rw [ite_eq_left hu]
    next => split <;> norm_num
  rw [Law.prob_E,samples_bool μ (fun x z => if T x z then 1 else 0),← μ.E_const t]
  exact μ.E_mono fun z hz => by rw [← Law.prob_E]; exact h z hz

lemma measure (M : Measurement Bool (ι × κ)) {ε : ℝ} {n : ℕ}
    (he : 0 < ε) (he' : ε ≤ 1) (hn : 0 < n)
    (hc : 3/4 ≤ μ.E (fun x => quad (M.F true) (pairVec (a.v x) (b.v x))))
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad (M.F true) (pairVec (a.v x) (b.v z))) ≤ ε^n) :
    (n : ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ a.gain b n := by
  have ha : ((a.prod b).ensemble.copies (Fin n)).state.AC
      ((a.independent b).ensemble.copies (Fin n)).state := by
    rw [copies_pair,copies_independent]
    exact State.pull_ac _ _ _ ((a.copies n).ac (b.copies n))
  have hq (j : Bool) : 0 ≤ refMass ε j := by
    cases j <;> simp [refMass,he']
  have hb := M.compare (a.prod b).ensemble (a.independent b).ensemble
    he hq (by rw [Fintype.card_fin]; exact a.deviation_prob b M h) ha
  rw [Fintype.card_fin,copies_pair,copies_independent,State.pull_rel,rel_eq] at hb
  have ht := binary_lower (M.law (a.prod b).ensemble.state) he he'
    (by change (3:ℝ)/4 ≤ M.mass _ true; rw [M.test_eq]; exact hc)
  have hl := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) n)).trans hb
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [gain]
  linarith only [hl,mul_le_mul_of_nonneg_right hp (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem grouped {G : Mat (ι × κ)} {ε : ℝ} {d J : ℕ}
    (hs : Gᵀ = G) (hi : G * G = G)
    (hd : 0 < d) (hcard : Fintype.card κ ≤ Fintype.card ι ^ d)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 3/4 ≤ μ.E (fun x => quad G (pairVec (a.v x) (b.v x))))
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad G (pairVec (a.v x) (b.v z))) ≤ ε^((2*d)^J)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * log (Fintype.card ι:ℝ) := by
  apply a.telescope b hd hcard
  intro j hj
  rw [← Nat.cast_pow]
  refine a.measure b (n := (2*d)^j) (yesNo G hs hi) he he' (by positivity) hc ?_
  intro z hz
  exact (h z hz).trans (pow_le_pow_of_le_one he.le he'
    (Nat.pow_le_pow_right (by positivity) hj.le))

end Signal
end LogRank.CubePower
end

-- LogRank.CubePower.Barrier
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

lemma half_mass {g : X → ℝ} {c : ℝ} (hc : 0 < c) (hn : ∀ x, 0 ≤ g x)
    (h : μ.E g ≤ c/2) : 1/2 ≤ μ.prob (fun x => g x ≤ c) := by
  let A := fun x => g x ≤ c
  have he : c * μ.prob (fun x => ¬A x) ≤ μ.E g := by
    rw [Law.prob_E,← Law.E_mul_left]
    refine μ.E_mono fun x _ => ?_
    split
    next hh => rw [mul_one]; exact (not_le.mp hh).le
    rw [mul_zero]; exact hn x
  have hh := congrArg (fun t => c*t) (event_add μ A)
  change 1/2 ≤ μ.prob A
  apply le_of_mul_le_mul_left _ hc
  linarith

def response (Q : Mat (ι × κ)) (f : X → ι → ℝ) (v : X → κ → ℝ) (x : X) :=
  fixRight Q (v x) *ᵥ f x

omit [Fintype X] in
lemma response_bounds {Q : Mat (ι × κ)} (hq : Contractive Q)
    {f : X → ι → ℝ} {v : X → κ → ℝ} {x : X} {τ : ℝ}
    (ht : 0 < τ) (hf : f x ⬝ᵥ f x ≤ 1) (hv : v x ⬝ᵥ v x = 1)
    (hs : τ ≤ quad Q (pairVec (f x) (v x))) :
    0 < response Q f v x ⬝ᵥ response Q f v x ∧
    response Q f v x ⬝ᵥ response Q f v x ≤ 1 := by
  rw [← fixRight_quad] at hs
  exact ⟨(sq_pos_of_pos ht).trans_le (response_lower ht.le hf hs),
    (effect_norm (hq.fixRight hv) _).trans hf⟩

theorem barrier {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : X → ι → ℝ) (v : X → κ → ℝ)
    {K D τ ε α : ℝ} {n J b : ℕ}
    (hk : 0 < K) (hd : 0 ≤ D) (ht : 0 < τ) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hb : 0 < b) (hcard : Fintype.card κ ≤ Fintype.card ι ^ b)
    (hf : ∀ x, 0 < μ x → f x ⬝ᵥ f x ≤ 1)
    (hv : ∀ x, 0 < μ x → v x ⬝ᵥ v x = 1)
    (hs : ∀ x, 0 < μ x → τ ≤ quad Q (pairVec (f x) (v x)))
    (htr : ∀ x, 0 < μ x → (fixRight Q (v x)).trace ≤ α)
    (a : Signal μ ι) (ha : ∀ x, a.v x = direction (response Q f v x))
    (ha' : a.Balanced K)
    (hcap : ∀ W : Mat ι, Contractive W → D * W.trace ≤ 1 →
      μ.E (fun x => quad W (f x)) ≤ τ^2/8)
    (hc : 2 * (D * (n * α)) + 2 * ((1 + log 2 - ((2*(b*n))^J:ℕ) * log ε)/K) <
      ε * (τ^2/4)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * log (Fintype.card ι:ℝ) := by
  obtain ⟨W,hw⟩ := cut_exists a.ensemble.state.psd hd
  let L := 1-W
  let g := response Q f v
  let A := fun x => quad W (f x) ≤ τ^2/4
  have ht' : 0 < τ^2/4 := by positivity
  have hA : 1/2 ≤ μ.prob A := by
    apply half_mass ht' (fun x => quad_nonneg hw.effect.1 (f x))
    linarith only [hcap W hw.effect (hw.cost.trans_eq a.ensemble.state.tr)]
  have hA' : 0 < μ.prob A := lt_of_lt_of_le (by norm_num) hA
  have hu (x) (hx : 0 < μ x) : 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1 :=
    response_bounds hq ht (hf x hx) (hv x hx) (hs x hx)
  have hy (x) (hx : 0 < μ x) (hax : A x) : τ^2/4 ≤ (L *ᵥ g x) ⬝ᵥ (L *ᵥ g x) := by
    have h := hs x hx
    rw [← fixRight_quad] at h
    exact remove_low_mass ht (hf x hx) (hu x hx).2 h hw.symm hw.idem hax
  obtain ⟨G,hg⟩ := cut_exists (lifted_pos (L := L) hn hq)
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  let u : Signal (μ.condition A) ι := ⟨fun x => direction (L *ᵥ g x),fun x hx => by
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact direction_unit (ht'.trans_le (hy x hx hax))⟩
  let w : Signal (μ.condition A) (Fin n → κ) := ⟨fun x => copiesVec (Fin n) (v x),
    fun x hx => copies_unit _ (hv x (event_ac μ A x hx))⟩
  have hdim : Fintype.card (Fin n → κ) ≤ Fintype.card ι ^ (b*n) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left hcard _
  refine u.grouped w hg.symm hg.idem (Nat.mul_pos hb hn) hdim he he' ?_ ?_
  · rw [← (μ.condition A).E_const (3/4)]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact amplified_success ht hn hn' hq hw.symm_low hw.idem_low hg
      (hv x hx) (hf x hx) (hy x hx hax)
  intro z hz
  have hz' := event_ac μ A z hz
  let F := fixRight G (w.v z)
  have hF : Contractive F := hg.effect.fixRight (w.unit z hz)
  have htrace : F.trace ≤ n*α :=
    (amplified_trace hn hq hw.symm_low hw.idem_low hg (hv z hz')).trans
      (mul_le_mul_of_nonneg_left (htr z hz') (Nat.cast_nonneg _))
  have htail := independent_tail (N := (2*(b*n))^J) a hk ht he ha' hw hF g ha hu A hA hy
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htrace hd) (by norm_num)) le_rfl) hc)
  simp only [F,fixRight_quad] at htail
  exact htail

end LogRank.CubePower
end

-- LogRank.TangentStates.Spec
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

def exponent (D : ℝ) : ℝ := (10^6 * (D+1))^6

def rate (D : ℝ) : ℝ := 100 / exponent D

def Rare (R Z : State ι) (M α : ℝ) : Prop :=
  ∀ J : Mat ι, Contractive J → (J * Z.A).trace ≤ 1/M → (J * R.A).trace ≤ M^(-α)

def Comparison : Prop :=
  ∀ {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : Law X}
    (a : Signal μ ι) (ψ : Signal μ κ) {D k M : ℝ} {m : ℕ},
    1 ≤ D → 2 ≤ k → 1 ≤ m → exponent D ≤ log k →
    (Fintype.card ι : ℝ) ≤ k^D → (Fintype.card κ : ℝ) ≤ k^(D*m) →
    a.ensemble.Cap 2 1 k → (2*(m:ℝ))^(exponent D) ≤ M → M ≤ k^(4*(D+1)) →
    Rare (a.prod ψ).ensemble.state (a.independent ψ).ensemble.state M (rate D)

def overlap (R Z : State ι) (i j : ι) : ℝ := (R.Uᵀ * Z.U) i j

def tail (R Z : State ι) (L : ℝ) : ℝ :=
  ∑ i, ∑ j, if L * Z.eigen j < R.eigen i then R.eigen i * (overlap R Z i j)^2 else 0

def halfMoment (R Z : State ι) : ℝ :=
  ∑ i, ∑ j, R.eigen i * (overlap R Z i j)^2 * √(R.eigen i / Z.eigen j)

end LogRank.TangentStates
end

-- LogRank.TangentStates.Geometric
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D A C : Mat ι}

lemma solve (hd : D.PosDef) (ha : A.PosSemidef) :
    ∃ T : Mat ι, T.PosSemidef ∧ T * D * T = A := by
  let R := root hd.posSemidef
  have hr : R.PosDef := root_pd hd
  have hs : Rᵀ = R := root_symm _
  have hx : R * R = D := root_mul _
  let S := root (psd_compress ha R)
  have hy : S * S = R * A * R := by rw [show S*S = Rᵀ*A*R from root_mul _,hs]
  refine ⟨R⁻¹ * S * R⁻¹,?_,?_⟩
  · simpa only [inv_symm hr] using psd_compress (root_psd (psd_compress ha R)) R⁻¹
  · have hh : R⁻¹ * D * R⁻¹ = 1 := by rw [← hx,← Matrix.mul_assoc,left_inv hr,one_mul,right_inv hr]
    calc
      _ = R⁻¹ * S * (R⁻¹ * D * R⁻¹) * S * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (S*S) * R⁻¹ := by rw [hh,mul_one,Matrix.mul_assoc R⁻¹ S S]
      _ = A := by rw [hy,← Matrix.mul_assoc,← Matrix.mul_assoc,left_inv hr,one_mul,
        Matrix.mul_assoc,right_inv hr,mul_one]

lemma solve_small (hd : D.PosDef) (hc : C.PosSemidef) (h : Dom (C * D * C) D) :
    Contractive C := by
  let e := frame hc.isHermitian
  let f := hc.isHermitian.eigenvalues
  have he : e.op f = C := spectral _
  apply of_dom_one hc
  rw [← he,← e.op_one]
  apply e.op_dom
  intro i
  have hp : 0 < quad D (e.U.col i) := by
    have hu : e.U.col i ≠ 0 := fun h0 => by
      have := e.col_unit i
      rw [h0,zero_dotProduct] at this
      exact zero_ne_one this
    simpa only [quad,star_trivial] using hd.dotProduct_mulVec_pos hu
  have hx : e.Uᵀ * (C * D * C) * e.U =
      diagonal f * (e.Uᵀ * D * e.U) * diagonal f := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,e.act_op,Matrix.mul_assoc _ (e.op f),
      e.op_act]
    simp only [Matrix.mul_assoc]
  have hq := (h.compress e.U).entry i
  rw [hx,Matrix.mul_diagonal,Matrix.diagonal_mul,gram_entry] at hq
  by_contra! hbad
  have hg : 1 < f i * f i := one_lt_mul_of_lt_of_le hbad hbad.le
  nlinarith only [mul_lt_mul_of_pos_right hg hp,hq]

end LogRank.TangentStates
end

-- LogRank.TangentStates.Clip
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B D C : Mat ι} {L : ℝ}

omit [Fintype ι] in
lemma complement (h : Contractive C) : Contractive (1-C) := ⟨h.2, by simpa using h.1⟩

lemma change_loss (hd : D.PosSemidef) (hc : Contractive C)
    (hdc : C * D * C = A) (h : Dom A D) :
    ((1-C)*A).trace ≤ D.trace - A.trace := by
  have hh := h.pair hc.2
  rw [trace_mul_comm,trace_mul_comm D,Matrix.sub_mul,one_mul,trace_sub] at hh
  have hp := (effect_sq hc).pair hd
  rw [symm_of_psd hc.1,← trace_mul_cycle,hdc] at hp
  rw [Matrix.sub_mul,one_mul,trace_sub] at hh ⊢
  linarith

structure Clip (A B : Mat ι) (L : ℝ) (C : Mat ι) : Prop where
  effect : Contractive C
  same : Dom (C * A * C) A
  other : Dom (C * B * C) (L • A)
  loss : ((1-C)*A).trace ≤ 2/L

theorem clip (ha : A.PosSemidef) (hb : B.PosSemidef) (ht : B.trace ≤ 1)
    (hl : 0 < L) : ∃ C, Clip A B L C := by
  let δ := L⁻¹ / ((Fintype.card ι : ℝ) + 1)
  let D := A + L⁻¹ • B + δ • (1 : Mat ι)
  have hp : 0 < δ := by unfold δ; positivity
  have hf : (L⁻¹ • B).PosSemidef := hb.smul (inv_nonneg.mpr hl.le)
  have hi : (δ • (1 : Mat ι)).PosDef := PosDef.one.smul hp
  have hd : D.PosDef := PosDef.posSemidef_add (ha.add hf) hi
  have h₁ : Dom A D := by
    apply Dom.of_psd
    rw [show D-A = L⁻¹ • B + δ • (1 : Mat ι) by unfold D; abel]
    exact hf.add hi.posSemidef
  have h₂ : Dom (L⁻¹ • B) D := by
    apply Dom.of_psd
    rw [show D-L⁻¹ • B = A + δ • (1 : Mat ι) by unfold D; abel]
    exact ha.add hi.posSemidef
  obtain ⟨C,hc,he⟩ := solve hd ha
  have hw := solve_small hd hc (show Dom (C*D*C) D by rwa [he])
  have h₃ := h₁.compress C
  have h₄ := (h₂.compress C).scale hl.le
  rw [symm_of_psd hc,he] at h₃
  rw [symm_of_psd hc,he,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    mul_inv_cancel₀ hl.ne',one_smul] at h₄
  refine ⟨C,hw,h₃,h₄,(change_loss hd.posSemidef hw he h₁).trans ?_⟩
  unfold D
  rw [trace_add,trace_add,trace_smul,trace_smul,trace_one,
    smul_eq_mul,smul_eq_mul]
  have hδ : δ * (Fintype.card ι:ℝ) ≤ L⁻¹ := by
    have h := div_mul_cancel₀ L⁻¹ (by positivity : (Fintype.card ι:ℝ)+1 ≠ 0)
    unfold δ at *
    nlinarith
  rw [div_eq_mul_inv]
  linarith [mul_le_of_le_one_right (inv_nonneg.mpr hl.le) ht]

end LogRank.TangentStates
end
