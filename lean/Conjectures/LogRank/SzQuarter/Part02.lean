import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.LogRank.SzQuarter.Part01

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.PowersEntropy.Tensor.Outcomes
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]

lemma quad_diagonal (d v : ι → ℝ) : quad (diagonal d) v = ∑ i, d i * (v i)^2 := by
  rw [quad_trace]
  simp only [Matrix.trace,diag_apply,diagonal_mul,projector,vecMulVec_apply,sq]

namespace Resolution

variable {ρ : State ι} (D : Resolution ρ) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1)

def outcomes (hv : v ⬝ᵥ v = 1) : Law ι where
  mass j := ((D.Wᵀ *ᵥ v) j)^2
  nn _ := sq_nonneg _
  total := by
    simp only [sq]
    change (D.Wᵀ *ᵥ v) ⬝ᵥ (D.Wᵀ *ᵥ v) = _
    rw [← quad_one,← quad_compress,transpose_transpose,Matrix.mul_one,D.right,quad_one,hv]

include hv in
lemma quad_logM : quad ρ.logM v = (D.outcomes v hv).E (fun j => log (D.w j)) := by
  rw [D.logM,show D.W * diagonal (log ∘ D.w) * D.Wᵀ =
    (D.Wᵀ)ᵀ * diagonal (log ∘ D.w) * D.Wᵀ by rw [transpose_transpose],
    quad_compress,quad_diagonal]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Resolution

namespace Ensemble

variable (e : Ensemble X ι) {x : X}

lemma outcome_ac (hx : 0 < e.μ x) :
    (e.state.resolution.outcomes (e.s x) (e.unit x hx)).AC e.state.spectrum := by
  intro j hj
  let v := e.state.U.col j
  have hg : 0 < (e.s x ⬝ᵥ v)^2 := by
    rw [dotProduct_comm]
    exact hj
  change 0 < e.state.eigen j
  rw [← e.state.quad_eigen,quad_state,Law.E]
  exact (mul_pos hx hg).trans_le (single_le_sum
    (f := fun y => e.μ y * (e.s y ⬝ᵥ v)^2)
    (fun y _ => mul_nonneg (e.μ.nn y) (sq_nonneg _)) (mem_univ x))

lemma mean_log : e.μ.E (e.test e.state.logM) = -e.state.H := by
  rw [mean_test,trace_mul_comm,State.trace_log_self]

end Ensemble

variable {I : Type} [Fintype I] [DecidableEq I]
  {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

lemma quad_log_product (ρ : State (∀ i, β i)) (d : ∀ i, State (β i))
    (h : ρ.A = productMat fun i => (d i).A)
    (v : ∀ i, β i → ℝ) (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (ha : ∀ i, ((d i).resolution.outcomes (v i) (hv i)).AC (d i).spectrum) :
    quad ρ.logM (productVec v) = ∑ i, quad (d i).logM (v i) := by
  let D := State.productResolution d ρ h
  have hn : productVec v ⬝ᵥ productVec v = 1 := by
    rw [productVec_dot]
    simp only [hv,prod_const_one]
  let p := fun i => (d i).resolution.outcomes (v i) (hv i)
  let q := fun i => (d i).spectrum
  have hp : D.outcomes (productVec v) hn = Law.tensor p := by
    apply Law.ext
    intro x
    change (((productMat (fun i => (d i).U))ᵀ *ᵥ productVec v) x)^2 = _
    rw [productMat_transpose,productMat_mulVec,productVec,← Finset.prod_pow]
    rfl
  rw [D.quad_logM _ hn,hp]
  refine (tensor_E_log p q ha).trans ?_
  exact sum_congr rfl fun i _ =>
    ((d i).resolution.quad_logM (v i) (hv i)).symm

end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Tensor.Bundle
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I X : Type} [Fintype X] {μ : Law X}
  {β : I → Type} [∀ i, Fintype (β i)]

structure Bundle (μ : Law X) (β : I → Type) [∀ i, Fintype (β i)] where
  v : ∀ i, X → β i → ℝ
  unit : ∀ i x, 0 < μ x → v i x ⬝ᵥ v i x = 1

namespace Bundle
variable (B : Bundle μ β)

def factor (i : I) : Ensemble X (β i) := ⟨μ,B.v i,B.unit i⟩

variable [Fintype I] [DecidableEq I]

def common : Ensemble X (∀ i, β i) where
  μ := μ
  s x := productVec fun i => B.v i x
  unit x hx := by rw [productVec_dot]; simp only [B.unit _ x hx,prod_const_one]

def independent : Ensemble (I → X) (∀ i, β i) where
  μ := μ.samples I
  s x := productVec fun i => B.v i (x i)
  unit x hx := by
    rw [productVec_dot]
    exact prod_eq_one fun i _ => B.unit i _ (Law.tensor_pos (fun _ => μ) hx i)

lemma product_state : B.independent.state.A = productMat (fun i => (B.factor i).state.A) := by
  ext a b
  rw [Ensemble.state_apply,productMat,Matrix.of_apply]
  simp only [Ensemble.state_apply,independent,factor,productVec,← prod_mul_distrib]
  exact samples_E_prod μ (fun i x => B.v i x (a i) * B.v i x (b i))

lemma ac : B.common.state.AC B.independent.state := by
  intro v hv
  rw [quad_state,Law.E] at hv ⊢
  have he := (sum_eq_zero_iff_of_nonneg (fun y _ =>
    mul_nonneg (B.independent.μ.nn y) (sq_nonneg (B.independent.s y ⬝ᵥ v)))).mp hv
  refine sum_eq_zero fun x _ => ?_
  change μ x * _ = 0
  rcases (μ.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul]
  have hy : 0 < B.independent.μ (fun _ => x) :=
    prod_pos (fun _ _ => hx)
  exact mul_eq_zero_of_right _ ((mul_eq_zero.mp
    (he (fun _ => x) (mem_univ _))).resolve_left hy.ne')

variable [∀ i, DecidableEq (β i)]

lemma independent_H : B.independent.state.H = ∑ i, (B.factor i).state.H :=
  State.product_H _ _ B.product_state

lemma rel : B.common.state.rel B.independent.state =
    ∑ i, (B.factor i).state.H - B.common.state.H := by
  have he : B.common.μ.E (B.common.test B.independent.state.logM) =
      μ.E (fun x => ∑ i, (B.factor i).test (B.factor i).state.logM x) := by
    apply μ.E_congr
    intro x hx
    exact quad_log_product _ _ B.product_state (fun i => B.v i x) (fun i => B.unit i x hx)
      (fun i => (B.factor i).outcome_ac hx)
  have hf : μ.E (fun x => ∑ i, (B.factor i).test (B.factor i).state.logM x) =
      -∑ i, (B.factor i).state.H := by
    rw [Law.E_sum,← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => (B.factor i).mean_log
  rw [State.rel_eq,trace_mul_comm,← Ensemble.mean_test,he,hf]
  ring

lemma rel_eq : B.common.state.rel B.independent.state =
    B.independent.state.H - B.common.state.H := by
  rw [B.rel,B.independent_H]

end Bundle
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Tensor.Groups
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {I J ι X : Type}

abbrev Fiber (part : I → J) (j : J) := { i // part i = j }

def groupSlots (part : I → J) (ι : Type) :
    (I → ι) ≃ (∀ j, Fiber part j → ι) where
  toFun x _ i := x i
  invFun f i := f (part i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext j i
    rcases i with ⟨i,rfl⟩
    rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι] [Fintype X]

omit [DecidableEq I] [Fintype ι] in
lemma groupSlots_product (part : I → J) (v : I → ι → ℝ) (a : I → ι) :
    tensorVec v a =
      productVec (fun j => tensorVec (fun i : Fiber part j => v i)) (groupSlots part ι a) :=
  (Fintype.prod_fiberwise part (fun i => v i (a i))).symm

namespace Ensemble

variable (e : Ensemble X ι) (part : I → J)

def groups : Ensemble (J → X) (I → ι) where
  μ := e.μ.samples J
  s x := tensorVec (fun i => e.s (x (part i)))
  unit x hx := by
    rw [tensorVec_dot]
    exact prod_eq_one fun i _ => e.unit _ (Law.tensor_pos (fun _ => e.μ) hx (part i))

def bundle : Bundle e.μ (fun j => Fiber part j → ι) where
  v j := (e.copies (Fiber part j)).s
  unit j := (e.copies (Fiber part j)).unit

lemma common_pull :
    (e.copies I).state = (e.bundle part).common.state.pull (groupSlots part ι) := by
  apply state_pull (e.copies I) (e.bundle part).common (groupSlots part ι) rfl
  intro x a
  exact groupSlots_product part (fun _ => e.s x) a

lemma groups_pull :
    (e.groups part).state = (e.bundle part).independent.state.pull (groupSlots part ι) := by
  apply state_pull (e.groups part) (e.bundle part).independent (groupSlots part ι) rfl
  intro x a
  refine (groupSlots_product part (fun i => e.s (x (part i))) a).trans ?_
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  change e.s (x (part i)) (a i) = e.s (x j) (a i)
  rw [i.property]

lemma groups_ac : (e.copies I).state.AC (e.groups part).state := by
  rw [e.common_pull part,e.groups_pull]
  exact State.pull_ac _ _ _ (e.bundle part).ac

variable [DecidableEq ι]

lemma groups_H : (e.groups part).state.H = ∑ j, e.H (Fintype.card (Fiber part j)) := by
  rw [e.groups_pull,State.pull_H,Bundle.independent_H]
  exact sum_congr rfl fun j _ => e.H_copies (Fiber part j)

lemma groups_rel : (e.copies I).state.rel (e.groups part).state =
    (∑ j, e.H (Fintype.card (Fiber part j))) - e.H (Fintype.card I) := by
  rw [← e.groups_H part,← e.H_copies I,e.common_pull part,e.groups_pull,
    State.pull_rel,State.pull_H,State.pull_H,Bundle.rel_eq]

lemma H_zero : e.H 0 = 0 := by
  have h := (e.ρ 0).H_le_log_rank
  have hr := Matrix.rank_le_card_width (e.ρ 0).A
  have hs : (e.ρ 0).A.rank = 1 := by
    exact Nat.le_antisymm (by simpa using hr) (e.ρ 0).rank_pos
  rw [hs,Nat.cast_one,log_one] at h
  exact le_antisymm h (e.ρ 0).H_nonneg

lemma H_one : e.H 1 = e.state.H := by
  let f := Equiv.funUnique (Fin 1) ι
  have he : e.ρ 1 = e.state.pull f := by
    apply state_pull (e.copies (Fin 1)) e f rfl
    intro x a
    change (∏ i, e.s x (a i)) = _
    rw [Fin.prod_univ_one]
    rfl
  rw [H,he,State.pull_H]

end Ensemble
end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.DPI.Variational
noncomputable section
namespace LogRank.PowersEntropy.DPI
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)

def den (t a b : ℝ) := (1-t)*a + t*b

def resolvent (t : ℝ) : ℝ :=
  ∑ i, ∑ j, weight ρ σ i j * ρ.eigen i / den t (ρ.eigen i) (σ.eigen j)

def value (t : ℝ) (X : Mat ι) : ℝ :=
  2 * (X * ρ.A).trace - (1-t) * (Xᵀ * X * ρ.A).trace - t * (X * Xᵀ * σ.A).trace

def coords (X : Mat ι) : Mat ι := σ.Uᵀ * X * ρ.U

lemma coords_one : coords ρ σ 1 = overlap ρ σ := by
  rw [coords,Matrix.mul_one,overlap]

lemma coords_transpose (X : Mat ι) : coords σ ρ Xᵀ = (coords ρ σ X)ᵀ := by
  rw [coords,coords,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]

lemma coords_surj : Function.Surjective (coords ρ σ) := by
  intro T
  refine ⟨σ.U * T * ρ.Uᵀ,?_⟩
  rw [coords,← Matrix.mul_assoc,← Matrix.mul_assoc,σ.U_left,
    one_mul,Matrix.mul_assoc,ρ.U_left,Matrix.mul_one]

lemma tr_pair (X Y : Mat ι) :
    (Xᵀ * Y * ρ.A).trace =
      ∑ i, ∑ j, ρ.eigen i * coords ρ σ X j i * coords ρ σ Y j i := by
  have he : (coords ρ σ X)ᵀ * coords ρ σ Y = ρ.Uᵀ * (Xᵀ * Y) * ρ.U := by
    rw [coords,coords,transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc σ.U,σ.U_right,one_mul]
  rw [ρ.resolution.trace_test]
  change (∑ i, (ρ.Uᵀ * (Xᵀ * Y) * ρ.U) i i * ρ.eigen i) = _
  rw [← he]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [transpose_apply]
  ring

lemma tr_linear (X : Mat ι) :
    (X * ρ.A).trace =
      ∑ i, ∑ j, ρ.eigen i * overlap ρ σ j i * coords ρ σ X j i := by
  simpa only [transpose_one,one_mul,coords_one] using tr_pair ρ σ 1 X

lemma tr_right (X : Mat ι) :
    (X * Xᵀ * σ.A).trace =
      ∑ i, ∑ j, σ.eigen j * coords ρ σ X j i * coords ρ σ X j i := by
  rw [Finset.sum_comm]
  simpa only [transpose_transpose,coords_transpose,transpose_apply] using tr_pair σ ρ Xᵀ Xᵀ

def term (t a b u x : ℝ) : ℝ := 2*(a*u*x) - (1-t)*(a*x*x) - t*(b*x*x)

lemma value_eq (t : ℝ) (X : Mat ι) :
    value ρ σ t X = ∑ i, ∑ j,
      term t (ρ.eigen i) (σ.eigen j) (overlap ρ σ j i) (coords ρ σ X j i) := by
  rw [value,tr_linear ρ σ,tr_pair ρ σ,tr_right ρ σ]
  simp only [term,Finset.mul_sum,← Finset.sum_sub_distrib]

variable {t a b : ℝ}

lemma den_nn (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ den t a b := add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg ht.le hb)

lemma den_ne (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < den t a b := add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg ht.le hb)

lemma term_le (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (u x : ℝ) :
    term t a b u x ≤ a * u^2 * a / den t a b := by
  rcases ha.eq_or_lt with rfl|ha
  · simp only [term,zero_mul,zero_div]
    nlinarith only [mul_nonneg ht.le (mul_nonneg hb (sq_nonneg x))]
  apply (le_div_iff₀ (den_ne ht ht' ha hb)).mpr
  unfold term
  nlinarith only [sq_nonneg (a*u - den t a b*x),
    show ((1-t)*(a*x*x) + t*(b*x*x)) * den t a b = (den t a b)^2*x^2 by
      unfold den; ring]

lemma term_eq (ht : 0 < t) (ht' : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℝ) :
    term t a b u (a*u/den t a b) = a * u^2 * a / den t a b := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [term]
  have hd := (den_ne ht ht' ha hb).ne'
  unfold term
  field_simp
  unfold den
  ring

lemma value_le (ht : 0 < t) (ht' : t < 1) (X : Mat ι) :
    value ρ σ t X ≤ resolvent ρ σ t := by
  rw [value_eq,resolvent]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    term_le ht ht' (ρ.eigen_nonneg i) (σ.eigen_nonneg j) _ _

lemma attained (ht : 0 < t) (ht' : t < 1) :
    ∃ X : Mat ι, value ρ σ t X = resolvent ρ σ t := by
  let T : Mat ι := Matrix.of fun j i =>
    ρ.eigen i * overlap ρ σ j i / den t (ρ.eigen i) (σ.eigen j)
  obtain ⟨X,hX⟩ := coords_surj ρ σ T
  refine ⟨X,?_⟩
  rw [value_eq,resolvent,hX]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    term_eq ht ht' (ρ.eigen_nonneg i) (σ.eigen_nonneg j) _

end LogRank.PowersEntropy.DPI
end

-- LogRank.PowersEntropy.DPI.Path
noncomputable section
namespace LogRank.PowersEntropy.DPI
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (ρ σ : State ι)

def path (t : ℝ) : ℝ :=
  ∑ i, ∑ j, weight ρ σ i j * log (den t (ρ.eigen i) (σ.eigen j))

def slope (t : ℝ) : ℝ :=
  ∑ i, ∑ j, weight ρ σ i j * ((σ.eigen j - ρ.eigen i) / den t (ρ.eigen i) (σ.eigen j))

lemma path_rel : path ρ σ 0 - path ρ σ 1 = ρ.rel σ := by
  simp only [path,den,sub_zero,sub_self,zero_mul,one_mul,add_zero,zero_add,
    weighted_log_left,weighted_log_right,State.rel_eq]

lemma den_pos {t a b : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hb : 0 < b) :
    0 < den t a b := by
  rcases ht.1.eq_or_lt with hz|hz
  · simp [den,← hz,ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hz hb)

lemma den_deriv (t a b : ℝ) :
    HasDerivAt (fun s => den s a b) (b-a) t := by
  have h := (((hasDerivAt_id t).const_sub 1).mul_const a).fun_add ((hasDerivAt_id t).mul_const b)
  simpa only [id,den,neg_mul,one_mul,neg_add_eq_sub] using h

variable {ρ σ} {t : ℝ}

lemma path_deriv (h : ρ.AC σ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (path ρ σ) (slope ρ σ t) t := by
  unfold path slope
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  by_cases hw : weight ρ σ i j = 0
  · simp only [hw,zero_mul]
    exact hasDerivAt_const t 0
  obtain ⟨ha,hb⟩ := weight_pos h hw
  exact ((den_deriv t _ _).log (den_pos ht ha hb).ne').const_mul _

lemma path_slope_eq (h : ρ.AC σ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    t * slope ρ σ t = 1 - resolvent ρ σ t := by
  rw [slope,resolvent,← weight_sum ρ σ]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hw : weight ρ σ i j = 0
  · simp [hw]
  obtain ⟨ha,hb⟩ := weight_pos h hw
  have hn := (den_pos ht ha hb).ne'
  field_simp
  unfold den
  ring

theorem dpi_of_resolvent {a b : State κ} (h : ρ.AC σ) (hg : a.AC b)
    (hv : ∀ t : ℝ, 0 < t → t < 1 → resolvent a b t ≤ resolvent ρ σ t) :
    a.rel b ≤ ρ.rel σ := by
  let f := fun s => path a b s - path ρ σ s
  have hd (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (slope a b x - slope ρ σ x) x :=
    (path_deriv hg hx).sub (path_deriv h hx)
  have hm : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt) (fun x hx =>
        (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hi := interior_subset hx
    rw [interior_Icc] at hx
    rw [(hd x hi).deriv]
    apply nonneg_of_mul_nonneg_right _ hx.1
    rw [mul_sub,path_slope_eq hg hi,path_slope_eq h hi]
    linarith only [hv x hx.1 hx.2]
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  rw [← path_rel,← path_rel]
  unfold f at hh
  linarith only [hh]

theorem dpi_of_value {a b : State κ} (h : ρ.AC σ) (hg : a.AC b)
    (hv : ∀ (t : ℝ), 0 < t → t < 1 → ∀ Y : Mat κ,
      ∃ X : Mat ι, value a b t Y ≤ value ρ σ t X) :
    a.rel b ≤ ρ.rel σ := by
  apply dpi_of_resolvent h hg
  intro t ht ht'
  obtain ⟨Y,hY⟩ := attained a b ht ht'
  obtain ⟨X,hX⟩ := hv t ht ht' Y
  rw [← hY]
  exact hX.trans (value_le ρ σ ht ht' X)

end LogRank.PowersEntropy.DPI
end

-- LogRank.PowersEntropy.DPI.Partial
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
lemma ptr_eq_sum (A : Mat (ι × κ)) :
    ptr A = ∑ i : ι, A.submatrix (Prod.mk i) (Prod.mk i) := by
  ext j k
  simp [ptr,Matrix.sum_apply]

omit [Fintype κ] in
lemma ptr_psd {A : Mat (ι × κ)} (h : A.PosSemidef) : (ptr A).PosSemidef := by
  rw [ptr_eq_sum]
  exact posSemidef_sum _ fun i _ => h.submatrix _

lemma trace_ptr (A : Mat (ι × κ)) : (ptr A).trace = A.trace := by
  simp only [ptr,Matrix.trace,diag_apply,of_apply,Fintype.sum_prod_type]
  exact sum_comm

def State.marginal (ρ : State (ι × κ)) : State κ :=
  ⟨ptr ρ.A,ptr_psd ρ.psd,(trace_ptr ρ.A).trans ρ.tr⟩

def embedVec [DecidableEq ι] (i : ι) (v : κ → ℝ) (t : ι × κ) : ℝ :=
  if i = t.1 then v t.2 else 0

def embedMat [DecidableEq ι] (Y : Mat κ) : Mat (ι × κ) :=
  Matrix.of fun s t => if s.1 = t.1 then Y s.2 t.2 else 0

variable [DecidableEq ι]

lemma quad_ptr (A : Mat (ι × κ)) (v : κ → ℝ) :
    quad (ptr A) v = ∑ i, quad A (embedVec i v) := by
  rw [ptr_eq_sum,quad_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [quad,dotProduct,mulVec,Fintype.sum_prod_type,embedVec,ite_mul,mul_ite]

lemma State.AC.marginal {ρ σ : State (ι × κ)} (h : ρ.AC σ) :
    ρ.marginal.AC σ.marginal := by
  intro v hv
  change quad (ptr σ.A) v = 0 at hv
  change quad (ptr ρ.A) v = 0
  rw [quad_ptr] at hv ⊢
  exact sum_eq_zero fun i hi => h _ ((sum_eq_zero_iff_of_nonneg
    (fun i _ => quad_nonneg σ.psd (embedVec i v))).mp hv i hi)

lemma embed_mul (Y Z : Mat κ) :
    embedMat (ι := ι) (Y * Z) = embedMat Y * embedMat Z := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases h : i = k
  · simp [embedMat,h,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
  simp [embedMat,h,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

omit [Fintype ι] [Fintype κ] in
lemma embed_transpose (Y : Mat κ) : embedMat (ι := ι) Yᵀ = (embedMat Y)ᵀ := by
  ext s t
  simp only [embedMat,of_apply,transpose_apply,eq_comm]

lemma trace_embed (Y : Mat κ) (A : Mat (ι × κ)) :
    (embedMat Y * A).trace = (Y * ptr A).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    embedMat,ptr,of_apply,ite_mul,zero_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp

theorem State.rel_dpi [DecidableEq κ] {ρ σ : State (ι × κ)} (h : ρ.AC σ) :
    ρ.marginal.rel σ.marginal ≤ ρ.rel σ := by
  apply DPI.dpi_of_value h h.marginal
  intro t _ _ Y
  refine ⟨embedMat Y,le_of_eq ?_⟩
  simp only [DPI.value,← embed_transpose,← embed_mul,trace_embed,State.marginal]

end LogRank.PowersEntropy
end

-- LogRank.PowersEntropy.Diminishing
noncomputable section
namespace LogRank.PowersEntropy
open Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι J : Type} [Fintype X] [Fintype ι] [Fintype J] [DecidableEq J]

def peel (n : ℕ) (ι : Type) : (ι × (Fin n → ι)) ≃ (Fin (n+1) → ι) :=
  Fin.consEquiv (fun _ => ι)

lemma forget_first {n : ℕ} (d : Ensemble X (Fin (n+1) → ι))
    (r : Ensemble X (Fin n → ι)) (u : X → ι → ℝ)
    (hμ : d.μ = r.μ) (hu : ∀ x, 0 < d.μ x → u x ⬝ᵥ u x = 1)
    (h : ∀ x i a, d.s x (Fin.cons i a) = u x i * r.s x a) :
    (d.state.pull (peel n ι)).marginal = r.state := by
  apply State.ext
  ext a b
  change (∑ i, d.state.A (Fin.cons i a) (Fin.cons i b)) = _
  simp only [Ensemble.state_apply,h,← hμ]
  rw [← Law.E_sum]
  apply d.μ.E_congr
  intro x hx
  have he := hu x hx
  unfold dotProduct at he
  calc
    _ = ∑ i, (u x i * u x i) * (r.s x a * r.s x b) :=
      sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← Finset.sum_mul,he,one_mul]

omit [Fintype ι] in
lemma tensorVec_cons {n : ℕ} (v : Fin (n+1) → ι → ℝ) (i : ι) (a : Fin n → ι) :
    tensorVec v (Fin.cons i a) = v 0 i * tensorVec (fun j => v j.succ) a := by
  simp only [tensorVec,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

namespace Ensemble
variable (e : Ensemble X ι)

lemma forget_copy (n : ℕ) : ((e.ρ (n+1)).pull (peel n ι)).marginal = e.ρ n := by
  apply forget_first (e.copies (Fin (n+1))) (e.copies (Fin n)) e.s rfl e.unit
  exact fun x i a => tensorVec_cons (fun _ => e.s x) i a

lemma forget_group {n : ℕ} (p : Fin (n+1) → J) :
    ((e.groups p).state.pull (peel n ι)).marginal = (e.groups (fun i => p i.succ)).state := by
  refine forget_first (e.groups p) (e.groups (fun i : Fin n => p i.succ))
    (fun x => e.s (x (p 0))) rfl ?_ ?_
  · exact fun x hx => e.unit _ (Law.tensor_pos (fun _ => e.μ) hx (p 0))
  exact fun x i a => tensorVec_cons (fun j => e.s (x (p j))) i a

end Ensemble

def isolated (n : ℕ) (i : Fin (n+1)) : Bool := decide (i = Fin.last n)

lemma isolated_succ (n : ℕ) :
    (fun i : Fin (n+1) => isolated (n+1) i.succ) = isolated n := by
  funext i
  simp [isolated]

variable [DecidableEq ι]

lemma last_divergence (e : Ensemble X ι) (n : ℕ) :
    (e.ρ (n+1)).rel (e.groups (isolated n)).state = e.H n + e.H 1 - e.H (n+1) := by
  have ht : Fintype.card (Fiber (isolated n) true) = 1 := by
    simp [Fiber,isolated]
  have hf : Fintype.card (Fiber (isolated n) false) = n := by
    simp [Fiber,isolated,Fintype.card_subtype]
    rw [show (univ.filter fun i => ¬ i = Fin.last n) = univ.erase (Fin.last n) by
      ext i; simp]
    simp
  rw [Ensemble.ρ,e.groups_rel,Fintype.sum_bool,ht,hf,Fintype.card_fin,add_comm]

theorem diminishing : Diminishing := by
  intro X ι _ _ _ e n
  let p := isolated (n+1)
  let f := peel (n+1) ι
  have h := State.rel_dpi (State.pull_ac _ _ f (e.groups_ac p))
  change ((e.ρ (n+2)).pull f).marginal.rel ((e.groups p).state.pull f).marginal ≤ _ at h
  rw [State.pull_rel,e.forget_copy,e.forget_group] at h
  unfold p at h
  rw [isolated_succ] at h
  change (e.ρ (n+1)).rel (e.groups (isolated n)).state ≤
    (e.ρ (n+2)).rel (e.groups (isolated (n+1))).state at h
  rw [last_divergence,last_divergence] at h
  linarith only [h]

end LogRank.PowersEntropy
end

-- LogRank.ScaleTransfer.Spec
noncomputable section
namespace LogRank.ScaleTransfer

open Entropy PowersEntropy SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix

variable {X U V I : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype I]

def Bound (A : Matrix V U ℝ) (R : ℝ) : Prop :=
  ∀ v, vnorm (A *ᵥ v) ≤ R * vnorm v

def cnorm (v : V → ℂ) : ℝ := √(∑ i, ‖v i‖ ^ 2)

structure Gauge (U : Type) where
  J : Type
  [fin : Fintype J]
  E : J → Type
  [ran : ∀ j, Fintype (E j)]
  B : ∀ j, Matrix (E j) U ℝ

instance {U : Type} (g : Gauge U) : Fintype g.J := g.fin
instance {U : Type} (g : Gauge U) (j : g.J) : Fintype (g.E j) := g.ran j

namespace Gauge

def adm (N : Gauge U) (u : U → ℝ) : Prop :=
  vnorm u ≤ 1 ∧ ∀ j, vnorm (N.B j *ᵥ u) ≤ 1

def admC (N : Gauge U) (u : U → ℂ) : Prop :=
  cnorm u ≤ 1 ∧ ∀ j, cnorm ((N.B j).map Complex.ofReal *ᵥ u) ≤ 1

def cost (N : Gauge U) (R h : ℝ) : Prop :=
  log (2 + (Fintype.card N.J : ℝ)) ≤ h ∧ ∀ j, Bound (N.B j) R

end Gauge

def product {W : I → Type} {𝕜 : Type} [CommMonoid 𝕜] (w : ∀ i, W i → 𝕜) :
    (∀ i, W i) → 𝕜 := fun z => ∏ i, w i (z i)

def overlap (w : V → ℂ) (z : V → ℝ) : ℝ := ‖∑ i, w i * (z i : ℂ)‖

def Transfer (c C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U I : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I]
    {W : I → Type} [∀ i, Fintype (W i)]
    {K D R e ξ τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + Fintype.card I + 1/e + 1/ξ + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card (∀ i, W i) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix (∀ i, W i) (V × U) ℝ)
      (N : Gauge U) (M : Gauge (∀ i, W i)) (v : X → V → ℝ)
      (y : X → U → ℝ) (w : X → ∀ i, W i → ℝ),
      Bound A R → N.cost R (K^(c*e)) → M.cost R (K^(c*e)) →
      (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (y x) ∧ M.adm (product (w x)) ∧
        τ ≤ |product (w x) ⬝ᵥ (A *ᵥ prodVec (v x) (y x))|) →
      ∃ y' : U → ℝ, N.adm y' ∧
        exp (-(K^(e/3))) < μ.prob (fun x => ∃ w' : ∀ i, W i → ℂ,
          M.admC (product w') ∧
          τ * (τ/R)^ξ * exp (-C*(D+1)*(1+1/ξ)/e) <
            overlap (product w') (A *ᵥ prodVec (v x) y'))

def LinearTransfer (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U W : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype W]
    {K D R e τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + 1/e + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card W : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix W (V × U) ℝ) (v : X → V → ℝ) (y : X → U → ℝ),
      Bound A R →
      (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ vnorm (y x) ≤ 1 ∧
        τ ≤ vnorm (A *ᵥ prodVec (v x) (y x))) →
      ∃ y' : U → ℝ, vnorm y' ≤ 1 ∧ exp (-(K^(e/3))) <
        μ.prob (fun x => τ * exp (-C*(D+1)/e) < vnorm (A *ᵥ prodVec (v x) y'))

def Change (μ ν : Law X) (b : ℝ) : Prop := ∀ x, ν x ≤ exp b * μ x

def Tails (μ : Law X) (K a : ℝ) (f : X → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → μ.prob (fun x => t < |f x - μ.E f|) ≤ 2 * exp (-(K^a) * t^2)

def Mixed (μ : Law X) (K a : ℝ) (u : X → U → ℝ) (v : X → V → ℝ) : Prop :=
  ∀ B : Matrix U V ℝ, Small B → Tails μ K a (fun x => u x ⬝ᵥ (B *ᵥ v x))

def Scalar (μ : Law X) (K a : ℝ) (v : X → V → ℝ) : Prop :=
  ∀ B : Mat V, Small B → Tails μ K a (fun x => quad B (v x))

def Regularization (L : ℕ) : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
    {K d a b : ℝ}, 2 ≤ K → 1 ≤ d → 0 < a → a < b → b ≤ 1 →
    (2 + log (2 + (Fintype.card I : ℝ)) + log (2*d) + 1/(b-a))^L ≤ log K →
    (∀ i, (Fintype.card (V i) : ℝ) ≤ K^d) →
    ∀ (μ : Law X) (v : ∀ i, X → V i → ℝ),
      (∀ i x, 0 < μ x → vnorm (v i x) ≤ 2) →
      ∃ ν : Law X, Change μ ν (K^b) ∧ (∀ i, Scalar ν K a (v i)) ∧
        (∀ i j, Mixed ν K a (v i) (v j)) ∧
        ∀ i, Mixed ν K a (v i) (fun _ (_ : Unit) => 1)

end LogRank.ScaleTransfer
end

-- LogRank.ScaleCuts.Spec
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]

def base : ℝ := 1/10000

def gaugeRate (α : ℝ) := 10^9 * α

def productPair {𝕜 : Type} [Mul 𝕜] (a : V → 𝕜) (b : U → 𝕜) (z : V × U) : 𝕜 :=
  a z.1 * b z.2

def except (j : J) (w : ∀ j, W j → ℝ) :=
  product (fun i : {i : J // i ≠ j} => w i.val)

def mixedWord {𝕜 : Type} [CommMonoid 𝕜] (j : J) (w z : ∀ j, W j → 𝕜) :=
  product (fun i => if i = j then w i else z i)

def discrepancy (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (v : X → V → ℝ) (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ)
    (t : X → ∀ i, S i → ℝ) : ℝ :=
  (μ.E fun x => prodVec (product (w x)) (product (t x)) ⬝ᵥ
    (A *ᵥ prodVec (v x) (u x))) -
  ∑ j, μ.E fun x => μ.E fun y =>
    prodVec (mixedWord j (w x) (w y)) (product (t y)) ⬝ᵥ
      (A *ᵥ prodVec (v x) (u y))

def cmean (μ : Law X) (f : X → V → ℂ) (i : V) : ℂ := ∑ x, (μ x : ℂ) * f x i

def Stable (μ : Law X) (K : ℝ) (f : X → V → ℂ) : Prop :=
  ∀ ν : Law X, Change μ ν (K^(base/32)) →
    cnorm (cmean μ f - cmean ν f) ≤ K^(-(base/128))

def witness (ν : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (v : X → V → ℝ) (u : U → ℝ) (w : X → ∀ j, W j → ℂ)
    (t : X → ∀ i, S i → ℂ) : ℂ :=
  let mw := fun j => cmean ν (fun x => w x j)
  let ms := cmean ν (fun x => product (t x))
  ∑ x, (ν x : ℂ) * ((productPair (product (w x)) (product (t x)) -
    ∑ j, productPair (mixedWord j (w x) mw) ms) ⬝ᵥ
      (fun z => ((A *ᵥ prodVec (v x) u) z : ℂ)))

def Regular (μ : Law X) (K α : ℝ) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ) : Prop :=
  Nonempty J →
    Scalar μ K base v ∧ Scalar μ K base u ∧
    (∀ j, Mixed μ K base v (fun x => w x j)) ∧
    (∀ j, Mixed μ K base u (fun x => prodVec (except j (w x)) (product (t x)))) ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ σ * K^α ≤ 1 ∧ (∀ j, (Fintype.card (W j) : ℝ) * σ ≤ (K^α)^2) ∧
      ∀ z, μ.E (fun x => (v x ⬝ᵥ z)^2) ≤ σ * (z ⬝ᵥ z)

def Extract (α C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
    {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
    {K D R ξ τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + Fintype.card I + Fintype.card J + 1/ξ + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card ((∀ j, W j) × (∀ i, S i)) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
      (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ) (u : X → U → ℝ)
      (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ),
    Bound A R → N.cost R (K^(10*gaugeRate α)) → M.cost R (K^(10*gaugeRate α)) →
    (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x))) →
    Regular μ K α v u w t → τ ≤ |discrepancy μ A v u w t| →
    ∃ (ν : Law X) (u' : U → ℝ) (w' : X → ∀ j, W j → ℂ) (t' : X → ∀ i, S i → ℂ),
      Change μ ν (K^(base/2)) ∧ N.adm u' ∧
      (∀ x, 0 < ν x → (∀ j, cnorm (w' x j) ≤ 1) ∧
        (∀ i, cnorm (t' x i) ≤ 1) ∧ M.admC (product (t' x))) ∧
      (∀ j, Stable ν K (fun x => w' x j)) ∧ Stable ν K (fun x => product (t' x)) ∧
      τ * (τ/R)^ξ * exp (-C*(D + Fintype.card I + Fintype.card J + 1)/ξ) <
        ‖witness ν A v u' w' t'‖

end LogRank.ScaleCuts
end

-- LogRank.ScaleCuts.Pencils
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def multiplier (C D a : ℝ) := exp (C*(D+1)/a)

def Cover (C : ℝ) (L : ℕ) : Prop :=
  ∀ {U V Z : Type} [Fintype U] [Fintype V] [Fintype Z]
    {K D R a : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < a → a ≤ 1 →
    (2+D+1/a+log (2*R))^L ≤ log K →
    (Fintype.card U : ℝ) ≤ K^D → (Fintype.card V : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D →
    ∀ A : Matrix Z (U × V) ℝ, Bound A R →
    ∃ P : Finset (V → ℝ), (P.card : ℝ) ≤ exp (K^a) ∧ (∀ v ∈ P, vnorm v ≤ 1) ∧
      ∀ u : U → ℂ, cnorm u ≤ 1 →
        (∀ v ∈ P, cnorm ((A.map Complex.ofReal) *ᵥ
          productPair u (fun j => (v j : ℂ))) ≤ 4) →
        ∀ v : V → ℂ, cnorm ((A.map Complex.ofReal) *ᵥ productPair u v)
          ≤ multiplier C D a * cnorm v

def Operator (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X U V Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
    {K D R a ε : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < a → a ≤ 1 → 0 < ε → ε ≤ 1 →
    (2+D+1/a+log (2*R/ε))^L ≤ log K →
    (Fintype.card U : ℝ) ≤ K^D → (Fintype.card V : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D →
    ∀ (μ : Law X) (u : X → U → ℝ) (A : Matrix Z (U × V) ℝ), Bound A R →
      (∀ x, 0 < μ x → vnorm (u x) ≤ 1) → Scalar μ K a u →
      μ.prob (fun x => ∃ v : V → ℝ, (multiplier C D a)^2 *
        (μ.E (fun y => (vnorm (A *ᵥ prodVec (u y) v))^2) + ε^2 * (v ⬝ᵥ v))
        < (vnorm (A *ᵥ prodVec (u x) v))^2) ≤ exp (-(K^(a/2)))

def Relative (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X U V Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
    {K D R a ε : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R → 0 < a → a ≤ 1 → 0 < ε → ε ≤ 1 →
    (2+D+1/a+log (2*R/ε))^L ≤ log K →
    (Fintype.card U : ℝ) ≤ K^D → (Fintype.card V : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D →
    ∀ (μ : Law X) (u : X → U → ℝ) (v : X → V → ℝ) (A : Matrix Z (U × V) ℝ),
      Bound A R → (∀ x, 0 < μ x → vnorm (u x) ≤ 1 ∧ vnorm (v x) ≤ 1) →
      Scalar μ K a u →
      μ.E (fun x => (vnorm (A *ᵥ prodVec (u x) (v x)))^2) ≤
        (multiplier C D a)^2 * μ.E (fun x => μ.E fun y =>
          (vnorm (A *ᵥ prodVec (u y) (v x)))^2) + ε^2

def independent {X I : Type} [Fintype X] [Fintype I] {U : I → Type}
    (μ : Law X) (u : X → ∀ i, U i → ℝ) : Mat (∀ i, U i) :=
  Matrix.of fun v w => ∏ i, μ.E fun x => u x i (v i) * u x i (w i)

def Multi (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X I : Type} [Fintype X] [Fintype I] {U : I → Type} [∀ i, Fintype (U i)]
    {K D a ε : ℝ}, 2 ≤ K → 1 ≤ D → 0 < a → a ≤ 1 → 0 < ε → ε ≤ 1 →
    (2+D+Fintype.card I+1/a+log (2/ε))^L ≤ log K →
    (Fintype.card (∀ i, U i) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (u : X → ∀ i, U i → ℝ),
      (∀ x, 0 < μ x → ∀ i, vnorm (u x i) ≤ 1) →
      (∀ i, Scalar μ K a (fun x => u x i)) →
      ∃ Δ : Mat (∀ i, U i), Δ.PosSemidef ∧ Δ.trace ≤ 2*ε^2 ∧
        Dom (second μ (fun x => product (u x)))
          ((2*(multiplier C D a)^(2*Fintype.card I)) • independent μ u + Δ)

def Estimates (α C : ℝ) (L : ℕ) : Prop :=
  0 < α ∧ gaugeRate α ≤ base/100 ∧ 1 ≤ C ∧ 1 ≤ L ∧
  Extract α C L ∧ Cover C L ∧ Operator C L ∧ Relative C L ∧ Multi C L

end LogRank.ScaleCuts
end

-- LogRank.ScaleNuclear.Dual
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma ip_flip (A B : Matrix I J ℝ) : ip A B = (A * Bᵀ).trace := by
  rw [ip_comm,ip,trace_mul_comm]

lemma dual (A : Matrix I J ℝ) {B : Matrix I J ℝ} (hb : Small B) :
    |ip A B| ≤ nuclear A := by
  let R := root (cogram_psd A)
  have h : R * Rᵀ = A * Aᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨he,hs⟩ := factor (show Dom (A * Aᵀ) (R * Rᵀ) by rw [h]; exact Dom.refl _)
  have hh := psd_contract (root_psd (cogram_psd A)) (hs.comp hb.transpose)
  rw [← Matrix.mul_assoc,he] at hh
  rw [ip_flip]
  exact hh

theorem polar (A : Matrix I J ℝ) : ∃ B : Matrix I J ℝ, Small B ∧ ip A B = nuclear A := by
  let R := root (cogram_psd A)
  have h : R * Rᵀ = A * Aᵀ := by rw [show Rᵀ = R from root_symm _,root_mul]
  obtain ⟨he,hs⟩ := factor (show Dom (R * Rᵀ) (A * Aᵀ) by rw [h]; exact Dom.refl _)
  exact ⟨_,hs.transpose,by rw [ip_flip,transpose_transpose,he]; rfl⟩

lemma right_adjoint (M : Matrix I J ℝ) (B : Matrix J L ℝ) (T : Matrix I L ℝ) :
    ip (M * B) T = ip M (T * Bᵀ) := by
  rw [ip,ip,transpose_mul,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

lemma contract_left {A : Matrix I J ℝ} (M : Matrix J L ℝ) (ha : Small A) :
    nuclear (A*M) ≤ nuclear M := by
  obtain ⟨T,ht,he⟩ := polar (A*M)
  rw [← he,ip_adjoint]
  exact (le_abs_self _).trans (dual M (ha.transpose.comp ht))

lemma contract_right {B : Matrix L N ℝ} (M : Matrix J L ℝ) (hb : Small B) :
    nuclear (M*B) ≤ nuclear M := by
  obtain ⟨T,ht,he⟩ := polar (M*B)
  rw [← he,right_adjoint]
  exact (le_abs_self _).trans (dual M (ht.comp hb.transpose))

theorem contract {A : Matrix I J ℝ} {B : Matrix L N ℝ} (M : Matrix J L ℝ)
    (ha : Small A) (hb : Small B) : nuclear (A * M * B) ≤ nuclear M :=
  (contract_right _ hb).trans (contract_left _ ha)

lemma nonneg (A : Matrix I J ℝ) : 0 ≤ nuclear A :=
  (root_psd (cogram_psd A)).trace_nonneg

lemma triangle (A B : Matrix I J ℝ) : nuclear (A+B) ≤ nuclear A + nuclear B := by
  obtain ⟨T,ht,he⟩ := polar (A+B)
  rw [← he,ip_add]
  exact add_le_add ((le_abs_self _).trans (dual A ht)) ((le_abs_self _).trans (dual B ht))

lemma transpose_le (A : Matrix I J ℝ) : nuclear Aᵀ ≤ nuclear A := by
  obtain ⟨T,ht,he⟩ := polar Aᵀ
  have h := dual A ht.transpose
  rw [ip_flip,transpose_transpose] at h
  rw [← he,ip,transpose_transpose]
  exact (le_abs_self _).trans h

@[simp] lemma transpose_eq (A : Matrix I J ℝ) : nuclear Aᵀ = nuclear A :=
  (transpose_le A).antisymm (by simpa only [transpose_transpose] using transpose_le Aᵀ)

end LogRank.ScaleNuclear
end

-- LogRank.ScaleModel.Operator
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

variable {U V W I J : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype I]
  [Fintype J] {a b c : ℝ}

@[simp] lemma vnorm_zero : vnorm (0 : V → ℝ) = 0 := by simp [vnorm]

lemma vnorm_eq_zero {v : V → ℝ} : vnorm v = 0 ↔ v = 0 := by
  refine ⟨fun h => dot_eq_zero.mp ?_, fun h => h ▸ vnorm_zero⟩
  rw [← vnorm_sq, h, sq, zero_mul]

lemma vnorm_sum {A : Type} (s : Finset A) (f : A → V → ℝ) :
    vnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vnorm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (vnorm_add _ _).trans (add_le_add_right ih _)

lemma vnorm_mean {X : Type} [Fintype X] (μ : Law X) (f : X → V → ℝ) :
    vnorm (mean μ f) ≤ μ.E (fun x => vnorm (f x)) := by
  refine (vnorm_sum _ _).trans ?_
  exact sum_le_sum fun x _ => by rw [vnorm_scale, abs_of_nonneg (μ.nn x)]

lemma vnorm_prod_sub (u u' : U → ℝ) (v v' : V → ℝ) :
    vnorm (prodVec u v - prodVec u' v') ≤
      vnorm (u-u') * vnorm v + vnorm u' * vnorm (v-v') := by
  have he : prodVec u v - prodVec u' v' =
      prodVec (u-u') v + prodVec u' (v-v') := by
    funext i
    simp only [prodVec, Pi.add_apply, Pi.sub_apply]
    ring
  rw [he, ← vnorm_prod, ← vnorm_prod]
  exact vnorm_add _ _

structure Op (A : Matrix V U ℝ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  bound : ScaleTransfer.Bound A a

namespace Op
variable {A B : Matrix V U ℝ} {C : Matrix U W ℝ} {E : Matrix I J ℝ}

lemma apply (h : Op A a) (v : U → ℝ) : vnorm (A *ᵥ v) ≤ a * vnorm v := h.bound v

lemma eval (h : Op A a) {v : U → ℝ} (hv : vnorm v ≤ b) :
    vnorm (A *ᵥ v) ≤ a*b :=
  (h.bound v).trans (mul_le_mul_of_nonneg_left hv h.nn)

lemma mono (h : Op A a) (ha : a ≤ b) : Op A b :=
  ⟨h.nn.trans ha, fun v => (h.bound v).trans (mul_le_mul_of_nonneg_right ha (vnorm_nn _))⟩

lemma zero (U V : Type) [Fintype U] [Fintype V] : Op (0 : Matrix V U ℝ) 0 :=
  ⟨le_rfl, by intro v; simp⟩

lemma one (V : Type) [Fintype V] [DecidableEq V] : Op (1 : Mat V) 1 :=
  ⟨zero_le_one, by intro v; simp⟩

lemma of_small (h : Small A) : Op A 1 :=
  ⟨zero_le_one, fun v => by rw [one_mul]; exact vnorm_small h v⟩

lemma small (h : Op A 1) : Small A := by
  intro v
  have hv := h.bound v
  rw [one_mul] at hv
  rw [← vnorm_sq, ← vnorm_sq]
  exact pow_le_pow_left₀ (vnorm_nn _) hv _

lemma comp (h : Op A a) (g : Op C b) : Op (A * C) (a*b) := by
  refine ⟨mul_nonneg h.nn g.nn, fun v => ?_⟩
  rw [← mulVec_mulVec, mul_assoc]
  exact h.eval (g.apply v)

lemma smul (h : Op A a) (t : ℝ) : Op (t • A) (|t| * a) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nn, fun v => ?_⟩
  rw [smul_mulVec, vnorm_scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.apply v) (abs_nonneg _)

lemma scale (h : Op A a) (ht : 0 ≤ b) : Op (b • A) (b*a) := by
  simpa only [abs_of_nonneg ht] using h.smul b

lemma add (h : Op A a) (g : Op B b) : Op (A+B) (a+b) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [add_mulVec, add_mul]
  exact (vnorm_add _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma sub (h : Op A a) (g : Op B b) : Op (A-B) (a+b) := by
  refine ⟨add_nonneg h.nn g.nn, fun v => ?_⟩
  rw [sub_mulVec, add_mul]
  exact (vnorm_sub _ _).trans (add_le_add (h.apply v) (g.apply v))

lemma sum {T : Type} {s : Finset T} {A : T → Matrix V U ℝ} {r : T → ℝ}
    (h : ∀ i ∈ s, Op (A i) (r i)) : Op (∑ i ∈ s, A i) (∑ i ∈ s, r i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nn, fun v => ?_⟩
  rw [sum_mulVec, Finset.sum_mul]
  exact (vnorm_sum _ _).trans (sum_le_sum fun i hi => (h i hi).apply v)

lemma sum_bound {T : Type} {s : Finset T} {A : T → Matrix V U ℝ}
    (h : ∀ i ∈ s, Op (A i) a) : Op (∑ i ∈ s, A i) (s.card * a) := by
  simpa only [sum_const,nsmul_eq_mul] using Op.sum (r := fun _ => a) h

lemma push {f : U → V} (h : Function.Injective f) : Op (ScaleAlgebra.push f) 1 :=
  of_small (push_small h)

lemma transpose (h : Op A a) : Op Aᵀ a := by
  refine ⟨h.nn, fun v => ?_⟩
  let w := Aᵀ *ᵥ v
  rcases (vnorm_nn w).eq_or_lt with hw|hw
  · exact hw.symm.le.trans (mul_nonneg h.nn (vnorm_nn _))
  apply le_of_mul_le_mul_right _ hw
  change vnorm w * vnorm w ≤ a * vnorm v * vnorm w
  rw [← sq, vnorm_sq]
  calc
    w ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := (mv_dot _ _ _).symm
    _ ≤ vnorm v * (a * vnorm w) := (le_abs_self _).trans
      ((dot_bound _ _).trans (mul_le_mul_of_nonneg_left (h.apply _) (vnorm_nn v)))
    _ = _ := by ring

lemma quad (h : Op A a) (v : U → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ a^2 * (v ⬝ᵥ v) := by
  rw [← vnorm_sq, ← vnorm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nn _) (h.apply v) _

lemma hs_left (h : Op A a) (C : Matrix U W ℝ) : hs2 (A*C) ≤ a^2 * hs2 C := by
  rw [hs2_cols, hs2_cols, Finset.mul_sum]
  exact sum_le_sum fun j _ => h.quad (C.col j)

lemma hs_right (h : Op A a) (C : Matrix W V ℝ) : hs2 (C*A) ≤ a^2 * hs2 C := by
  rw [← hs2_transpose, transpose_mul, ← hs2_transpose C]
  exact h.transpose.hs_left _

lemma hs_bound (h : Op A a) : hs2 A ≤ Fintype.card V * a^2 := by
  have ht := h.hs_right (1 : Mat V)
  simpa [hs2_trace, mul_comm] using ht

lemma kron (h : Op A a) (g : Op E b) : Op (A ⊗ₖ E) (a*b) := by
  refine ⟨mul_nonneg h.nn g.nn, fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (mul_nonneg h.nn g.nn) (vnorm_nn _)), mul_pow, vnorm_sq,
    ← asMat_cost, ← asMat_cost, asMat_mul]
  calc
    _ ≤ b^2 * hs2 (A * asMat v) := g.transpose.hs_right _
    _ ≤ b^2 * (a^2 * hs2 (asMat v)) := mul_le_mul_of_nonneg_left (h.hs_left _) (sq_nonneg _)
    _ = _ := by ring

lemma on_left (h : Op A 1) (g : Op C b) : Op (A * C) b := by
  simpa only [one_mul] using h.comp g

lemma on_right (h : Op A a) (g : Op C 1) : Op (A * C) a := by
  simpa only [mul_one] using h.comp g

lemma inject (v : V → ℝ) (U : Type) [Fintype U] [DecidableEq U] :
    Op (CubeJets.inject v (1 : Mat U)) (vnorm v) := by
  refine ⟨vnorm_nn _, fun u => ?_⟩
  have he : CubeJets.inject v (1 : Mat U) *ᵥ u = prodVec v u := by
    ext i
    simp [mulVec_apply, dotProduct, CubeJets.inject, Matrix.one_apply, prodVec]
  rw [he, vnorm_prod]

end Op
end LogRank.ScaleModel
end

-- LogRank.TangentFock.Index
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

 structure Mono (W : Type) [Fintype W] (n : ℕ) where
  val : W → ℕ
  le : ∑ w, val w ≤ n

namespace Mono
lemma ext {x y : Mono W n} (h : x.val = y.val) : x = y := by cases x; cases y; congr

def deg (x : Mono W n) : ℕ := ∑ w, x.val w

def index (x : Mono W n) (w : W) : Fin (n+1) :=
  ⟨x.val w,Nat.lt_succ_of_le ((single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _)
    (mem_univ w)).trans x.le)⟩

instance : Fintype (Mono W n) :=
  Fintype.ofInjective index fun _ _ h => Mono.ext (funext fun w => congrArg Fin.val (congrFun h w))

def unit (W : Type) [Fintype W] (n : ℕ) : Mono W n := ⟨fun _ => 0, by simp⟩

@[simp] lemma deg_unit : (unit W n).deg = 0 := by simp [deg,unit]

def times (x : Mono W a) (y : Mono W b) : Mono W (a+b) :=
  ⟨fun w => x.val w + y.val w, by rw [sum_add_distrib]; exact Nat.add_le_add x.le y.le⟩

@[simp] lemma deg_times (x : Mono W a) (y : Mono W b) :
    (times x y).deg = x.deg + y.deg := by simp only [deg,times,sum_add_distrib]

def weight (x : Mono W n) : ℝ := √((∏ w, (x.val w).factorial : ℕ):ℝ)

lemma weight_pos (x : Mono W n) : 0 < x.weight := by
  unfold weight
  exact sqrt_pos_of_pos (Nat.cast_pos.mpr (prod_pos (fun _ _ => Nat.factorial_pos _)))

def exponent (x : Mono W n) : W →₀ ℕ := Finsupp.equivFunOnFinite.symm x.val

lemma exp_val (x : Mono W n) (w : W) : x.exponent w = x.val w := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x.val) w

lemma exp_inj : Function.Injective (exponent : Mono W n → W →₀ ℕ) :=
  fun _ _ h => Mono.ext (Finsupp.equivFunOnFinite.symm.injective h)

lemma exp_times (x : Mono W a) (y : Mono W b) :
    (x.times y).exponent = x.exponent + y.exponent := by
  ext w
  rw [Finsupp.add_apply,exp_val,exp_val,exp_val]
  rfl

lemma weight_sq (x : Mono W n) : x.weight^2 = factorial x.exponent := by
  simp only [weight,factorial,exp_val,sq_sqrt (Nat.cast_nonneg _)]

def level (x : Mono W n) : Fin (n+1) := ⟨x.deg,Nat.lt_succ_of_le x.le⟩

lemma word_exists (x : Mono W n) : ∃ z : Fin x.level.val → W, counts z = x.exponent := by
  have he : x.level.val = x.exponent.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [level,deg,exp_val]
  rw [he]
  exact exists_word _

def word (x : Mono W n) := x.word_exists.choose

lemma word_counts (x : Mono W n) : counts x.word = x.exponent := x.word_exists.choose_spec

end Mono

end LogRank.TangentFock
end

-- LogRank.TangentFock.Marks
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

namespace Mono

def keep (U : Type) [Fintype U] (x : Mono W n) : Mono (W ⊕ U) n :=
  ⟨Sum.elim x.val (fun _ => 0), by simpa [Fintype.sum_sum_type] using x.le⟩

def mark (u : U) (x : Mono W n) (h : x.deg < n) : Mono (W ⊕ U) n :=
  ⟨Sum.elim x.val (fun v => if u = v then 1 else 0), by
    simpa [Fintype.sum_sum_type,deg] using h⟩

lemma keep_inj (U : Type) [Fintype U] :
    Function.Injective (keep (W := W) (n := n) U) := by
  intro x y h
  exact Mono.ext (funext fun w => congrArg (fun z => z.val (.inl w)) h)

lemma mark_inj {x y : Mono W n} {u v : U} {hx : x.deg < n} {hy : y.deg < n}
    (h : mark u x hx = mark v y hy) : u = v ∧ x = y := by
  refine ⟨?_,Mono.ext (funext fun w => congrArg (fun z => z.val (.inl w)) h)⟩
  simpa [mark] using congrArg (fun z => z.val (.inr v)) h

lemma mark_ne (x : Mono W n) (u : U) (y : Mono W n) (h : y.deg < n) :
    mark u y h ≠ keep U x := by
  intro he
  have e := congrArg (fun z => z.val (.inr u)) he
  simp [mark,keep] at e

@[simp] lemma deg_keep (U : Type) [Fintype U] (x : Mono W n) :
    (keep U x).deg = x.deg := by simp [deg,keep,Fintype.sum_sum_type]

@[simp] lemma deg_mark (u : U) (x : Mono W n) (h : x.deg < n) :
    (mark u x h).deg = x.deg + 1 := by simp [deg,mark,Fintype.sum_sum_type]

@[simp] lemma weight_keep (U : Type) [Fintype U] (x : Mono W n) :
    (keep U x).weight = x.weight := by simp [weight,keep,Fintype.prod_sum_type]

@[simp] lemma weight_mark (u : U) (x : Mono W n) (h : x.deg < n) :
    (mark u x h).weight = x.weight := by
  have he : ∀ v : U, (if u = v then 1 else 0 : ℕ).factorial = 1 := by
    intro v
    split <;> simp
  simp [weight,mark,Fintype.prod_sum_type,he]

lemma times_keep (U : Type) [Fintype U] (x : Mono W a) (y : Mono W b) :
    (keep U x).times (keep U y) = keep U (x.times y) := by
  apply Mono.ext; funext w
  cases w <;> rfl

lemma times_left (u : U) (x : Mono W a) (y : Mono W b)
    (hx : x.deg < a) (h : (x.times y).deg < a+b) :
    (mark u x hx).times (keep U y) = mark u (x.times y) h := by
  apply Mono.ext; funext w
  cases w <;> rfl

lemma times_right (u : U) (x : Mono W a) (y : Mono W b)
    (hy : y.deg < b) (h : (x.times y).deg < a+b) :
    (keep U x).times (mark u y hy) = mark u (x.times y) h := by
  apply Mono.ext; funext w
  cases w <;> simp [mark,keep,times]

lemma times_ne (u v : U) (x : Mono W a) (y : Mono W b)
    (hx : x.deg < a) (hy : y.deg < b) (z : Mono W (a+b)) :
    (mark u x hx).times (mark v y hy) ≠ keep U z := by
  intro he
  have e := congrArg (fun t => t.val (.inr u)) he
  simp [mark,keep,times] at e

end Mono

end LogRank.TangentFock
end

-- LogRank.TangentFock.Axes
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open Mono

def old (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    Matrix (Mono (W ⊕ U) n) (Mono W n) ℝ := push (keep U)

def put (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    Matrix (Mono (W ⊕ U) n) (U × Mono W n) ℝ :=
  Matrix.of fun z p => if h : p.2.deg < n then (if mark p.1 p.2 h = z then 1 else 0) else 0

def Short (R : Matrix (U × Mono W n) V ℝ) : Prop :=
  ∀ u x v, ¬ x.deg < n → R (u,x) v = 0

lemma old_gram (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    (old W U n)ᵀ * old W U n = 1 := push_gram (keep_inj U)

omit [Fintype I] in
lemma mul_put (T : Matrix I (Mono (W ⊕ U) n) ℝ) (i : I) (u : U) (x : Mono W n) :
    (T * put W U n) i (u,x) = if h : x.deg < n then T i (mark u x h) else 0 := by
  by_cases h : x.deg < n <;> simp [Matrix.mul_apply,put,h]

lemma old_put (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    (old W U n)ᵀ * put W U n = 0 := by
  ext y ⟨u,x⟩
  rw [mul_put]
  split
  · rename_i h
    simp [old,push,(mark_ne y u x h).symm]
  rfl

lemma gram_entry (u v : U) (x y : Mono W n) :
    ((put W U n)ᵀ * put W U n) (u,x) (v,y) =
      if y.deg < n then (1 : Mat (U × Mono W n)) (u,x) (v,y) else 0 := by
  rw [mul_put]
  by_cases hy : y.deg < n
  · rw [dite_eq_left hy,ite_eq_left hy,transpose_apply,Matrix.one_apply]
    by_cases hx : x.deg < n
    · simp only [put,of_apply,dite_eq_left hx]
      have iff : mark u x hx = mark v y hy ↔ (u,x) = (v,y) := by
        constructor
        · exact fun h => Prod.ext (mark_inj h).1 (mark_inj h).2
        · rintro h
          cases h
          rfl
      simp only [iff]
    · have hne : (u,x) ≠ (v,y) := by rintro h; cases h; contradiction
      simp [put,hx,hne]
  simp [hy]

lemma put_gram (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    (put W U n)ᵀ * put W U n =
      diagonal (fun i : U × Mono W n => if i.2.deg < n then (1:ℝ) else 0) := by
  ext ⟨u,x⟩ ⟨v,y⟩
  rw [gram_entry,diagonal_apply,Matrix.one_apply]
  by_cases h : (u,x) = (v,y)
  · cases h
    simp
  simp [h]

lemma put_small (W U : Type) [Fintype W] [Fintype U] (n : ℕ) : Small (put W U n) := by
  intro v
  rw [← quad_gram,put_gram,quad,dotProduct,dotProduct]
  apply sum_le_sum
  intro i _
  simp only [mulVec_diagonal,ite_mul,one_mul,zero_mul,mul_ite,mul_zero]
  split
  · exact le_rfl
  exact mul_self_nonneg _

omit [Fintype V] in
lemma Short.gram {R : Matrix (U × Mono W n) V ℝ} (h : Short R) :
    (put W U n)ᵀ * put W U n * R = R := by
  ext ⟨u,x⟩ v
  rw [put_gram,diagonal_mul]
  by_cases hx : x.deg < n
  · simp [hx]
  simp [hx,h u x v hx]

end LogRank.TangentFock
end

-- LogRank.TangentFock.Cut
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

def cut (d : I → ℕ) (j : ℕ) : Mat I :=
  diagonal (fun i => if d i = j then 1 else 0)

def slice (d : I → ℕ) (j : ℕ) (X : Matrix I V ℝ) := cut d j * X

abbrev grade (j : ℕ) (X : Matrix (Mono W n) V ℝ) := slice Mono.deg j X

abbrev part (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :=
  slice (fun i : U × Mono W n => i.2.deg) j R

lemma cut_small (d : I → ℕ) (j : ℕ) : Small (cut d j) := by
  intro v
  simp only [dotProduct,cut,mulVec_diagonal]
  apply sum_le_sum
  intro i _
  split <;> simp [mul_self_nonneg]

omit [Fintype V] in
lemma slice_entry (d : I → ℕ) (j : ℕ) (X : Matrix I V ℝ) (i : I) (v : V) :
    slice d j X i v = if d i = j then X i v else 0 := by
  simp [slice,cut,ite_mul]

lemma slice_le (d : I → ℕ) (j : ℕ) (X : Matrix I V ℝ) : fnorm (slice d j X) ≤ fnorm X :=
  fnorm_small_left (cut_small _ _) _

omit [Fintype V] in
lemma slice_add (d : I → ℕ) (j : ℕ) (X Y : Matrix I V ℝ) :
    slice d j (X+Y) = slice d j X + slice d j Y := Matrix.mul_add _ _ _

omit [Fintype V] in
lemma slice_smul (d : I → ℕ) (j : ℕ) (a : ℝ) (X : Matrix I V ℝ) :
    slice d j (a • X) = a • slice d j X := Matrix.mul_smul _ _ _

omit [Fintype V] in
lemma slice_all (d : I → ℕ) (hd : ∀ i, d i ≤ n) (X : Matrix I V ℝ) :
    ∑ j : Fin (n+1), slice d j X = X := by
  ext i v
  have h : ∀ j : Fin (n+1), d i = j.val ↔ (⟨d i,Nat.lt_succ_of_le (hd i)⟩ : Fin (n+1)) = j :=
    fun _ => ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
  simp [Matrix.sum_apply,slice_entry,h]

omit [Fintype V] in
lemma grade_all (X : Matrix (Mono W n) V ℝ) :
    ∑ j : Fin (n+1), grade j X = X :=
  slice_all _ (fun x => x.le) _

omit [Fintype V] in
lemma part_all (R : Matrix (U × Mono W n) V ℝ) :
    ∑ j : Fin (n+1), part j R = R :=
  slice_all _ (fun x => x.2.le) _

lemma fnorm_total (Z : I → Matrix J V ℝ) :
    fnorm (∑ i, Z i) ≤ ∑ i, fnorm (Z i) := by
  suffices ∀ S : Finset I, fnorm (∑ i ∈ S, Z i) ≤ ∑ i ∈ S, fnorm (Z i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [fnorm,hs2]
  | @insert a S h ih =>
    rw [sum_insert h,sum_insert h]
    exact (fnorm_add _ _).trans (add_le_add_right ih _)

lemma grade_total (X : Matrix (Mono W n) V ℝ) :
    fnorm X ≤ ∑ j : Fin (n+1), fnorm (grade j X) := by
  simpa only [grade_all] using fnorm_total (fun j : Fin (n+1) => grade j X)

omit [Fintype V] in
lemma top_short (R : Matrix (U × Mono W n) V ℝ) (h : part n R = 0) : Short R := by
  intro u x v hx
  have he : x.deg = n := le_antisymm x.le (not_lt.mp hx)
  have ht := congrArg (fun Z => Z (u,x) v) h
  simpa [part,slice_entry,he] using ht

end LogRank.TangentFock
end

-- LogRank.TangentFock.Project
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

open Mono

omit [Fintype V] in
lemma mul_cut (d : I → ℕ) (j : ℕ) (X : Matrix V I ℝ) (v : V) (i : I) :
    (X * cut d j) v i = X v i * if d i = j then 1 else 0 := by
  rw [cut,Matrix.mul_diagonal]

lemma cut_old (W U : Type) [Fintype W] [Fintype U] (n j : ℕ) :
    cut Mono.deg j * old W U n = old W U n * cut Mono.deg j := by
  ext z x
  rw [old,mul_push_apply,cut,diagonal_apply,cut,Matrix.mul_diagonal]
  by_cases he : keep U x = z
  · subst z
    simp [push]
  simp [push,he,Ne.symm he]

lemma old_cut (W U : Type) [Fintype W] [Fintype U] (n j : ℕ) :
    (old W U n)ᵀ * cut Mono.deg j = cut Mono.deg j * (old W U n)ᵀ := by
  simpa only [transpose_mul,cut,diagonal_transpose] using congrArg Matrix.transpose (cut_old W U n j)

lemma cut_put (W U : Type) [Fintype W] [Fintype U] (n j : ℕ) :
    cut Mono.deg (j+1) * put W U n =
      put W U n * cut (fun i : U × Mono W n => i.2.deg) j := by
  ext z ⟨u,x⟩
  rw [mul_put,mul_cut,cut]
  by_cases hx : x.deg < n
  · rw [dite_eq_left hx,diagonal_apply]
    by_cases he : mark u x hx = z
    · subst z
      simp [put,hx]
    simp [put,hx,he,Ne.symm he]
  simp [put,hx]

lemma cut_put_zero (W U : Type) [Fintype W] [Fintype U] (n : ℕ) :
    cut (Mono.deg (W := W ⊕ U) (n := n)) 0 * put W U n = 0 := by
  ext z ⟨u,x⟩
  rw [mul_put]
  split
  · rename_i hx
    by_cases he : mark u x hx = z
    · subst z
      simp [cut]
    simp [cut,Ne.symm he]
  rfl

omit [Fintype V] in
lemma grade_old (U : Type) [Fintype U] (j : ℕ) (X : Matrix (Mono W n) V ℝ) :
    grade j (old W U n * X) = old W U n * grade j X := by
  rw [grade,grade,slice,slice,← Matrix.mul_assoc,cut_old,Matrix.mul_assoc]

omit [Fintype V] in
lemma grade_put (j : ℕ) (R : Matrix (U × Mono W n) V ℝ) :
    grade (j+1) (put W U n * R) = put W U n * part j R := by
  rw [grade,part,slice,slice,← Matrix.mul_assoc,cut_put,Matrix.mul_assoc]

omit [Fintype V] in
lemma grade_put_zero (R : Matrix (U × Mono W n) V ℝ) :
    grade 0 (put W U n * R) = 0 := by
  rw [grade,slice,← Matrix.mul_assoc,cut_put_zero,Matrix.zero_mul]

lemma old_norm (U : Type) [Fintype U] (X : Matrix (Mono W n) V ℝ) :
    fnorm (old W U n * X) = fnorm X := by rw [fnorm,hs2_left (old_gram _ _ _),fnorm]

omit [Fintype V] in
lemma grade_fresh {T : Matrix (Mono (W ⊕ U) n) V ℝ} (h : (old W U n)ᵀ * T = 0)
    (j : ℕ) : (old W U n)ᵀ * grade j T = 0 := by
  rw [grade,slice,← Matrix.mul_assoc,old_cut,Matrix.mul_assoc,h,Matrix.mul_zero]

end LogRank.TangentFock
end

-- LogRank.TangentFock.Basis
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

lemma word_eq {d e : Fin (n+1)} {x : Fin d.val → W} {y : Fin e.val → W}
    (h : counts x = counts y) : wordVec d x = wordVec e y := by
  apply sub_eq_zero.mp
  rw [← dot_eq_zero,dot_sub_sq]
  simp only [word_gram,h,ite_true]
  ring

def basis (W : Type) [Fintype W] (n : ℕ) : Matrix (Graded W n) (Mono W n) ℝ :=
  Matrix.of fun i x => x.weight⁻¹ * wordVec x.level x.word i

lemma basis_col (x : Mono W n) :
    (basis W n).col x = x.weight⁻¹ • wordVec x.level x.word := rfl

lemma basis_gram (W : Type) [Fintype W] (n : ℕ) :
    (basis W n)ᵀ * basis W n = 1 := by
  ext x y
  rw [gram_dot,basis_col,basis_col,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,word_gram,x.word_counts,y.word_counts,Matrix.one_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl,ite_eq_left rfl,← x.weight_sq]
    have hx := x.weight_pos
    field_simp
  rw [ite_eq_right he,ite_eq_right (fun h : x.exponent = y.exponent => he (Mono.exp_inj h)),mul_zero,mul_zero]

lemma basis_small (W : Type) [Fintype W] (n : ℕ) : Small (basis W n) := by
  intro v
  rw [← quad_gram,basis_gram,quad_one]

omit [Fintype V] in
theorem basis_symmetric (X : Matrix (Mono W n) V ℝ) :
    Symmetric (basis W n * X) := by
  intro d x σ v
  simp only [Matrix.mul_apply,basis,of_apply,word_invariant]

lemma basis_norm (X : Matrix (Mono W n) V ℝ) : fnorm (basis W n * X) = fnorm X := by
  rw [fnorm,hs2_left (basis_gram W n),fnorm]

end LogRank.TangentFock
end

-- LogRank.ScaleNuclear.Basic
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma ip_scale (r : ℝ) (A B : Matrix I J ℝ) :
    ip (r • A) B = r * ip A B := by
  rw [ip,ip,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]

@[simp] lemma scale (r : ℝ) (A : Matrix I J ℝ) :
    nuclear (r • A) = |r| * nuclear A := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T,ht,he⟩ := polar (r • A)
    rw [← he,ip_scale]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (dual A ht) (abs_nonneg _))
  · obtain ⟨T,ht,he⟩ := polar A
    have h := dual (r • A) ht
    rwa [ip_scale,he,abs_mul,abs_of_nonneg (nonneg A)] at h

@[simp] lemma zero : nuclear (0 : Matrix I J ℝ) = 0 := by
  simpa only [zero_smul,abs_zero,zero_mul] using scale 0 (0 : Matrix I J ℝ)

@[simp] lemma neg (A : Matrix I J ℝ) : nuclear (-A) = nuclear A := by
  simpa using scale (-1) A

lemma sub_le (A B : Matrix I J ℝ) : nuclear (A-B) ≤ nuclear A + nuclear B := by
  simpa only [sub_eq_add_neg,neg] using triangle A (-B)

lemma sub_comm (A B : Matrix I J ℝ) : nuclear (A-B) = nuclear (B-A) := by
  rw [← neg,neg_sub]

lemma variation (A B : Matrix I J ℝ) : |nuclear A - nuclear B| ≤ nuclear (A-B) := by
  have h := triangle (A-B) B
  have g := triangle (B-A) A
  rw [sub_add_cancel] at h g
  rw [sub_comm B] at g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma trace_le (M : Mat I) : M.trace ≤ nuclear M :=
  (le_abs_self _).trans (trace_le_nuclear M)

theorem psd_eq {M : Mat I} (h : M.PosSemidef) : nuclear M = M.trace := by
  obtain ⟨T,ht,he⟩ := polar M
  refine le_antisymm ?_ (trace_le _)
  rw [← he,ip_flip]
  exact (le_abs_self _).trans (psd_contract h ht.transpose)

lemma gram_eq (A : Matrix I J ℝ) : nuclear (Aᵀ * A) = hs2 A := by
  rw [psd_eq (gram_psd _),← hs2_tr]

theorem schatten (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) ≤ fnorm A * fnorm B := by
  obtain ⟨T,ht,he⟩ := polar (A*Bᵀ)
  rw [← he,right_adjoint,transpose_transpose]
  exact (le_abs_self _).trans ((ip_bound _ _).trans
    (mul_le_mul_of_nonneg_left (fnorm_small_left ht B) (fnorm_nn _)))

lemma schatten_sq (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) ^ 2 ≤ hs2 A * hs2 B := by
  simpa only [mul_pow,fnorm_sq] using pow_le_pow_left₀ (nonneg _) (schatten A B) 2

lemma schatten' (A : Matrix I L ℝ) (B : Matrix L J ℝ) :
    nuclear (A * B) ≤ fnorm A * fnorm B := by
  simpa only [transpose_transpose,fnorm_tr] using schatten A Bᵀ

lemma product_le {A : Matrix I L ℝ} {C : Matrix N L ℝ}
    (h : Dom (Aᵀ * A) (Cᵀ * C)) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) ≤ nuclear (C * Bᵀ) := by
  obtain ⟨he,ht⟩ := factor (show Dom (Aᵀ * Aᵀᵀ) (Cᵀ * Cᵀᵀ) by
    simpa only [transpose_transpose] using h)
  have h' := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_transpose,transpose_transpose] at h'
  conv_lhs => rw [← h',Matrix.mul_assoc]
  exact contract_left _ ht.transpose

lemma product_eq {A : Matrix I L ℝ} {C : Matrix N L ℝ}
    (h : Aᵀ * A = Cᵀ * C) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) = nuclear (C * Bᵀ) :=
  (product_le (by rw [h]; exact Dom.refl _) B).antisymm
    (product_le (by rw [h]; exact Dom.refl _) B)

lemma flip (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) = nuclear (B * Aᵀ) := by
  rw [← transpose_eq,transpose_mul,transpose_transpose]

theorem product_root (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    nuclear (A * Bᵀ) = nuclear (root (gram_psd A) * root (gram_psd B)) := by
  rw [product_eq (root_gram (gram_psd A)).symm,flip,
    product_eq (root_gram (gram_psd B)).symm,flip,root_symm]

lemma fnorm_root {M : Mat I} (h : M.PosSemidef) :
    fnorm (root h) = √(M.trace) := by
  rw [fnorm,hs2_tr,root_gram]

lemma fnorm_root_gram (A : Matrix I J ℝ) : fnorm (root (gram_psd A)) = fnorm A := by
  rw [fnorm_root,← hs2_tr]
  rfl

end LogRank.ScaleNuclear
end

-- LogRank.SongZhang.MixedSpec
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

def diagInv (σ : ι → ℝ) : Mat ι := diagonal fun i => (σ i)⁻¹

def point (σ : ι → ℝ) (u : X → ι → ℝ) (x : X) (i : ι) : ℝ := σ i * u x i

def difference (σ : ι → ℝ) (u : X → ι → ℝ) (x t : X) (i : ι) : ℝ :=
  (point σ u x i - point σ u t i)/2

def linearList (a : X → ι → ℝ) (c : Matrix ι X ℝ) : Mat ι :=
  Matrix.of fun i j => ∑ t, c i t * a t j

def squareList (a : X → ι → ℝ) (c : Matrix ι X ℝ) (i : ι) : Mat ι :=
  ∑ t, c i t • projector (a t)

def Bad (u : X → ι → ℝ) (σ : ι → ℝ) (V : ℝ) (Q : State ι) (x : X) : Prop :=
  ∃ c : Matrix ι X ℝ,
    let B := linearList (difference σ u x) c
    let A := squareList (difference σ u x) c
    9/10 ≤ B.trace ∧
    (∀ H : Mat ι, (∀ v, (H *ᵥ v) ⬝ᵥ (H *ᵥ v) ≤ v ⬝ᵥ v) → |(H * B).trace| ≤ 2) ∧
    V * hs2 B ≤ 1/10^5 ∧
    (∑ i, ∑ j, (B i j)^2 / σ j) ≤ 1/10^5 ∧
    (Fintype.card ι:ℝ) * (∑ i, (A i * diagInv σ * Q.A * diagInv σ * A i).trace) ≤ 1/10^5

def Side (μ : Law X) (u : X → ι → ℝ) (σ : ι → ℝ) (V : ℝ) : Prop :=
  ∃ Q : State ι, μ.prob (Bad u σ V Q) ≤ 1/4

def Mixed : Prop :=
  ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : Law X) (ν : Law Y) (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ) {V : ℝ},
    0 < Fintype.card ι → 1 ≤ V → (∀ i, 0 < σ i) → (∑ i, (σ i)^2) = 1 →
    White μ u → White ν v → Quadratic μ u V → Quadratic ν v V →
    (∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1) →
    Side μ u σ V ∨ Side ν v σ V

end LogRank.SongZhang
end

-- LogRank.SongBridge.Singular
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy PowersEntropy Gram Finset Matrix Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

structure SVD (M : Matrix X Y ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  U : Matrix X ι ℝ
  V : Matrix Y ι ℝ
  σ : ι → ℝ
  pos : ∀ i, 0 < σ i
  left : Uᵀ * U = 1
  right : Vᵀ * V = 1
  split : M = U * diagonal σ * Vᵀ

lemma diag_cancel {σ : ι → ℝ} (h : ∀ i, 0 < σ i) :
    diagonal σ * diagInv σ = 1 := by
  rw [diagInv,diagonal_mul_diagonal,← diagonal_one]
  exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i).ne')

lemma cancel_diag {σ : ι → ℝ} (h : ∀ i, 0 < σ i) :
    diagInv σ * diagonal σ = 1 := by
  rw [diagInv,diagonal_mul_diagonal,← diagonal_one]
  exact congrArg _ (funext fun i => inv_mul_cancel₀ (h i).ne')

namespace SVD
variable {M : Matrix X Y ℝ} (e : SVD M ι)

lemma first : M * e.V * diagInv e.σ = e.U := by
  conv_lhs => lhs; lhs; rw [e.split]
  rw [Matrix.mul_assoc _ e.Vᵀ,e.right,Matrix.mul_one,Matrix.mul_assoc,
    diag_cancel e.pos,Matrix.mul_one]

lemma second : Mᵀ * e.U * diagInv e.σ = e.V := by
  conv_lhs => lhs; lhs; arg 1; rw [e.split]
  rw [transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ e.Uᵀ,e.left,Matrix.mul_one,
    Matrix.mul_assoc,diag_cancel e.pos,Matrix.mul_one]

include e in
lemma size : Fintype.card ι ≤ M.rank := by
  rw [← Matrix.rank_one (R := ℝ)]
  calc
    _ = (e.Uᵀ * e.U).rank := by rw [e.left]
    _ ≤ e.U.rank := rank_mul_le_right _ _
    _ = (M * e.V * diagInv e.σ).rank := by rw [e.first]
    _ ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

lemma mass : ∑ i, (e.σ i)^2 = hs2 M := by
  conv_rhs => rw [e.split]
  rw [hs2_right (show e.Vᵀ * e.Vᵀᵀ = 1 by rw [transpose_transpose,e.right]),
    hs2_left e.left,hs2_tr,diagonal_transpose,diagonal_mul_diagonal,trace_diagonal]
  simp only [sq]

end SVD

omit [Fintype Y] in
private lemma orth_columns [DecidableEq Y] (A : Matrix X Y ℝ) (f : Y → ℝ)
    (h : Aᵀ * A = diagonal f) (S : Finset Y) :
    let B := Matrix.of fun x (i : S) => A x i.val
    Bᵀ * B = diagonal (fun i : S => f i.val) := by
  intro B
  ext i j
  change (Aᵀ * A) i.val j.val = _
  rw [h]
  simp [diagonal_apply]

private lemma capture [DecidableEq Y] (M : Matrix X Y ℝ) (e : Frame Y)
    (f : Y → ℝ) (hn : ∀ i, 0 ≤ f i)
    (h : (M * e.U)ᵀ * (M * e.U) = diagonal f) :
    let S := univ.filter (fun i => 0 < f i)
    let V := Matrix.of fun y (i : S) => e.U y i.val
    M * V * Vᵀ = M := by
  intro S V
  have hz (i : Y) (hi : i ∉ S) : (M * e.U).col i = 0 := by
    rw [← dot_eq_zero,← gram_dot,h,diagonal_apply_eq]
    exact le_antisymm (le_of_not_gt (fun hp => hi (mem_filter.mpr ⟨mem_univ _,hp⟩))) (hn i)
  have he : M * e.U * e.Uᵀ = M := by rw [Matrix.mul_assoc,e.right,Matrix.mul_one]
  refine Eq.trans ?_ he
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Eq.trans (sum_coe_sort S (fun i => (M*e.U) x i * e.Uᵀ i y)) ?_
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  have ht : (M*e.U) x i = 0 := congrFun (hz i hi) x
  rw [ht,zero_mul]

theorem svd (M : Matrix X Y ℝ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι),
    Nonempty (SVD M ι) := by
  have hg := gram_psd M
  let e := frame hg.isHermitian
  let f := hg.isHermitian.eigenvalues
  have hn (i : Y) : 0 ≤ f i := spectral_nn hg i
  have he : e.op f = Mᵀ * M := spectral _
  have h : (M * e.U)ᵀ * (M * e.U) = diagonal f := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Mᵀ,← he,← Matrix.mul_assoc,
      e.act_op,Matrix.mul_assoc,e.left,Matrix.mul_one]
  let S := univ.filter (fun i => 0 < f i)
  let V := Matrix.of fun y (i : S) => e.U y i.val
  let σ (i : S) := √(f i.val)
  let U := M * V * diagInv σ
  have hp (i : S) : 0 < σ i := sqrt_pos.mpr (mem_filter.mp i.property).2
  have hv : Vᵀ * V = 1 := by
    simpa only [diagonal_one] using orth_columns e.U (fun _ => 1) (by rw [diagonal_one,e.left]) S
  have hm : (M*V)ᵀ * (M*V) = diagonal σ * diagonal σ := by
    rw [diagonal_mul_diagonal]
    have hs : (fun i : S => σ i * σ i) = fun i : S => f i.val := by
      ext i
      exact mul_self_sqrt (hn _)
    rw [hs]
    exact orth_columns (M*e.U) f h S
  have hu : Uᵀ * U = 1 := by
    unfold U
    have hs : (diagInv σ)ᵀ = diagInv σ := diagonal_transpose _
    rw [transpose_mul,hs,Matrix.mul_assoc,← Matrix.mul_assoc (M*V)ᵀ,hm,Matrix.mul_assoc _ (diagonal σ),
      diag_cancel hp,Matrix.mul_one,cancel_diag hp]
  refine ⟨S,inferInstance,inferInstance,⟨⟨U,V,σ,hp,hu,hv,?_⟩⟩⟩
  unfold U
  rw [Matrix.mul_assoc (M*V),cancel_diag hp,Matrix.mul_one]
  exact (capture M e f hn h).symm

end LogRank.SongZhang.Bridge
end

-- LogRank.ScaleNuclear.Singular
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open SongZhang.Bridge Filter Topology
variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma fnorm_continuous : Continuous (fnorm : Matrix I J ℝ → ℝ) := by
  unfold fnorm hs2
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2).sqrt

theorem continuous : Continuous (nuclear : Matrix I J ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro A
  have h : Continuous (fun B => fnorm (B-A) * fnorm (1 : Mat J)) :=
    (fnorm_continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
  have h' : Tendsto (fun B => fnorm (B-A) * fnorm (1 : Mat J)) (𝓝 A) (𝓝 0) := by
    simpa [fnorm,hs2] using h.tendsto A
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => dist_nonneg)
  intro B
  dsimp only
  rw [Real.dist_eq]
  apply (variation _ _).trans
  simpa only [Matrix.mul_one] using schatten' (B-A) (1 : Mat J)

variable [DecidableEq L] {M : Matrix I J ℝ}

theorem svd_eq (e : SVD M L) : nuclear M = ∑ i, e.σ i := by
  have ha : (e.U * diagonal e.σ)ᵀ * (e.U * diagonal e.σ) =
      (diagonal e.σ)ᵀ * diagonal e.σ := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc e.Uᵀ,e.left,Matrix.one_mul]
  have hb : e.Vᵀ * e.V = (1 : Mat L)ᵀ * (1 : Mat L) := by
    rw [e.right,transpose_one,Matrix.one_mul]
  have hp := posSemidef_diagonal_iff.mpr (fun i => (e.pos i).le)
  conv_lhs => rw [e.split]
  rw [product_eq ha,flip,product_eq hb,Matrix.one_mul,transpose_eq,
    psd_eq hp,trace_diagonal]

theorem frob_bound (M : Matrix I J ℝ) :
    hs2 M ≤ nuclear M ^ 2 ∧ nuclear M ^ 2 ≤ M.rank * hs2 M := by
  obtain ⟨L,_,_,⟨e⟩⟩ := svd M
  rw [svd_eq e]
  constructor
  · rw [← e.mass]
    exact sum_sq_le_sq_sum_of_nonneg fun i _ => (e.pos i).le
  · have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : L => (1:ℝ)) e.σ
    simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,e.mass] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.size) (hs2_nn _))

end LogRank.ScaleNuclear
end

-- LogRank.ScaleNuclear.Procrustes
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

lemma hs2_sub (A B : Matrix I J ℝ) :
    hs2 (A-B) = hs2 A + hs2 B - 2 * ip A B := by
  rw [← ip_self,ip_sub,ip_sub_right,ip_sub_right,ip_self,ip_self,ip_comm B A]
  ring

lemma align_bound {A : Matrix I L ℝ} {B : Matrix J L ℝ} {T : Matrix I J ℝ}
    (ht : Small T) (he : ip (A*Bᵀ) T = nuclear (A*Bᵀ)) :
    hs2 (A-T*B) ≤ hs2 A + hs2 B - 2 * nuclear (A*Bᵀ) := by
  rw [← he,right_adjoint,transpose_transpose,hs2_sub]
  gcongr
  exact ht.hs_left B

theorem procrustes (A : Matrix I L ℝ) (B : Matrix J L ℝ) {η : ℝ}
    (hη : 0 ≤ η) (h : hs2 A + hs2 B - 2 * nuclear (A * Bᵀ) ≤ η^2) :
    nuclear (Aᵀ * A - Bᵀ * B) ≤ (2 * fnorm B + η) * η := by
  obtain ⟨T,ht,he⟩ := polar (A * Bᵀ)
  have h₁ := (fnorm_iff hη).mpr ((align_bound ht he).trans h)
  have h₂ : fnorm (B-Tᵀ*A) ≤ η := by
    have h' : ip (B*Aᵀ) Tᵀ = nuclear (B*Aᵀ) := by
      rw [flip,← he,ip_flip,ip,transpose_mul,transpose_transpose,transpose_transpose]
    apply (fnorm_iff hη).mpr
    apply (align_bound ht.transpose h').trans
    rwa [add_comm,flip]
  have h₃ : fnorm A ≤ fnorm B + η := by
    have g := fnorm_add (A-T*B) (T*B)
    rw [sub_add_cancel] at g
    rw [add_comm]
    exact g.trans (add_le_add h₁ (fnorm_small_left ht B))
  have h₄ : Aᵀ * A - Bᵀ * B =
      Aᵀ * (A-T*B) - (B-Tᵀ*A)ᵀ * B := by
    rw [Matrix.mul_sub,transpose_sub,transpose_mul,transpose_transpose,
      Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [h₄]
  apply (sub_le _ _).trans
  apply (add_le_add (schatten' _ _) (schatten' _ _)).trans
  rw [fnorm_tr,fnorm_tr]
  calc
    _ ≤ (fnorm B + η) * η + η * fnorm B := add_le_add
      (mul_le_mul h₃ h₁ (fnorm_nn _) (add_nonneg (fnorm_nn _) hη))
      (mul_le_mul_of_nonneg_right h₂ (fnorm_nn _))
    _ = _ := by ring

lemma tangent (A : Matrix I L ℝ) (B : Matrix J L ℝ) :
    2 * nuclear (A * Bᵀ) ≤ hs2 A + hs2 B := by
  nlinarith only [sq_nonneg (fnorm A - fnorm B),fnorm_sq A,fnorm_sq B,schatten A B]

end LogRank.ScaleNuclear
end

-- LogRank.ScaleNuclear.Root
noncomputable section
namespace LogRank.ScaleNuclear
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {I J L N : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype N]

def sgn (a : ℝ) := if a < 0 then (-1:ℝ) else 1

lemma sgn_mul (a : ℝ) : sgn a * a = |a| := by
  unfold sgn
  split
  · rw [neg_one_mul,abs_of_neg ‹_›]
  · rw [one_mul,abs_of_nonneg (le_of_not_gt ‹_›)]

lemma sgn_small [DecidableEq I] (e : Frame I) (f : I → ℝ) :
    Small (e.op fun i => sgn (f i)) := by
  have he : (fun i => sgn (f i) * sgn (f i)) = fun _ => (1:ℝ) := by
    ext i
    unfold sgn
    split <;> norm_num
  intro v
  rw [← quad_gram,e.op_symm,e.op_mul,he,e.op_one,quad,one_mulVec]

lemma ps_test {U V : Mat I} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    hs2 (U - V) ≤ nuclear (U * U - V * V) := by
  have hd : (U-V).IsHermitian := hu.isHermitian.sub hv.isHermitian
  let e := frame hd
  let f := hd.eigenvalues
  have he : e.op f = U-V := spectral hd
  let T := e.op fun i => sgn (f i)
  let R := e.op fun i => |f i|
  have h₁ : T * (U-V) = R := by
    rw [← he]
    simp only [T,e.op_mul,sgn_mul,R]
  have h₂ : (U-V) * T = R := by
    rw [← he]
    unfold T R
    rw [e.op_mul]
    exact congrArg _ (funext fun i => (mul_comm _ _).trans (sgn_mul _))
  have hcross : ip (U*U-V*V) T = ((U+V) * R).trace := by
    have h : U*U-V*V = (U-V) * U + V * (U-V) := by
      rw [Matrix.sub_mul,Matrix.mul_sub]
      abel
    rw [ip_flip,show Tᵀ = T from e.op_symm _,h,Matrix.add_mul,trace_add,
      trace_mul_cycle,h₁,trace_mul_comm R,Matrix.mul_assoc,h₂,← trace_add,← Matrix.add_mul]
  refine le_trans ?_ ((le_abs_self _).trans (dual _ (sgn_small e f)))
  rw [hcross,hs2_tr,← he,e.op_symm,e.op_mul,e.op_trace,e.trace_op]
  refine sum_le_sum fun i _ => ?_
  have h : |f i| ≤ quad (U+V) (e.U.col i) := by
    rw [← e.op_basis f i,he,quad_sub,quad_plus]
    have := quad_nonneg hu (e.U.col i)
    have := quad_nonneg hv (e.U.col i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← abs_mul_abs_self (f i)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem powers_stormer {A B : Mat I} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    hs2 (root ha - root hb) ≤ nuclear (A - B) := by
  simpa only [root_mul] using ps_test (root_psd ha) (root_psd hb)

lemma diff_mul (A C : Matrix I L ℝ) (B D : Matrix L J ℝ) :
    |nuclear (A * B) - nuclear (C * D)| ≤
      fnorm (A-C) * fnorm B + fnorm C * fnorm (B-D) := by
  apply (variation _ _).trans
  rw [show A * B - C * D = (A-C) * B + C * (B-D) by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  exact (triangle _ _).trans (add_le_add (schatten' _ _) (schatten' _ _))

variable {P : Type} [Fintype P]

theorem pairing {A : Matrix I L ℝ} {B : Matrix J L ℝ}
    {C : Matrix N L ℝ} {D : Matrix P L ℝ} {γ : ℝ}
    (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (ha : hs2 A ≤ 1) (hb : hs2 B ≤ 1)
    (hc : nuclear (Aᵀ * A - Cᵀ * C) ≤ γ^2)
    (hd : nuclear (Bᵀ * B - Dᵀ * D) ≤ γ^2) :
    |nuclear (A * Bᵀ) - nuclear (C * Dᵀ)| ≤ 3 * γ := by
  have h₁ := (fnorm_iff hg).mpr ((powers_stormer (gram_psd A) (gram_psd C)).trans hc)
  have h₂ := (fnorm_iff hg).mpr ((powers_stormer (gram_psd B) (gram_psd D)).trans hd)
  have h₃ : fnorm (root (gram_psd B)) ≤ 1 := by
    rw [fnorm_root_gram,fnorm_iff zero_le_one,one_pow]
    exact hb
  have h₄ : fnorm (root (gram_psd C)) ≤ 2 := by
    have h := fnorm_sub (root (gram_psd A)) (root (gram_psd A) - root (gram_psd C))
    rw [sub_sub_cancel,fnorm_root_gram C,fnorm_root_gram A] at h
    rw [fnorm_root_gram]
    have t : fnorm A ≤ 1 := by rwa [fnorm_iff zero_le_one,one_pow]
    linarith
  rw [product_root,product_root C D]
  refine (diff_mul _ _ _ _).trans ?_
  calc
    _ ≤ γ * 1 + 2 * γ :=
      (add_le_add (mul_le_mul h₁ h₃ (fnorm_nn _) hg))
        (mul_le_mul h₄ h₂ (fnorm_nn _) (by norm_num))
    _ = _ := by ring

end LogRank.ScaleNuclear
end

-- LogRank.SongZhang.RegularSpec
noncomputable section
namespace LogRank.SongZhang
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

def Regularization : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ n₀ : ℕ,
  ∀ {X α : Type} [Fintype X] [Fintype α] [DecidableEq α]
    (p : Law X) (a : X → α → ℝ) {n : ℕ} {V : ℝ},
    n₀ ≤ n → Fintype.card α ≤ n + 1 → 0 < Fintype.card α →
    (∀ x i, a x i = -1 ∨ a x i = 1) → 1 ≤ V → V ≤ n →
    ∃ μ : Law X, (∀ x, μ x ≤ exp (C * (n:ℝ) / V * log (2*(n:ℝ))) * p x) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (u : X → ι → ℝ),
      (∀ i, ∃ w : α → ℝ, ∀ x, 0 < μ x → u x i = a x ⬝ᵥ w) →
      White μ u → Quadratic μ u (4*V)

end LogRank.SongZhang
end

-- LogRank.SongZhang.RectangleSpec
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

def Rectangles : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
  ∀ {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
    (μ : Law X) (ν : Law Y) (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ),
    let k := 1000*(n:ℝ)^(1/3:ℝ)
    0 < Fintype.card ι → Fintype.card ι ≤ n →
    (∀ i, 0 < σ i) → (∑ i, (σ i)^2) = 1 →
    White μ u → White ν v → Quadratic μ u (4*((n:ℝ)/k)) →
    Quadratic ν v (4*((n:ℝ)/k)) →
    (∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1) →
    ∃ (A : X → Prop) (B : Y → Prop) (s : ℝ),
      (∀ x y, A x → B y → point σ u x ⬝ᵥ v y = s) ∧
      exp (-(C * (n:ℝ)^(1/3:ℝ) * log (2*(n:ℝ))^7)) ≤ μ.prob A * ν.prob B

end LogRank.SongZhang.Gram
end

-- LogRank.Fractional.Linear
noncomputable section
namespace LogRank.Fractional
open Finset Matrix
open scoped Classical

variable {X Y K : Type*} [Field K] (M : Matrix X Y K)

def rankOn (A : Finset X) (B : Finset Y) : ℕ :=
  (M.submatrix (fun x : A => x.val) (fun y : B => y.val)).rank

lemma rankOn_univ [Fintype X] [Fintype Y] : rankOn M univ univ = M.rank :=
  M.rank_submatrix (Equiv.subtypeUnivEquiv (mem_univ : ∀ x : X, x ∈ univ))
    (Equiv.subtypeUnivEquiv (mem_univ : ∀ y : Y, y ∈ univ))

lemma rankOn_transpose (A : Finset X) (B : Finset Y) : rankOn Mᵀ B A = rankOn M A B := by
  unfold rankOn
  rw [← transpose_submatrix, rank_transpose]

lemma rankOn_le_card (A : Finset X) (B : Finset Y) : rankOn M A B ≤ A.card :=
  (rank_le_card_height _).trans_eq (Fintype.card_coe _)

def Spans (A : Finset X) (B : Finset Y) (S : Finset X) : Prop :=
  ∀ x ∈ A, ∃ c : X → K, ∀ y ∈ B, M x y = ∑ i ∈ S, c i * M i y

lemma basis_exists (A : Finset X) (B : Finset Y) :
    ∃ S ⊆ A, S.card = rankOn M A B ∧ Spans M A B S := by
  let N := M.submatrix (fun x : A => x.val) (fun y : B => y.val)
  obtain ⟨ι,b,hb,hspan,hli⟩ := exists_linearIndependent' K N.row
  let : Fintype ι := Fintype.ofInjective b hb
  let a (i : ι) : X := b i
  have ha : Function.Injective a := Subtype.val_injective.comp hb
  refine ⟨univ.image a,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (b i).property
  · rw [card_image_of_injective _ ha,card_univ]
    change Fintype.card ι = N.rank
    rw [rank_eq_finrank_span_row,← hspan]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli
  intro x hx
  have hx' : N.row ⟨x,hx⟩ ∈ Submodule.span K (Set.range (N.row ∘ b)) := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx'
  refine ⟨Function.extend a d 0,fun y hy => ?_⟩
  rw [sum_image ha.injOn]
  simp only [ha.extend_apply]
  simpa only [N, a, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    row_apply, submatrix_apply] using (congrFun hd ⟨y,hy⟩).symm

variable {M} {A S : Finset X} {B : Finset Y}

lemma Spans.rank_le (h : Spans M A B S) : rankOn M A B ≤ rankOn M S B := by
  choose c hc using h
  let U : Matrix A S K := Matrix.of fun x i => c x.val x.property i.val
  let V := M.submatrix (fun i : S => i.val) (fun y : B => y.val)
  have he : M.submatrix (fun x : A => x.val) (fun y : B => y.val) = U * V := by
    ext x y
    rw [Matrix.mul_apply, submatrix_apply, hc _ x.property _ y.property]
    exact (sum_coe_sort S (fun i => c x.val x.property i * M i y.val)).symm
  unfold rankOn
  rw [he]
  exact rank_mul_le_right _ _

lemma Spans.le_card (h : Spans M A B S) : rankOn M A B ≤ S.card :=
  h.rank_le.trans (rankOn_le_card _ _ _)

lemma Spans.extend {B' : Finset Y} {S' : Finset X} (h : Spans M A B S)
    (hb : B' ⊆ B) (hs : S ⊆ S') : Spans M A B' S' := by
  intro x hx
  obtain ⟨c,hc⟩ := h x hx
  refine ⟨fun i => if i ∈ S then c i else 0,fun y hy => ?_⟩
  rw [hc _ (hb hy)]
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr hs]

variable (M)

lemma rankOn_cover {ι : Type*} (J : Finset ι) (U : ι → Finset X) (V : ι → Finset Y)
    (ha : A ⊆ J.biUnion U) (hb : ∀ j ∈ J, B ⊆ V j) :
    rankOn M A B ≤ ∑ j ∈ J, rankOn M (U j) (V j) := by
  choose W _ hw hs using fun j => basis_exists M (U j) (V j)
  have h : Spans M A B (J.biUnion W) := by
    intro x hx
    obtain ⟨j,hj,hx'⟩ := mem_biUnion.mp (ha hx)
    exact ((hs j).extend (hb j hj) (fun _ hi => mem_biUnion.mpr ⟨j,hj,hi⟩)) x hx'
  exact h.le_card.trans (card_biUnion_le.trans_eq (sum_congr rfl fun j _ => hw j))

lemma rankOn_union (A₁ A₂ : Finset X) (B : Finset Y) :
    rankOn M (A₁ ∪ A₂) B ≤ rankOn M A₁ B + rankOn M A₂ B := by
  obtain ⟨S₁,_,h₁,hs₁⟩ := basis_exists M A₁ B
  obtain ⟨S₂,_,h₂,hs₂⟩ := basis_exists M A₂ B
  have h : Spans M (A₁ ∪ A₂) B (S₁ ∪ S₂) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (hs₁.extend Subset.rfl subset_union_left) x h
    · exact (hs₂.extend Subset.rfl subset_union_right) x h
  exact h.le_card.trans ((card_union_le _ _).trans_eq (congrArg₂ (·+·) h₁ h₂))

lemma expand_column {T : Finset Y} {x : X} {y : Y} {c : X → K}
    (h : Spans Mᵀ B A T) (hx : x ∈ A) (hy : y ∈ B) (hs : S ⊆ A)
    (hc : ∀ z ∈ T, M x z = ∑ i ∈ S, c i * M i z) :
    M x y = ∑ i ∈ S, c i * M i y := by
  obtain ⟨d,hd⟩ := h y hy
  simp only [transpose_apply] at hd
  rw [hd x hx]
  calc
    _ = ∑ z ∈ T, ∑ i ∈ S, c i * (d z * M i z) := by
      refine sum_congr rfl fun z hz => ?_
      rw [hc z hz,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum,hd i (hs hi)]

end LogRank.Fractional
end
