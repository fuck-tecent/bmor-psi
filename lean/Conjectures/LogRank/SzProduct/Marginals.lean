import Conjectures.LogRank.SzProduct.Variance
import Conjectures.LogRank.SzProduct.Sign

/- Support restriction and regularization of either marginal. -/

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

lemma represent (H : Submodule ℝ (I → ℝ)) (a : I → ℝ) :
    ∃ w ∈ H, ∀ x ∈ H, w ⬝ᵥ x = a ⬝ᵥ x := by
  let f : H →ₗ[ℝ] Module.Dual ℝ H :=
    H.subtype.dualMap.comp ((dotProductEquiv ℝ I).toLinearMap.comp H.subtype)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply dotProduct_self_eq_zero.mp
    exact DFunLike.congr_fun hx x
  have ht : f.range = ⊤ := Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj hf).trans Subspace.dual_finrank_eq.symm)
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp ht (H.subtype.dualMap (dotProductEquiv ℝ I a))
  exact ⟨w.val,w.property,fun x hx => DFunLike.congr_fun hw ⟨x,hx⟩⟩

variable {m l r : ℕ}

lemma columns (S : Matrix (Fin m) (Fin l) ℝ) (hs : ∀ i j, S i j ^ 2 = 1) :
    ∃ (x : Fin m → Fin S.rank → ℝ), (∀ i j, x i j ^ 2 = 1) ∧
      Submodule.span ℝ (Set.range x) = ⊤ ∧
      ∀ j, ∃ a, ∀ i, a ⬝ᵥ x i = S i j := by
  rw [rank_eq_finrank_span_cols]
  obtain ⟨g,hg,hsp,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range S.col)
  let M := (Matrix.of g)ᵀ
  refine ⟨M.row,?_,?_,?_⟩
  · intro i j
    obtain ⟨k,hk⟩ := hg j
    change g j i ^ 2 = 1
    rw [← hk]
    exact hs _ _
  · apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,Module.finrank_pi]
    exact finrank_span_eq_card hi
  · intro j
    have h : S.col j ∈ M.mulVecLin.range := by
      rw [range_mulVecLin,show M.col = g from rfl,hsp]
      exact Submodule.subset_span ⟨j,rfl⟩
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun i => (dotProduct_comm _ _).trans (congrFun ha i)⟩

lemma lift_column {S : Matrix (Fin m) (Fin l) ℝ} {x : Fin m → I → ℝ}
    (hc : ∀ j, ∃ a, ∀ i, a ⬝ᵥ x i = S i j)
    (hr : 0 < R.det) (f : Fin r → Fin m)
    {v : Fin r → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range (S.submatrix f id).col)) :
    ∃ w, ∀ i, w ⬝ᵥ coords R x (f i) = v i := by
  induction hv using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨a,ha⟩ := hc j
    refine ⟨a ᵥ* R⁻¹,fun i => ?_⟩
    rw [coords,← dotProduct_mulVec,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hr.ne'),
      one_mulVec,ha]
    rfl
  | zero => exact ⟨0,fun i => zero_dotProduct _⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨w,hw⟩ := hb
    exact ⟨u+w,fun i => by rw [add_dotProduct, hu, hw]; rfl⟩
  | smul t a _ ha =>
    obtain ⟨u,hu⟩ := ha
    exact ⟨t • u, fun i => by rw [smul_dotProduct,hu]; rfl⟩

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

variable {m l r d : ℕ}

structure Support (p : X → ℝ) (f : Fin r → X) : Prop where
  pos : ∀ i, 0 < p (f i)
  inj : Function.Injective f
  sur : ∀ i, 0 < p i → ∃ j, f j = i

lemma support (p : X → ℝ) : ∃ (r : ℕ) (f : Fin r → X), Support p f := by
  let T := {x // 0 < p x}
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T,fun i => (e i).val, fun i => (e i).property,
    fun a b h => e.injective (Subtype.ext h),fun i hi => ?_⟩
  exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

lemma Support.sum {f : Fin r → X} (h : Support p f) (hp : Law p)
    (g : X → ℝ) : ∑ x, p x * g x = ∑ i, p (f i) * g (f i) := by
  symm
  rw [← sum_subset (s₁ := univ.image f) (s₂ := univ) (subset_univ _)
    (f := fun i => p i * g i) (by
      intro i _ hi
      have h0 : p i = 0 := (hp.1 _).antisymm' (le_of_not_gt fun hh => by
        obtain ⟨j,rfl⟩ := h.sur i hh
        exact hi (mem_image_of_mem _ (mem_univ _)))
      rw [h0,zero_mul])]
  rw [sum_image h.inj.injOn]

lemma Support.full {f : Fin r → X} (h : Support p f) (hp : Law p) :
    Full (p ∘ f) := by
  refine ⟨h.pos,?_⟩
  simpa [hp.2,Function.comp_def] using (h.sum hp (fun _ => 1)).symm

lemma system_of_span {p : Fin m → ℝ} {f : Fin r → Fin m}
    {S : Matrix (Fin m) (Fin l) ℝ} {x : Fin m → I → ℝ}
    (hc : ∀ j, ∃ a, ∀ i, a ⬝ᵥ x i = S i j)
    (h : Valid x R p) (hf : Support p f) {u : Fin r → Fin d → ℝ} (hu : Ortho (p ∘ f) u)
    (hs : ∀ i, (fun x => u x i) ∈ Submodule.span ℝ (Set.range (S.submatrix f id).col)) :
    ∃ W : Matrix (Fin d) I ℝ, CoordinateFamily p (coords R x) W ∧
      ∀ i, W *ᵥ coords R x (f i) = u i := by
  let H := Submodule.span ℝ (coords R x '' {i | 0 < p i})
  have hx (j : Fin d) : ∃ w ∈ H, ∀ i, w ⬝ᵥ coords R x (f i) = u i j := by
    obtain ⟨a,ha⟩ := lift_column hc h.1 f (hs j)
    obtain ⟨w,hw,he⟩ := represent H a
    exact ⟨w,hw,fun i => (he _ (Submodule.subset_span ⟨_,hf.pos i,rfl⟩)).trans (ha i)⟩
  choose v hv he using hx
  let W : Matrix (Fin d) I ℝ := Matrix.of v
  have heq (i) : W *ᵥ coords R x (f i) = u i := funext fun j => he j i
  refine ⟨W,⟨hv,?_⟩,heq⟩
  intro j k
  simp_rw [mul_assoc]
  rw [hf.sum h.2.1]
  simp only [heq,← mul_assoc]
  exact (hu j k).trans (by split_ifs <;> rfl)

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

lemma likelihood_bound (hn : 256 ≤ n) {k : ℝ} (hk : 0 < k)
    (hd : (Fintype.card I:ℝ) ≤ n+1)
    (hb : Full b) (hp : Law p) (ho : Opt n (n/k) b z p)
    (he : n/k * KL p b ≤ 128*n*Real.log n + 1/4)
    (i : X) (hi : 0 < p i) :
    p i ≤ Real.exp (140*k*Real.log (2*n)) * b i := by
  have hn' : 0 < n := by linarith
  have hv := div_pos hn' hk
  have h := ho.likelihood hn' hv hb hp _ hi
  have hl : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le hn').mpr (by linarith [Real.exp_one_lt_d9])
  have hl' : Real.log n ≤ Real.log (2*n) := Real.log_le_log hn' (by linarith)
  rw [← div_le_iff₀ (hb.1 i),← Real.log_le_iff_le_exp (div_pos hi (hb.1 i))]
  apply le_of_mul_le_mul_left _ hv
  rw [show n/k * (140*k*Real.log (2*n)) = 140*n*Real.log (2*n) by field_simp]
  linarith only [hn,h,he,hd,mul_le_mul_of_nonneg_left hl hn'.le,
    mul_le_mul_of_nonneg_left hl' hn'.le]

theorem prepared (hn : 256 ≤ n) {k : ℝ} (hk : 1 ≤ k) (hk' : k ≤ n) :
    Prepare n k (140*k*Real.log (2*n)) := by
  intro m l S hs hd b hb
  have hk0 : 0 < k := by linarith
  have hv : 1 ≤ n/k := (one_le_div hk0).mpr hk'
  have hv' : n/k ≤ n := div_le_self (by linarith) hk
  have hd' : (Fintype.card (Fin S.rank) : ℝ) ≤ n+1 := by simpa using hd
  obtain ⟨x,hx,hsp,hc⟩ := columns S hs
  obtain ⟨R,p,h,ho,ht,he⟩ := prepare hn hd' hx hsp hb hv hv'
  obtain ⟨r,g,hg⟩ := support p
  refine ⟨r,g,p ∘ g,hg.inj,fun i => likelihood_bound hn hk0 hd' hb h.2.1 ho he _ (hg.pos i),
    hg.full h.2.1,?_⟩
  intro d u hu hs'
  obtain ⟨W,hw,hwu⟩ := system_of_span hc h hg hu hs'
  constructor
  · intro i
    rw [← hwu]
    exact hw.pointwise (by linarith) ht (h.2.2.small _ (hg.pos i))
  · intro B
    have hh := hw.var (by linarith) (by linarith) h.2.1 hb ho ht B
    rw [hg.sum h.2.1,← mul_div_assoc] at hh
    simpa only [Function.comp_apply,Tensor.E,hwu] using hh

end
end SZC.Reg
