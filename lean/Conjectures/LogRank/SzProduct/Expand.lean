import Conjectures.LogRank.SzProduct.Base

/- Directional rescaling while preserving a spanning set of bounded integer images. -/

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

omit [Fintype X] in
lemma augment (z : X → I → ℝ) (E : Set X) (e : I → ℝ) (s : Finset X) :
    ∃ w : I → ℝ, (∀ a ∈ Submodule.span ℝ (z '' E), w ⬝ᵥ a = e ⬝ᵥ a) ∧
      Submodule.span ℝ (z '' (E ∪ (s : Set X))) ≤
        Submodule.span ℝ (z '' (E ∪ {x | x ∈ s ∧ w ⬝ᵥ z x = 0})) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e,fun _ _ => rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w,hw,hs⟩ := ih
    let U := Submodule.span ℝ (z '' (E ∪ (s : Set X)))
    obtain ⟨v,hv,hi⟩ : ∃ v : I → ℝ, (∀ a ∈ U, v ⬝ᵥ a = w ⬝ᵥ a) ∧
        (z i ∈ U ∨ v ⬝ᵥ z i = 0) := by
      by_cases h : z i ∈ U
      · exact ⟨w,fun _ _ => rfl,Or.inl h⟩
      obtain ⟨g,hg,hk⟩ := Submodule.exists_le_ker_of_notMem h
      obtain ⟨f,rfl⟩ := (dotProductEquiv ℝ I).surjective g
      change f ⬝ᵥ z i ≠ 0 at hg
      refine ⟨w - (w ⬝ᵥ z i / (f ⬝ᵥ z i)) • f,?_,Or.inr ?_⟩
      · intro a ha
        have hz : f ⬝ᵥ a = 0 := hk ha
        rw [sub_dotProduct,smul_dotProduct,hz,smul_zero,sub_zero]
      · rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hg,sub_self]
    have hu : U ≤ Submodule.span ℝ (z '' (E ∪ {x | x ∈ insert i s ∧ v ⬝ᵥ z x = 0})) := by
      refine hs.trans (Submodule.span_mono (Set.image_mono (Set.union_subset_union_right _ ?_)))
      rintro x ⟨hx,he⟩
      exact ⟨mem_insert_of_mem hx,(hv _ (Submodule.subset_span
        ⟨x,Or.inr hx,rfl⟩)).trans he⟩
    refine ⟨v,fun a ha => (hv a (Submodule.span_mono (Set.image_mono
      Set.subset_union_left) ha)).trans (hw _ ha),Submodule.span_le.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with h|h
    · exact hu (Submodule.subset_span ⟨x,Or.inl h,rfl⟩)
    rcases mem_insert.mp h with rfl|h
    · rcases hi with h|h
      · exact hu h
      · exact Submodule.subset_span ⟨_,Or.inr ⟨mem_insert_self _ _,h⟩,rfl⟩
    · exact hu (Submodule.subset_span ⟨x,Or.inr h,rfl⟩)

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def scale (n : ℝ) := 1 - 1/(16*n)

def stretch (n : ℝ) (e w : I → ℝ) :=
  scale n • (1 : Matrix I I ℝ) + (3:ℝ) • vecMulVec e w

variable {n : ℝ} {e w : I → ℝ}

lemma scale_bound (hn : 1 ≤ n) : 3/4 ≤ scale n ∧ scale n ≤ 1 := by
  unfold scale
  have h : 1/(16*n) ≤ 1/4 := by gcongr; linarith
  exact ⟨by linarith, sub_le_self _ (div_nonneg zero_le_one (by linarith))⟩

lemma det_stretch (hn : 1 ≤ n) (h : w ⬝ᵥ e = 1) :
    (stretch n e w).det = scale n ^ Fintype.card I * (1 + 3 / scale n) := by
  have hc : 0 < scale n := lt_of_lt_of_le (by norm_num) (scale_bound hn).1
  have he : stretch n e w = scale n •
      (1 + replicateCol Unit ((3 / scale n) • e) * replicateRow Unit w) := by
    have h1 : replicateCol Unit ((3 / scale n) • e) * replicateRow Unit w =
        vecMulVec ((3 / scale n) • e) w := by
      ext i j
      simp [Matrix.mul_apply,vecMulVec]
    rw [h1,smul_add,smul_vecMulVec,smul_smul,mul_div_cancel₀ _ hc.ne']
    rfl
  rw [he,det_smul,det_one_add_replicateCol_mul_replicateRow,dotProduct_smul,
    h,smul_eq_mul,mul_one]

lemma stretch_lower (hn : 1 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    (h : w ⬝ᵥ e = 1) : 3 ≤ (stretch n e w).det := by
  have hn' : 0 < n := by linarith
  obtain ⟨hc,hc'⟩ := scale_bound hn
  have q : 1 / (16*n) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hp : 7/8 ≤ scale n ^ Fintype.card I := by
    unfold scale
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(1 / (16*n))) _)
    field_simp
    linarith
  rw [det_stretch hn h]
  have h3 : 3 ≤ 3/scale n := by rw [le_div_iff₀ (by linarith)]; linarith
  exact le_trans (by norm_num : (3:ℝ) ≤ 7/8 * 4)
    (mul_le_mul hp (by linarith) (by norm_num) (by linarith))

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

variable {n : ℝ} {e w a : I → ℝ}

omit [DecidableEq I] in
lemma cs (e a : I → ℝ) : (e ⬝ᵥ a)^2 ≤ (e ⬝ᵥ e)*(a ⬝ᵥ a) := by
  simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ e a

omit [DecidableEq I] in
lemma nn (a : I → ℝ) : 0 ≤ a ⬝ᵥ a := sum_nonneg fun _ _ => mul_self_nonneg _

lemma stretch_apply (n : ℝ) (e w a : I → ℝ) :
    stretch n e w *ᵥ a = scale n • a + (3 * (w ⬝ᵥ a)) • e := by
  rw [stretch,add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  ext i
  simp [mul_assoc]

lemma stretch_sq (he : e ⬝ᵥ e = 1) (h : w ⬝ᵥ a = e ⬝ᵥ a) (n : ℝ) :
    (stretch n e w *ᵥ a) ⬝ᵥ (stretch n e w *ᵥ a) =
      scale n ^ 2 * (a ⬝ᵥ a) + (6*scale n + 9) * (e ⬝ᵥ a)^2 := by
  rw [stretch_apply,h]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,he,dotProduct_comm a e]
  ring

lemma stretch_small (hn : 1 ≤ n) (he : e ⬝ᵥ e = 1) (h : w ⬝ᵥ a = e ⬝ᵥ a)
    (ha : a ⬝ᵥ a ≤ 1) :
    (stretch n e w *ᵥ a) ⬝ᵥ (stretch n e w *ᵥ a) ≤
      scale n + 15 * (e ⬝ᵥ a)^2 := by
  obtain ⟨hc,hc'⟩ := scale_bound hn
  rw [stretch_sq he h]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  exact (mul_le_of_le_one_right (sq_nonneg _) ha).trans (by nlinarith)

lemma stretch_null (hn : 1 ≤ n) (h : w ⬝ᵥ a = 0) (ha : a ⬝ᵥ a ≤ 16) :
    (stretch n e w *ᵥ a) ⬝ᵥ (stretch n e w *ᵥ a) ≤ 16 := by
  obtain ⟨hc,hc'⟩ := scale_bound hn
  rw [stretch_apply,h,mul_zero,zero_smul,add_zero,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc]
  exact (mul_le_of_le_one_left (nn _) (by nlinarith)).trans ha

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def bounded (z : X → I → ℝ) : Set X := {x | z x ⬝ᵥ z x ≤ 16}

structure Frame (z : X → I → ℝ) (E : Set X) : Prop where
  small : ∀ x ∈ E, z x ⬝ᵥ z x ≤ 1
  spans : Submodule.span ℝ (z '' (bounded z)) = ⊤

omit [Fintype X] in
lemma span_map {D : Matrix I I ℝ} (hd : 0 < D.det)
    {z : X → I → ℝ} {s t : Set X} (hs : Submodule.span ℝ (z '' s) = ⊤)
    (ht : s ⊆ t) : Submodule.span ℝ ((fun i => D *ᵥ z i) '' t) = ⊤ := by
  apply top_unique
  have hm : Submodule.map D.mulVecLin (Submodule.span ℝ (z '' s)) = ⊤ := by
    rw [hs,Submodule.map_top,LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd.ne'))
  rw [Submodule.map_span,Set.image_image] at hm
  exact hm.ge.trans (Submodule.span_mono (Set.image_mono ht))

def cut (n : ℝ) (z : X → I → ℝ) (E : Set X) (e : I → ℝ) :=
  {x | x ∈ E ∧ (e ⬝ᵥ z x)^2 ≤ 1/(256*n)}

lemma Frame.improve {n : ℝ} (hn : 1 ≤ n) (hd : (Fintype.card I:ℝ) ≤ n+1)
    {z : X → I → ℝ} {E : Set X} (hz : Frame z E)
    {e : I → ℝ} (he : e ⬝ᵥ e = 1) (hem : e ∈ Submodule.span ℝ (z '' E)) :
    ∃ D : Matrix I I ℝ, 3 ≤ D.det ∧ D.det = (stretch n e e).det ∧
      (∀ x ∈ E, D *ᵥ z x = stretch n e e *ᵥ z x) ∧
      Frame (fun x => D *ᵥ z x) (cut n z E e) := by
  let s := (bounded z).toFinset
  obtain ⟨w,hw,hs⟩ := augment z E e s
  have hw' (x) (hx : x ∈ E) := hw (z x) (Submodule.subset_span ⟨x,hx,rfl⟩)
  have hwe := (hw e hem).trans he
  have hd' := stretch_lower hn hd hwe
  refine ⟨stretch n e w,hd',by rw [det_stretch hn hwe,det_stretch hn he],
    fun x hx => by rw [stretch_apply,stretch_apply,hw' x hx],⟨?_,?_⟩⟩
  · rintro x ⟨hx,h⟩
    refine (stretch_small hn he (hw' x hx) (hz.small x hx)).trans ?_
    have ha : 15 * (1/(256*n)) ≤ 1/(16*n) := by
      have hn' : 0 < n := by linarith
      field_simp
      norm_num
    unfold scale
    linarith
  · have ht : Submodule.span ℝ (z '' (E ∪ {x | x ∈ s ∧ w ⬝ᵥ z x = 0})) = ⊤ := by
      refine top_unique (hz.spans.ge.trans ((Submodule.span_mono (Set.image_mono ?_)).trans hs))
      simpa only [s,Set.coe_toFinset] using (Set.subset_union_right (s := E) (t := bounded z))
    refine span_map (by linarith only [hd'] : 0 < (stretch n e w).det) ht ?_
    rintro x (hx|⟨hx,h⟩)
    · refine (stretch_small hn he (hw' x hx) (hz.small x hx)).trans ?_
      have h := cs e (z x)
      rw [he,one_mul] at h
      linarith [(scale_bound hn).2,hz.small x hx]
    · exact stretch_null hn h (Set.mem_toFinset.mp hx)

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

lemma det_of_small (M : Matrix I I ℝ) (h : ∀ i j, |M i j| ≤ 4) :
    |M.det| ≤ (4 * (Fintype.card I : ℝ)) ^ Fintype.card I := by
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, (4:ℝ) ^ Fintype.card I := by
      refine sum_le_sum fun σ _ => ?_
      have hs : |((σ.sign : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ.sign with hh|hh <;> simp [hh]
      rw [abs_mul,hs,one_mul,Finset.abs_prod]
      simpa using prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (M (σ i) i))
        (fun i _ => h (σ i) i)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,mul_pow,mul_comm]
      gcongr
      exact_mod_cast Nat.factorial_le_pow _

lemma det_of_sign (M : Matrix I I ℝ) (h : ∀ i j, M i j ^ 2 = 1) (hm : M.det ≠ 0) :
    1 ≤ |M.det| := by
  let N : Matrix I I ℤ := of fun i j => if M i j = 1 then 1 else -1
  have he : N.map (fun x => (x : ℝ)) = M := by
    ext i j
    simp only [N,map_apply,of_apply]
    split_ifs with he <;> norm_num
    · exact he.symm
    · exact ((sq_eq_one_iff.mp (h _ _)).resolve_left he).symm
  have hd : (N.det:ℝ) = M.det := by rw [Int.cast_det,he]
  rw [← hd] at hm ⊢
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hm : N.det ≠ 0)

omit [Fintype X] in
lemma Frame.select {z : X → I → ℝ} {E : Set X} (h : Frame z E) :
    ∃ f : I → X, (∀ i, f i ∈ bounded z) ∧
      (Matrix.of fun i j => z (f j) i).det ≠ 0 := by
  obtain ⟨a,ha,hs,-⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (z '' bounded z)
  let e := Fintype.equivFinOfCardEq (α := I)
    (n := Module.finrank ℝ (Submodule.span ℝ (z '' bounded z)))
    (by rw [h.spans,finrank_top,Module.finrank_pi])
  choose f hf he using fun i => ha (e i)
  let M : Matrix I I ℝ := Matrix.of fun i j => z (f j) i
  have hsp : Set.range M.col = Set.range a := by
    have hh : M.col = a ∘ e := funext he
    rw [hh,e.surjective.range_comp]
  have hh : M.mulVecLin.range = ⊤ := by rw [range_mulVecLin,hsp,hs,h.spans]
  exact ⟨f,hf,((Matrix.isUnit_iff_isUnit_det M).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hh))).ne_zero⟩

end
end SZC.Reg

namespace SZC.Reg
open Finset
open scoped Classical
noncomputable section

open Matrix
open scoped MatrixOrder
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]

def coords (R : Matrix I I ℝ) (x : X → I → ℝ) := fun i => R *ᵥ x i

omit [Fintype X] in
lemma det_upper {x : X → I → ℝ} {R : Matrix I I ℝ} {E : Set X} (hr : 0 < R.det)
    (hx : ∀ i j, x i j ^ 2 = 1) (h : Frame (coords R x) E) :
    R.det ≤ (4 * (Fintype.card I:ℝ)) ^ Fintype.card I := by
  obtain ⟨f,hf,hd⟩ := h.select
  let M : Matrix I I ℝ := Matrix.of fun i j => x (f j) i
  have e : (Matrix.of fun i j => coords R x (f j) i) = R * M := by
    ext i j
    rfl
  rw [e,det_mul] at hd
  have h1 := det_of_sign M (fun i j => hx (f j) i) (right_ne_zero_of_mul hd)
  refine (le_mul_of_one_le_right hr.le h1).trans ?_
  rw [← abs_of_pos hr, ← abs_mul, ← det_mul, ← e]
  refine det_of_small _ fun i j => ?_
  let u := coords R x (f j)
  have hl : (u i)^2 ≤ u ⬝ᵥ u :=
    (sq (u i)).le.trans (single_le_sum (f := fun k => u k * u k)
      (fun k _ => mul_self_nonneg _) (mem_univ i))
  have hu : u ⬝ᵥ u ≤ 16 := hf j
  change |u i| ≤ 4
  nlinarith [sq_abs (u i)]

omit [Fintype X] in
lemma start {x : X → I → ℝ} {n : ℝ} (hn : 2 ≤ n)
    (hd : (Fintype.card I:ℝ) ≤ n+1) (hx : ∀ i j, x i j ^ 2 = 1)
    (hs : Submodule.span ℝ (Set.range x) = ⊤) :
    Frame (coords (n⁻¹ • (1:Matrix I I ℝ)) x) Set.univ := by
  have hn' : 0 < n := by linarith
  have hp : 0 < (n⁻¹ • (1:Matrix I I ℝ)).det := by
    rw [det_smul,det_one,mul_one]
    positivity
  have h (i : X) : coords (n⁻¹ • (1:Matrix I I ℝ)) x i ⬝ᵥ
      coords (n⁻¹ • (1:Matrix I I ℝ)) x i ≤ 1 := by
    simp only [coords,smul_mulVec,one_mulVec,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    simp only [dotProduct,← sq,hx,sum_const,card_univ,nsmul_eq_mul,mul_one]
    field_simp
    nlinarith
  refine ⟨fun i _ => h i,span_map hp (s := Set.univ) (by rwa [Set.image_univ]) ?_⟩
  exact fun i _ => (h i).trans (by norm_num)

end
end SZC.Reg
