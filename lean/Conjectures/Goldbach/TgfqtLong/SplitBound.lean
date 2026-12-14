import Conjectures.Goldbach.TgfqtLong.Amplification

/-!
# The split estimate

Choose sections in general position after extension of scalars. The estimates
for their powers descend to the original field by the finite power-sum argument.
-/

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

omit [Fintype I] [Fintype J] in
theorem avoid [Infinite K] (X : Submodule K (I → K)) (B : Finset (Submodule K (I → K))) :
    ∃ x ∈ X, ∀ b ∈ B, x ∈ b → X ≤ b := by
  let C := B.filter fun b => ¬X ≤ b
  have hc (b : C) : b.val.comap X.subtype ≠ ⊤ := by
    intro e
    apply (mem_filter.mp b.property).2
    intro y hy
    exact (show (⟨y,hy⟩:X) ∈ b.val.comap X.subtype from e.symm ▸ Submodule.mem_top)
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hc
  exact ⟨x,x.property,fun b hb he => by
    by_contra hn;exact hx ⟨b,mem_filter.mpr ⟨hb,hn⟩⟩ he⟩

omit [Fintype I] in
theorem swap_line {A : Submodule K (I → K)} (h : y ∈ K ∙ x ⊔ A) (hy : y ∉ A) :
    K ∙ y ⊔ A = K ∙ x ⊔ A := by
  have hc := (wcovBy_span_singleton_sup x A).eq_or_eq
    (le_sup_right : A ≤ K ∙ y ⊔ A) (sup_le ((span_singleton_le_iff_mem ..).mpr h) le_sup_right)
  exact hc.resolve_left fun he => hy (he ▸
    (show y ∈ K ∙ y ⊔ A from (span_singleton_le_iff_mem ..).mp le_sup_left))

omit [Fintype I] [Fintype J] in
theorem flat_sup (v : J → I → K) (S T : Finset J) :
    flat K v (S ∪ T) = flat K v S ⊔ flat K v T := by
  rw [flat,flat,flat,coe_union,Set.image_union,span_union]

omit [Fintype I] [Fintype J] in
theorem flat_ins (v : J → I → K) (j : J) (T : Finset J) :
    flat K v (insert j T) = K ∙ v j ⊔ flat K v T := by
  rw [flat,flat,coe_insert,Set.image_insert_eq,Submodule.span_insert]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

structure Free (v : J → I → K) (a : I → K) (S : Finset J) (x : I → K) : Prop where
  basic : ∀ T, x ∈ flat K v T → flat K v S ≤ flat K v T
  phase : ∀ T, x ∈ K ∙ a ⊔ flat K v T → flat K v S ≤ K ∙ a ⊔ flat K v T

omit [Fintype I] in
theorem free_choice [Infinite K] (v : J → I → K) (a : I → K) (S : Finset J)
    (B : Finset (Submodule K (I → K))) :
    ∃ x ∈ flat K v S, Free v a S x ∧ ∀ b ∈ B, x ∈ b → flat K v S ≤ b := by
  let C := univ.image (flat K v)
  let E := univ.image (fun T => K ∙ a ⊔ flat K v T)
  obtain ⟨x,hx,he⟩ := avoid (flat K v S) (B ∪ (C ∪ E))
  refine ⟨x,hx,⟨fun T => he _ (mem_union_right _ (mem_union_left _
    (mem_image_of_mem _ (mem_univ T)))), fun T => he _ (mem_union_right _ (mem_union_right _
    (mem_image_of_mem _ (mem_univ T))))⟩,fun _ hb => he _ (mem_union_left _ hb)⟩

omit [Fintype I] [Fintype J] in
theorem Free.trans (h : Free v a S x) (hx : x ∈ flat K v S) (ha : transverse v a)
    (T : Finset J) (ht : a ∈ K ∙ x ⊔ flat K v T) :
    K ∙ x ⊔ flat K v T = ⊤ := by
  by_cases he : a ∈ flat K v T
  · rw [ha T he,sup_top_eq]
  have hu : flat K v (S ∪ T) = ⊤ := by
    apply ha
    rw [flat_sup]
    exact (show K ∙ x ⊔ flat K v T ≤ flat K v S ⊔ flat K v T from
      sup_le_sup_right ((span_singleton_le_iff_mem ..).mpr hx) _) ht
  rw [flat_sup] at hu
  rw [← swap_line ht he]
  have h' : x ∈ K ∙ a ⊔ flat K v T := by
    rw [swap_line ht he];exact (span_singleton_le_iff_mem ..).mp le_sup_left
  exact top_unique (hu ▸ sup_le (h.phase T h') le_sup_right :
    ⊤ ≤ K ∙ a ⊔ flat K v T)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

omit [Fintype I] [Fintype J] in
theorem line_spans {A : Submodule K (I → K)} (h : K ∙ y ⊔ A = ⊤) (hx : x ∉ A) :
    K ∙ x ⊔ A = ⊤ := by
  have he : x ∈ K ∙ y ⊔ A := by rw [h];exact Submodule.mem_top
  exact (swap_line he hx).trans h

omit [Fintype I] [Fintype J] in
theorem flat_choose {y : I → K} (hy : y ∈ flat K v S) (ht : y ∉ flat K v T) :
    ∃ j ∈ S, v j ∉ flat K v T := by
  by_contra! h
  have he : flat K v S ≤ flat K v T := span_le.mpr (by
    rintro _ ⟨j,hj,rfl⟩; exact h j hj)
  exact ht (he hy)

omit [Fintype I] [Fintype J] in
theorem Free.reflect (h : Free v a S x) {w : J → I → L} {y : I → L}
    (hy : y ∈ flat L w S) (he : ∀ T, flat L w T = ⊤ → flat K v T = ⊤)
    (T : Finset J) (ht : L ∙ y ⊔ flat L w T = ⊤) :
    K ∙ x ⊔ flat K v T = ⊤ := by
  by_cases hm : y ∈ flat L w T
  · rw [sup_eq_right.mpr ((span_singleton_le_iff_mem ..).mpr hm)] at ht
    rw [he _ ht,sup_top_eq]
  obtain ⟨j,hj,hj'⟩ := flat_choose hy hm
  have ht' := he (insert j T) (by rw [flat_ins];exact line_spans ht hj')
  rw [flat_ins] at ht'
  by_cases hn : x ∈ flat K v T
  · have hb : v j ∈ flat K v T := h.basic T hn (subset_span (Set.mem_image_of_mem v hj))
    rw [sup_eq_right.mpr ((span_singleton_le_iff_mem ..).mpr hb)] at ht'
    rw [ht',sup_top_eq]
  exact line_spans ht' hn

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

omit [Fintype I] [Fintype J] in
theorem seat (h : Realizes ι v u) (hx : x ∈ flat K v S) :
    ∃ y : I → Stone p, padicRed p ∘ y = ι ∘ x ∧
      inside p ∘ y ∈ flat ℂ_[p] (rows (inside p) u) S := by
  obtain ⟨c,rfl⟩ := (mem_span_image_finset_iff_exists_fun K).mp hx
  choose d hd using fun j => red_onto p (ι (c j))
  let y : I → Stone p := ∑ j : S, d j • u j
  have hu (j i) : padicRed p (u j i) = ι (v j i) := congrFun (congrFun h.reduce j) i
  refine ⟨y,?_,(mem_span_image_finset_iff_exists_fun ℂ_[p]).mpr ⟨inside p ∘ d,?_⟩⟩
  · funext i
    simp [y,smul_eq_mul,map_sum,hd,hu]
  funext i
  simp [y,smul_eq_mul,rows]

omit [Fintype I] [Fintype J] in
theorem free_unit (s : Finset Unit) (x : I → K) :
    flat K (fun _ : Unit => x) s = if () ∈ s then K ∙ x else ⊥ := by
  by_cases hs : () ∈ s
  · have he : s = {()} := by ext i;simpa using hs
    simp [flat,he]
  · have he : s = ∅ := by ext i;simpa using hs
    simp [flat,he]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

omit [Fintype I] [Fintype J] [Fintype U] in
theorem join_hit (h : covers v) (r : U → I → K) : covers (joinRows v r) := by
  apply top_unique
  rw [← show Submodule.span K (Set.range v) = ⊤ from h]
  exact span_mono (by rintro _ ⟨j,rfl⟩;exact ⟨Sum.inl j,rfl⟩)

omit [Fintype I] [Fintype J] in
theorem add_flat (T : Finset (J ⊕ Unit)) (v : J → I → K) (x : I → K) :
    flat K (joinRows v (fun _ : Unit => x)) T =
      (if () ∈ T.toRight then K ∙ x else ⊥) ⊔ flat K v T.toLeft := by
  conv => lhs;rw [← apart T,join_flat,free_unit,sup_comm]

omit [Fintype I] [Fintype J] in
theorem Free.add_one (h : Free v a S x) (hx : x ∈ flat K v S)
    (hv : Sound ι v a) : Sound ι (joinRows v (fun _ : Unit => x)) a := by
  refine ⟨join_hit hv.hit _,?_,?_⟩
  · obtain ⟨u,hu⟩ := hv.lift
    obtain ⟨y,hy,hc⟩ := seat hu hx
    refine ⟨joinRows u (fun _ : Unit => y),?_,?_⟩
    · funext j
      rcases j with j|j
      · exact congrFun hu.reduce j
      · exact hy
    intro T ht
    rw [join_map] at ht
    change flat ℂ_[p] (joinRows (rows (inside p) u) (fun _ : Unit => inside p ∘ y)) T = ⊤ at ht
    rw [add_flat] at ht ⊢
    by_cases hh : () ∈ T.toRight
    · rw [ite_eq_left hh] at ht ⊢
      exact h.reflect hc hu.keep _ ht
    rw [ite_eq_right hh,bot_sup_eq] at ht ⊢
    exact hu.keep _ ht
  intro T ht
  rw [add_flat] at ht ⊢
  split
  next hh => rw [ite_eq_left hh] at ht; exact h.trans hx hv.phase _ ht
  next hh => rw [ite_eq_right hh,bot_sup_eq] at ht; rw [bot_sup_eq];exact hv.phase _ ht

omit [Fintype I] [Fintype J] in
theorem Free.scale (h : Free v a S x) (t : K) (ht : t ≠ 0) : Free v a S (t • x) where
  basic T hm := h.basic T (((flat K v T).smul_mem_iff ht).mp hm)
  phase T hm := h.phase T (((K ∙ a ⊔ flat K v T).smul_mem_iff ht).mp hm)

omit [Fintype I] [Fintype J] [Fintype U] in
theorem Sound.sub {r : U → I → K} (h : Sound ι v a) (hc : covers r)
    (hs : ∀ i, ∃ j, v j = r i) : Sound ι r a := by
  choose g hg using hs
  have he : v ∘ g = r := funext hg
  rw [← he] at hc ⊢
  exact ⟨hc,h.lift.comp _,h.phase.comp _⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {X : U → Submodule K (I → K)} {P : (U → I → K) → Prop} {r : U → I → K}

def Viable (X : U → Submodule K (I → K)) (P : (U → I → K) → Prop) : Prop :=
  ∀ r, P r → ∀ i : U, ∃ B : Finset (Submodule K (I → K)),
    (∀ b ∈ B, ¬X i ≤ b) ∧
    ∀ x ∈ X i, (∀ b ∈ B, x ∉ b) → ∃ t : K, t ≠ 0 ∧ P (Function.update r i (t • x))

omit [Fintype I] [Fintype J] [Fintype U] in
theorem left_flat (v : J → I → K) (r : U → I → K) (S : Finset J) :
    flat K (joinRows v r) (S.disjSum ∅) = flat K v S := by
  rw [join_flat]
  simp [flat]

omit [Fintype I] [Fintype J] [Fintype U] in
theorem Sound.more {T : Finset U} {i : U} (hv : covers v)
    (hx : Sound ι (joinRows (joinRows v (pick r T)) (fun _ : Unit => x)) a) :
    Sound ι (joinRows v (pick (Function.update r i x) (insert i T))) a := by
  apply hx.sub (join_hit hv _)
  rintro (j|⟨j,hj⟩)
  · exact ⟨.inl (.inl j),rfl⟩
  by_cases he : j = i
  · subst j;exact ⟨.inr (),by simp [pick,joinRows]⟩
  exact ⟨.inl (.inr ⟨j,(mem_insert.mp hj).resolve_left he⟩),by simp [pick,joinRows,he]⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {X : U → Submodule K (I → K)} {P : (U → I → K) → Prop} {r : U → I → K}

omit [Fintype I] [Fintype U] in
theorem Viable.step [Infinite K] (h : Viable X P) (hv : Sound ι v a)
    (hs : ∀ i, ∃ S, flat K v S = X i) (hP : ∃ r, P r) (T : Finset U) :
    ∃ r, P r ∧ Sound ι (joinRows v (pick r T)) a := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨r,hr⟩ := hP
    refine ⟨r,hr,hv.sub (join_hit hv.hit _) ?_⟩
    rintro (j|⟨j,hj⟩)
    · exact ⟨j,rfl⟩
    · simp at hj
  | @insert i T hi ih =>
    obtain ⟨r,hr,hw⟩ := ih
    obtain ⟨S,hS⟩ := hs i
    obtain ⟨B,hB,hx⟩ := h r hr i
    obtain ⟨x,hm,hf,hb⟩ := free_choice (joinRows v (pick r T)) a (S.disjSum ∅) B
    have he : x ∈ X i := by rw [← hS,← left_flat v (pick r T)];exact hm
    obtain ⟨t,ht,hp⟩ := hx x he (fun b hbb hxb => hB b hbb (by
      rw [← hS,← left_flat v (pick r T)];exact hb _ hbb hxb))
    exact ⟨_,hp,Sound.more hv.hit
      ((hf.scale t ht).add_one (Submodule.smul_mem _ _ hm) hw)⟩

omit [Fintype I] in
theorem Viable.build [Infinite K] (h : Viable X P) (hv : Sound ι v a)
    (hs : ∀ i, ∃ S, flat K v S = X i) (hP : ∃ r, P r) :
    ∃ r, P r ∧ Sound ι (joinRows v r) a := by
  obtain ⟨r,hr,hw⟩ := h.step hv hs hP univ
  refine ⟨r,hr,hw.sub (join_hit hv.hit r) ?_⟩
  rintro (j|j)
  · exact ⟨.inl j,rfl⟩
  exact ⟨.inr ⟨j,mem_univ _⟩,rfl⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {B : Finset (U × J)} {D : Type}

def readAt (K I : Type) [Field K] (u : U) := LinearMap.funLeft K K (Prod.mk u : I → U × I)

def putAt (K I : Type) [Field K] (u : U) : (I → K) →ₗ[K] U × I → K where
  toFun := pane u
  map_add' x y := by
    funext j;by_cases h : u = j.1 <;> simp [pane,h]
  map_smul' t x := by
    funext j;by_cases h : u = j.1 <;> simp [pane,h]

def blockRows (B : Finset (U × J)) (u : U) : Finset J :=
  univ.filter fun j => (u,j) ∈ B

omit [Fintype I] [Fintype U] in
theorem read_pane (u : U) (x : I → K) : readAt K I u (pane u x) = x := by
  funext i;simp [readAt,pane]

omit [Fintype I] [Fintype U] in
theorem read_block {y : U × I → K} (h : y ∈ flat K (arrayed U v) B) (u : U) :
    readAt K I u y ∈ flat K v (blockRows B u) := by
  suffices he : flat K (arrayed U v) B ≤ (flat K v (blockRows B u)).comap (readAt K I u)
    from he h
  apply span_le.mpr
  rintro _ ⟨⟨j,i⟩,hj,rfl⟩
  change readAt K I u (pane j (v i)) ∈ flat K v (blockRows B u)
  by_cases hu : j = u
  · subst j;rw [read_pane];exact subset_span (Set.mem_image_of_mem v
      (show i ∈ blockRows B u by simpa [blockRows] using hj))
  have h0 : readAt K I u (pane j (v i)) = 0 := by
    funext t;simp [readAt,pane,hu]
  rw [h0];exact Submodule.zero_mem _

omit [Fintype I] [Fintype U] in
theorem put_block {u : U} (h : x ∈ flat K v (blockRows B u)) :
    pane u x ∈ flat K (arrayed U v) B := by
  suffices he : flat K v (blockRows B u) ≤ (flat K (arrayed U v) B).comap (putAt K I u)
    from he h
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact subset_span (Set.mem_image_of_mem (arrayed U v) (mem_filter.mp hi).2)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {B : Finset (U × J)} {D : Type}

omit [Fintype I] in
theorem array_mem {y : U × I → K} :
    y ∈ flat K (arrayed U v) B ↔ ∀ u, readAt K I u y ∈ flat K v (blockRows B u) := by
  refine ⟨read_block,fun h => ?_⟩
  have he : (∑ u : U, pane u (readAt K I u y)) = y := by
    funext ⟨u,i⟩
    simp [pane,readAt]
  exact he ▸ Submodule.sum_mem _ (fun u _ => put_block (h u))

omit [Fintype I] in
theorem array_full :
    flat K (arrayed U v) B = ⊤ ↔ ∀ u, flat K v (blockRows B u) = ⊤ := by
  refine ⟨fun h u => top_unique fun x _ => ?_,fun h => top_unique fun y _ =>
    array_mem.mpr (fun u => by rw [h u];exact Submodule.mem_top)⟩
  rw [← read_pane u x]
  exact read_block (by rw [h];exact Submodule.mem_top) u

theorem Sound.array (h : Sound ι v a) (U : Type) [Fintype U] :
    Sound ι (arrayed U v) (copied U a) := by
  refine ⟨array_hit h.hit _,?_,fun B hB => array_full.mpr (fun u => h.phase _ (read_block hB u))⟩
  obtain ⟨u,hu⟩ := h.lift
  refine ⟨arrayed U u,?_,fun B hB => ?_⟩
  · rw [arrayed_map,hu.reduce,arrayed_map]
  rw [arrayed_map,array_full] at hB
  exact array_full.mpr fun i => hu.keep _ (hB i)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → K}

omit [Fintype I] [Fintype J] in
theorem swap_li (h : LinearIndependent K v) (j : J)
    {w : J → I → K} (he : ∀ i, i ≠ j → w i = v i)
    (hj : w j ∉ span K (v '' {j}ᶜ)) : LinearIndependent K w := by
  have hn : j ∉ ({j}ᶜ : Set J) := by simp
  have hh : LinearIndepOn K w {j}ᶜ := by
    have h' : Set.EqOn w v {j}ᶜ := fun i hi => he i hi
    exact (h.linearIndepOn _).congr h'.symm
  have hx : w '' {j}ᶜ = v '' {j}ᶜ := Set.EqOn.image_eq (fun i hi => he i hi)
  have hf := (linearIndepOn_insert hn).mpr (And.intro hh (by rwa [hx]))
  rw [show insert j ({j}ᶜ:Set J) = Set.univ by ext; simp;tauto] at hf
  simpa using hf

def near (i : Fin k) (J : Type) [Fintype J] : Finset (Fin (k+1) × J) :=
  ({i.castSucc,i.succ}:Finset (Fin (k+1))) ×ˢ univ

def lane (v : J → I → K) (s : Fin k × I) :=
  flat K (arrayed (Fin (k+1)) v) (near s.1 J)

structure Strong (v : J → I → K) (z : Fin k × I → Fin (k+1) × I → K) : Prop where
  area : ∀ s, z s ∈ lane v s
  left : ∀ i, LinearIndependent K (port z i i.castSucc)
  right : ∀ i, LinearIndependent K (port z i i.succ)

omit [Fintype I] in
theorem lane_mem (hv : covers v) (s : Fin k × I) (y : Fin (k+1) × I → K) :
    y ∈ lane v s ↔ ∀ j, j ≠ s.1.castSucc → j ≠ s.1.succ → ∀ i, y (j,i) = 0 := by
  rw [lane,array_mem]
  have H (j : Fin (k+1)) :
      blockRows (near s.1 J) j = if j = s.1.castSucc ∨ j = s.1.succ then univ else ∅ := by
    ext i;simp [blockRows,near]
  refine forall_congr' fun j => ?_
  rw [H]
  split
  next h =>
    have he : flat K v univ = ⊤ := by rw [flat,coe_univ,Set.image_univ];exact hv
    rw [he];simp;tauto
  next h =>
    rw [flat,coe_empty,Set.image_empty,span_empty,Submodule.mem_bot,funext_iff]
    simp only [readAt,LinearMap.funLeft_apply,Pi.zero_apply,ne_eq]
    tauto

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → K}

omit [Fintype I] in
theorem strong_viable (v : J → I → K) : Viable (lane (k:=k) v) (Strong v) := by
  let : DecidableEq (Fin k × I) := Classical.typeDecidableEq _
  rintro z h ⟨i,t⟩
  let B (j : Fin (k+1)) :=
    (span K (port z i j '' {t}ᶜ)).comap (readAt K I j)
  have hb (j : Fin (k+1)) (hl : LinearIndependent K (port z i j)) :
      ¬lane v (i,t) ≤ B j := fun hh => hl.notMem_span t (hh (h.area (i,t)))
  refine ⟨{B i.castSucc,B i.succ},?_,?_⟩
  · intro b hh
    rcases mem_insert.mp hh with rfl|hh
    · exact hb _ (h.left i)
    rw [mem_singleton.mp hh];exact hb _ (h.right i)
  intro x hx he
  let w := Function.update z (i,t) x
  have hne (j : Fin k) (hj : j ≠ i) (u : Fin (k+1)) : port w j u = port z j u := by
    funext s l
    simp [port,w,hj]
  have hl (j : Fin (k+1)) (hj : B j ∈ ({B i.castSucc,B i.succ}:Finset _))
      (hh : LinearIndependent K (port z i j)) : LinearIndependent K (port w i j) := by
    refine swap_li hh t (fun u hu => ?_) ?_
    · funext l;simp [port,w,hu]
    have hw : port w i j t = readAt K I j x := by
      funext s;simp [port,w,readAt]
    rw [hw]; exact he _ hj
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  change Strong v w
  refine ⟨fun s => ?_,fun j => ?_,fun j => ?_⟩
  · by_cases hs : s = (i,t)
    · subst s;simpa [w] using hx
    · simpa [w,hs] using h.area s
  · by_cases hj : j = i
    · subst j;exact hl _ (by simp) (h.left _)
    rw [hne j hj];exact h.left j
  · by_cases hj : j = i
    · subst j;exact hl _ (by simp) (h.right _)
    rw [hne j hj];exact h.right j

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → K}

theorem strong_exists (hv : covers v) (k : ℕ) :
    ∃ z : Fin k × I → Fin (k+1) × I → K, Strong v z := by
  let z (s : Fin k × I) := pane (U:=Fin (k+1)) s.1.castSucc ((Pi.basisFun K I) s.2) +
    pane s.1.succ ((Pi.basisFun K I) s.2)
  have hn (i : Fin k) : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  refine ⟨z,fun s => (lane_mem hv s _).mpr ?_,fun i => ?_,fun i => ?_⟩
  · intro j h₁ h₂ i; simp [z,pane,Ne.symm h₁,Ne.symm h₂]
  · have he : port z i i.castSucc = (Pi.basisFun K I) := by
      funext s t;simp [port,z,pane,(hn i).symm]
    rw [he];exact Module.Basis.linearIndependent _
  · have he : port z i i.succ = (Pi.basisFun K I) := by
      funext s t;simp [port,z,pane,hn i]
    rw [he];exact Module.Basis.linearIndependent _

theorem Strong.paths [Nonempty I] (hv : covers v) (h : Strong v z) : Paths z where
  localize i j hl hr u t := (lane_mem hv (i,u) _).mp (h.area (i,u)) j hl hr t
  left i := (h.left _).span_eq_top_of_card_eq_finrank (by rw [finrank_pi])
  right i := (h.right _).span_eq_top_of_card_eq_finrank (by rw [finrank_pi])

theorem Strong.indep [Nonempty I] (hv : covers v) (h : Strong v z) :
    LinearIndependent K z := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_prod_type] at hg
  have hl := h.paths hv
  suffices ht : ∀ i t, g (i,t) = 0 from fun ⟨i,t⟩ => ht i t
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine Fintype.linearIndependent_iff.mp (h.left i) (fun t => g (i,t)) ?_
    funext u
    have he := congrFun hg (i.castSucc,u)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at he ⊢
    rw [sum_eq_single i] at he
    · exact he
    · intro j _ hji
      refine sum_eq_zero fun t _ => ?_
      by_cases hj : j < i
      · rw [ih j hj t,zero_smul]
      change _ • port z j i.castSucc t u = 0
      rw [hl.localize j i.castSucc (by simp [Fin.ext_iff] at *;omega)
        (by simp [Fin.ext_iff];omega),smul_zero]
    · simp

theorem create_paths [Nonempty I] [Infinite K] (h : Sound ι v a) (k : ℕ) :
    ∃ z : Fin k × I → Fin (k+1) × I → K, Paths z ∧ LinearIndependent K z ∧
      Sound ι (joinRows (arrayed (Fin (k+1)) v) z) (copied (Fin (k+1)) a) := by
  obtain ⟨z,hs,hz⟩ := (strong_viable (k:=k) v).build (h.array _)
    (fun s => ⟨near s.1 J,rfl⟩) (strong_exists h.hit k)
  exact ⟨z,hs.paths h.hit,hs.indep h.hit,hz⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {B : Finset (J ⊕ Unit)} {r : U → I → K}

def attic {R : Type} [Zero R] [One R] (v : J → I → R) :=
  joinRows (fun j => roof (v j) 0) (fun _ : Unit => roof 0 1)

omit [Fintype J] [Fintype I] in
theorem attic_map {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)
    (w : J → I → R) : rows σ (attic w) = attic (rows σ w) := by
  funext i j
  cases i <;> cases j <;> simp [rows,attic,roof,joinRows]

def floorMap (K I : Type) [Field K] : (I → K) →ₗ[K] (I ⊕ Unit → K) where
  toFun x := roof x 0
  map_add' x y := by funext i;cases i <;> simp [roof]
  map_smul' t x := by funext i;cases i <;> simp [roof]

omit [Fintype I] [Fintype J] in
theorem level_mem {x : I ⊕ Unit → K} :
    x ∈ flat K (fun j => roof (v j) 0) T ↔ ∃ y ∈ flat K v T, roof y 0 = x := by
  have he : flat K (fun j => roof (v j) 0) T = (flat K v T).map (floorMap K I) := by
    rw [flat,flat,map_span,Set.image_image];rfl
  rw [he];rfl

omit [Fintype I] [Fintype J] in
theorem attic_mem (t : K) :
    roof x t ∈ flat K (attic v) B ↔ x ∈ flat K v B.toLeft ∧ (t = 0 ∨ () ∈ B.toRight) := by
  rw [attic,add_flat]
  by_cases hb : () ∈ B.toRight
  · rw [ite_eq_left hb,Submodule.mem_sup]
    constructor
    · rintro ⟨u,hu,w,hw,he⟩
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨y,hy,rfl⟩ := level_mem.mp hw
      have hyx : y = x := funext fun i => by
        simpa [roof] using congrFun he (Sum.inl i)
      exact ⟨hyx ▸ hy,Or.inr hb⟩
    rintro ⟨hx,_⟩
    exact ⟨t • roof (0:I → K) 1,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,
      roof x 0,level_mem.mpr ⟨_,hx,rfl⟩,by funext i;cases i <;> simp [roof]⟩
  rw [ite_eq_right hb,bot_sup_eq,level_mem]
  constructor
  · rintro ⟨y,hy,h⟩
    have he : y = x := funext fun i => congrFun h (.inl i)
    exact ⟨he ▸ hy,Or.inl (congrFun h (.inr ())).symm⟩
  rintro ⟨hx,ht⟩
  exact ⟨x,hx,by rw [ht.resolve_right hb]⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {B : Finset (J ⊕ Unit)} {r : U → I → K}

omit [Fintype I] [Fintype J] in
theorem attic_top : flat K (attic v) B = ⊤ ↔ flat K v B.toLeft = ⊤ ∧ () ∈ B.toRight := by
  constructor
  · intro ht
    have he (x : I → K) := (attic_mem (B:=B) (v:=v) (x:=x) 1).mp
      (by rw [ht];exact Submodule.mem_top)
    exact ⟨top_unique fun x _ => (he x).1,(he 0).2.resolve_left one_ne_zero⟩
  rintro ⟨ht,hb⟩
  apply top_unique
  intro y _
  obtain ⟨⟨t,x⟩,rfl⟩ := (topEquiv I K).surjective y
  exact (attic_mem t).mpr ⟨by rw [ht];exact Submodule.mem_top,Or.inr hb⟩

omit [Fintype I] in
theorem Sound.attic_up (hv : Sound ι v a) : Sound ι (attic v) (roof a 1) := by
  refine ⟨?_,?_,fun T ht => ?_⟩
  · have he : flat K (attic v) univ = ⊤ := by
      rw [attic_top];simp [flat,show span K (Set.range v) = ⊤ from hv.hit]
    simpa [flat,covers] using he
  · obtain ⟨u,hu⟩ := hv.lift
    refine ⟨attic u,by rw [attic_map,hu.reduce,attic_map],fun B hb => ?_⟩
    rw [attic_map,attic_top] at hb
    exact attic_top.mpr ⟨hu.keep _ hb.1,hb.2⟩
  rw [attic_mem] at ht
  exact attic_top.mpr ⟨hv.phase _ ht.1,ht.2.resolve_left one_ne_zero⟩

def strip (x : I → K) : Submodule K (I ⊕ Unit → K) :=
  K ∙ roof x 0 ⊔ K ∙ roof 0 1

omit [Fintype J] [Fintype I] in
theorem strip_origin (v : J → I → K) (j : J) :
    flat K (attic v) (insert (Sum.inl j) {Sum.inr ()}) = strip (v j) := by
  rw [flat,coe_insert,Set.image_insert_eq,Submodule.span_insert,coe_singleton,Set.image_singleton]
  rfl

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {B : Finset (J ⊕ Unit)} {r : U → I → K}

omit [Fintype I] in
theorem ends_strip (hx : x ≠ 0) :
    ¬strip x ≤ K ∙ roof x 0 ∧ ¬strip x ≤ K ∙ roof 0 1 := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
      (h ((span_singleton_le_iff_mem _ _).mp le_sup_right))
    simpa [roof] using congrFun ht (.inr ())
  intro h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp
    (h ((span_singleton_le_iff_mem _ _).mp le_sup_left))
  exact hx (funext fun i => by simpa [roof] using (congrFun ht (.inl i)).symm)

omit [Fintype I] in
theorem slope_strip {z : I ⊕ Unit → K} (hz : z ∈ strip x)
    (h₁ : z ∉ K ∙ roof x 0) (h₂ : z ∉ K ∙ roof 0 1) :
    ∃ t : K, t ≠ 0 ∧ ∃ d : K, d ≠ 0 ∧ t • z = roof x d := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hc : c ≠ 0 := fun he => h₂ (by rw [he,zero_smul,zero_add];exact hw)
  have hd : d ≠ 0 := fun he => h₁ (by rw [he,zero_smul,add_zero];exact hu)
  refine ⟨c⁻¹,inv_ne_zero hc,c⁻¹*d,mul_ne_zero (inv_ne_zero hc) hd,?_⟩
  rw [smul_add,inv_smul_smul₀ hc]
  funext i;cases i <;> simp [roof]

def leaning (r : U → I → K) (s : U → I ⊕ Unit → K) :=
  ∀ j, ∃ d : K, d ≠ 0 ∧ s j = roof (r j) d

omit [Fintype I] [Fintype U] in
theorem slope_viable (hr : ∀ j, r j ≠ 0) :
    Viable (fun j => strip (r j)) (leaning r) := by
  intro s hs i
  refine ⟨{K ∙ roof (r i) 0,K ∙ roof 0 1},?_,fun z hz he => ?_⟩
  · intro b hb
    rcases mem_insert.mp hb with rfl|h
    · exact (ends_strip (hr i)).1
    rw [mem_singleton.mp h];exact (ends_strip (hr i)).2
  obtain ⟨t,ht,d,hd,he'⟩ := slope_strip hz (he _ (by simp)) (he _ (by simp))
  refine ⟨t,ht,fun j => ?_⟩
  by_cases hj : j = i
  · subst j;exact ⟨d,hd,by simpa using he'⟩
  rw [Function.update_of_ne hj]
  exact hs j

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

open Submodule
variable {ι : K →+* Resid p} {u : J → I → Stone p} {x y : I → K}

variable {B : Finset (J ⊕ Unit)} {r : U → I → K}

theorem hung_hit [Nonempty U] {δ : U → K} (hd : ∀ j, δ j ≠ 0)
    (hv : covers (joinRows v r)) : covers (hung v r δ) := by
  apply covers_iff.mpr
  intro y hy
  obtain ⟨⟨t,x⟩,rfl⟩ := (topEquiv I K).surjective y
  have he : x = 0 := by
    apply covers_iff.mp hv
    intro j
    have hh : roof (joinRows v r j) 0 ⬝ᵥ roof x t = 0 := hy (.inl j)
    rwa [roof_dot,zero_mul,add_zero] at hh
  subst x
  obtain ⟨i⟩ := (inferInstance : Nonempty U)
  have ht : roof (r i) (δ i) ⬝ᵥ roof (0:I → K) t = 0 := hy (.inr i)
  rw [roof_dot,dotProduct_zero,zero_add] at ht
  have h0 := (mul_eq_zero.mp ht).resolve_left (hd i)
  change roof (0:I → K) t = _
  funext j; cases j <;> simp [roof,h0]

theorem add_direction [Nonempty U] [Infinite K] (hr : ∀ j, r j ≠ 0)
    (hv : Sound ι (joinRows v r) a) :
    ∃ δ : U → K, (∀ j, δ j ≠ 0) ∧ Sound ι (hung v r δ) (roof a 1) := by
  obtain ⟨s,hs,he⟩ := (slope_viable hr).build hv.attic_up
    (fun j => ⟨_,strip_origin (joinRows v r) (Sum.inr j)⟩)
    ⟨fun i => roof (r i) 1,fun i => ⟨1,one_ne_zero,rfl⟩⟩
  choose δ hd hδ using hs
  refine ⟨δ,hd,he.sub (hung_hit hd hv.hit) ?_⟩
  rintro (j|i)
  · exact ⟨.inl (.inl j),rfl⟩
  exact ⟨.inr i,hδ i⟩

theorem make_rig [Nonempty I] [Infinite K] (hv : Sound ι v a) {k : ℕ} (hk : 0 < k) :
    ∃ (z : Fin k × I → Fin (k+1) × I → K) (δ : Fin k × I → K), Rig ι v a z δ := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨z,hz,hi,h⟩ := create_paths hv k
  obtain ⟨δ,hd,he⟩ := add_direction (fun j => hi.ne_zero j) h
  exact ⟨z,δ,hz,hi,hd,h,he⟩

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → K} {δ : Fin k × I → K}

variable {ξ : L →+* Resid p}

omit [Fintype J] in
theorem rep_change : representable ξ (rows σ v) ↔ representable (ξ.comp σ) v := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,hu.reduce,fun T h => (carry_full σ).mp (hu.keep T h)⟩
  rintro ⟨u,hu⟩;exact ⟨u,hu.grow σ⟩

theorem sound_change :
    Sound ξ (rows σ v) (σ ∘ a) ↔ Sound (ξ.comp σ) v a := by
  constructor
  · intro h
    exact ⟨(carry_span σ).mp h.hit,(rep_change σ).mp h.lift,
      (carry_transverse σ).mp h.phase⟩
  intro h
  exact ⟨(carry_span σ).mpr h.hit,(rep_change σ).mpr h.lift,
    (carry_transverse σ).mpr h.phase⟩

omit [Fintype I] in
theorem li_change : LinearIndependent L (rows σ v) ↔ LinearIndependent K v := by
  simpa using carry_indep σ (v:=v) (T:=univ)

theorem rig_down (h : Rig ξ (rows σ v) (σ ∘ a) (rows σ z) (σ ∘ δ)) :
    Rig (ξ.comp σ) v a z δ := by
  refine ⟨(path_map σ).mp h.paths,(li_change σ).mp h.indep,
    fun i => (map_ne_zero_iff σ σ.injective).mp (h.nz i),?_,?_⟩
  · rw [← sound_change σ,join_map,arrayed_map];exact h.horizontal
  rw [← sound_change σ,hung_map,arrayed_map]
  have he (x : Fin (k+1) × I → K) : σ ∘ roof x 1 = roof (σ ∘ x) 1 := by
    funext i; cases i <;> simp [roof]
  rw [he];exact h.extend

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

variable {k l : ℕ}

abbrev Pool (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)
abbrev jet (p d n : ℕ) [Fact p.Prime] := (FqSubfield p d n).subtype

theorem jet_fixed {x : Pool p} {k : ℕ} (he : x^(p^k) = x) (h : k ∣ n) :
    x^(p^n) = x := by
  obtain ⟨m,rfl⟩ := h
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,pow_add,pow_mul,ih,he]

theorem fixed_field (hd : 0 < d) (hn : 0 < n) {x : Pool p} :
    x ∈ FqSubfield p d n ↔ x^(p^(d*n)) = x :=
  mem_fqSubfield_of_pos hd hn

def stair (p : ℕ) [Fact p.Prime] (hd : 0 < d) (hk : 0 < k) : FF p d 1 →+* FF p (d*k) 1 :=
  Subfield.inclusion (by
    intro x hx
    rw [fixed_field hd (by decide),mul_one] at hx
    rw [fixed_field (Nat.mul_pos hd hk) (by decide),mul_one]
    exact jet_fixed hx (dvd_mul_right ..))

theorem pool_size (hd : 0 < d) (x : I → Pool p) :
    ∃ k : ℕ, 0 < k ∧ ∀ i, x i ∈ FqSubfield p (d*k) 1 := by
  choose r hr he using fun i => exists_pow_eq_self_algClosure (x i)
  let k := ∏ i, r i
  have hk : 0 < k := Finset.prod_pos (fun i _ => hr i)
  refine ⟨k,hk,fun i => ?_⟩
  rw [fixed_field (Nat.mul_pos hd hk) (by decide),mul_one]
  exact jet_fixed (he i) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem r (mem_univ i)) d)

theorem pool_pair (hd : 0 < d) (z : J → I → Pool p) (b : J → Pool p) :
    ∃ k : ℕ, 0 < k ∧ ∃ (y : J → I → FF p (d*k) 1) (c : J → FF p (d*k) 1),
      rows (jet p (d*k) 1) y = z ∧ jet p (d*k) 1 ∘ c = b := by
  obtain ⟨k,hk,h⟩ := pool_size hd (fun t : J × (I ⊕ Unit) => roof (z t.1) (b t.1) t.2)
  exact ⟨k,hk,fun j i => ⟨z j i,h (j,.inl i)⟩, fun j => ⟨b j,h (j,.inr ())⟩,rfl,rfl⟩

theorem rig_finite [Nonempty I] (hd : 0 < d) (hv : Sound (subFF p d 1) v a) (hk : 0 < k) :
    ∃ l : ℕ, ∃ hl : 0 < l, ∃ (z : Fin k × I → Fin (k+1) × I → FF p (d*l) 1)
      (δ : Fin k × I → FF p (d*l) 1),
      Rig (subFF p (d*l) 1) (rows (stair p hd hl) v) (stair p hd hl ∘ a) z δ := by
  have hs := (sound_change (jet p d 1) (ξ:=padicResidueLift p)).mpr hv
  obtain ⟨z,δ,h⟩ := make_rig hs hk
  obtain ⟨l,hl,y,c,hy,hc⟩ := pool_pair hd z δ
  refine ⟨l,hl,y,c,?_⟩
  apply rig_down (jet p (d*l) 1) (ξ:=padicResidueLift p)
  rw [hy,hc]
  exact h

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Family Matrix
variable {K L : Type} [Field K] [Field L]
variable {v : J → I → K} {a : I → K} {T S : Finset J}
variable (σ : K →+* L)

variable [Fintype I] [Fintype J] [Fintype U] {w : J → U → K}
open Module

variable {D : Type} [Fintype D] {r : U → I → K} {f : I → D → K}
    {ι : K →+* Resid p}

variable {k : ℕ} {z : Fin k × I → Fin (k+1) × I → K} {δ : Fin k × I → K}

variable {ξ : L →+* Resid p}

variable [Fintype K] [Fintype L]

omit [Fintype I] in
theorem chi_equiv [DecidableEq K] [DecidableEq L] (e : K ≃+* L) (x : K) :
    chi (e x) = chi x := by
  have hs : IsSquare (e x) ↔ IsSquare x := by
    refine ⟨fun h => ?_,IsSquare.map e⟩
    simpa using h.map e.symm
  simp [chi,quadraticChar_apply,quadraticCharFun,hs]

theorem orbit_move (e : K ≃+* L) (ψ : AddChar K ℂ) (φ : AddChar L ℂ)
    (he : ∀ x, φ (e x) = ψ x) (b : J → K) (a : I → K) :
    orbit φ (rows e.toRingHom v) (e ∘ b) (e ∘ a) = orbit ψ v b a := by
  symm
  apply Fintype.sum_equiv (Equiv.piCongrRight (fun _ => e.toEquiv))
  intro x
  have ha : (e ∘ a) ⬝ᵥ (e ∘ x) = e (a ⬝ᵥ x) := by simp [dotProduct]
  change term ψ v b a x = term φ _ _ _ (e ∘ x)
  rw [term,term,ha,he,shade,shade]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  have h : ((e ∘ b) + Matrix.of (rows e.toRingHom v) *ᵥ (e ∘ x)) j =
      e ((b+Matrix.of v *ᵥ x) j) := by
    simp [mulVec,dotProduct,rows]
  rw [h,chi_equiv]

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

variable {k l : ℕ}

theorem match_ff (p : ℕ) [Fact p.Prime] (hd : 0 < d) (hk : 0 < k)
    (hn : 0 < n) (hm : 0 < m) (he : d*n = k*m) :
    ∃ e : FF p d n ≃+* FF p k m, (∀ x, jet p k m (e x) = jet p d n x) ∧
      ∀ x, psi p k m (e x) = psi p d n x := by
  have hs : FqSubfield p d n = FqSubfield p k m := by
    ext x;rw [fixed_field hd hn,fixed_field hk hm,he]
  let e : FF p d n ≃+* FF p k m :=
    { Subfield.inclusion hs.le with
      invFun := Subfield.inclusion hs.ge
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e,fun _ => rfl,fun x => ?_⟩
  have ht : fqTrace p k m (e x) = fqTrace p d n x := by
    apply (algebraMap (ZMod p) (Pool p)).injective
    rw [algebraMap_fqTrace,algebraMap_fqTrace,max_eq_right (show 1 ≤ d from hd),max_eq_right (show 1 ≤ n from hn),
      max_eq_right (show 1 ≤ k from hk),max_eq_right (show 1 ≤ m from hm),he];rfl
  rw [psi_apply,psi_apply,EvalSum.add,EvalSum.add,canonicalAddChar_apply,
    canonicalAddChar_apply,ht]

theorem source_stair (hd : 0 < d) (hl : 0 < l) (hn : 0 < n)
    (v : J → I → FF p d 1) (b : J → FF p d 1) (a : I → FF p d 1) :
    source (rows (stair p hd hl) v) (stair p hd hl ∘ b) (stair p hd hl ∘ a) n =
      source v b a (l*n) := by
  obtain ⟨e,he,hψ⟩ := match_ff p hd (Nat.mul_pos hd hl) (Nat.mul_pos hl hn) hn
    (Nat.mul_assoc ..).symm
  have hf (x : FF p d 1) : fqSubfieldIncl p (d*l) n (stair p hd hl x) =
      e (fqSubfieldIncl p d (l*n) x) :=
    (jet p (d*l) n).injective (by rw [he];rfl)
  rw [source,source,flight,flight]
  congr 1
  refine Eq.trans ?_ (orbit_move e _ _ hψ (v:=rows (fqSubfieldIncl p d (l*n)) v)
    (fqSubfieldIncl p d (l*n) ∘ b) (fqSubfieldIncl p d (l*n) ∘ a))
  congr 1
  · exact funext fun j => funext fun i => hf (v j i)
  · exact funext fun j => hf (b j)
  exact funext fun i => hf (a i)

end Glass

end Forms

end TgfqtLongProof.Polar
end

noncomputable section
open Finset Filter Dwork
open scoped Classical
namespace TgfqtLongProof.Polar

variable {p : ℕ} [Fact p.Prime]

namespace Forms
open MvPolynomial
variable {I J U : Type}

namespace Glass
open EvalSum Crystalline
variable {d n m : ℕ}

open Matrix Family
variable [Fintype I] [Fintype J] [Fintype U]
variable {v : J → I → FF p d 1} {w : J → U → FF p d 1}
variable {b c : J → FF p d 1} {a : I → FF p d 1}

variable {k l : ℕ}

open Sign

theorem root_up (p d l i k n : ℕ) :
    (rootScale (p^(d*l)) i ^ k * (((p^(d*l):ℕ):ℝ) * rootScale (p^(d*l)) i))^n =
      (rootScale (p^d) i ^ k * (((p^d:ℕ):ℝ) * rootScale (p^d) i))^(l*n) := by
  rw [pow_mul p,rootScale_pow,Nat.cast_pow,← pow_mul _ l k,mul_comm l k,pow_mul,
    pow_mul _ l n,mul_pow _ _ l,mul_pow _ _ l]

theorem boost [Nonempty I] (ho : Odd p) (hd : 0 < d)
    (hj : Fintype.card I < Fintype.card J) (h : Sound (subFF p d 1) v a) (b : J → FF p d 1)
    {z : Fin m → ℂ} (hz : ∀ n, 0 < n → source v b a n = Euler.tracePow z n) :
    Amplified z (rootScale (p^d) (Fintype.card I))
      (((p^d:ℕ):ℝ)*rootScale (p^d) (Fintype.card I)) := by
  intro k hk
  obtain _|k := k
  · omega
  have hk' : 0 < k := by omega
  obtain ⟨l,hl,y,c,g⟩ := rig_finite hd h hk'
  have hv : covers (rows (stair p hd hl) v) := (carry_span _).mpr h.hit
  obtain ⟨t,⟨_,u,_,w,hw⟩,ht⟩ := rig_bound ho (Nat.mul_pos hd hl) hk' hj hv g
    (stair p hd hl ∘ b)
  refine ⟨l,hl,u,w,((2*p:ℝ)^Fintype.card I)^k,fun n hn => ?_⟩
  have hb := ht n hn
  rw [source_stair hd hl hn,hz _ (Nat.mul_pos hl hn),hw _ hn,root_up] at hb
  exact hb

theorem sharp (ho : Odd p) (hd : 0 < d) (hn : 0 < n)
    (hj : Fintype.card I < Fintype.card J) (h : Sound (subFF p d 1) v a) (b : J → FF p d 1) :
    ‖flight v b a n‖ ≤ ((Fintype.card J).choose (Fintype.card J-Fintype.card I) : ℝ) *
      rootScale (p^(d*n)) (Fintype.card I) := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    simp only [Fintype.card_eq_zero_iff.mpr hi,Nat.sub_zero,Nat.choose_self,Nat.cast_one,
      rootScale,pow_zero,mul_one]
    rw [flight,orbit,Fintype.sum_unique]
    exact term_norm _ _ _ _
  | inr hi =>
    obtain ⟨l,hl,z,hz⟩ := source_powers ho hd hj h.lift h.hit h.phase b
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have ht := trace_bound (by unfold rootScale;positivity) (by unfold rootScale;positivity)
      (boost ho hd hj h b hz) n
    rw [← hz _ hn,source,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Fintype.card_fin] at ht
    rw [pow_mul,rootScale_pow]
    exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by unfold rootScale;positivity))

end Glass

end Forms

end TgfqtLongProof.Polar
end
