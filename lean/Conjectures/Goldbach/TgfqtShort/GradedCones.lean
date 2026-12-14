import Mathlib

/-
Graded cone algebras and systems of parameters.

We bound the dimension in each degree by counting lattice points. A coherent
subdivision assigns each point to a cell, with one side of each shared facet
removed. This gives an exact Hilbert function. Comparing dimensions then
upgrades generation by homogeneous lifts to a free module decomposition.
-/

noncomputable section
namespace TgfqtShortProof

open Finset
open scoped Classical BigOperators
open Module

namespace HilbertStep

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

structure Grading (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  layer : ℕ → Submodule k A
  finite : ∀ n, Module.Finite k (layer n)
  cut : ℕ → A →ₗ[k] A
  lands : ∀ n x, cut n x ∈ layer n
  fixed : ∀ {n x}, x ∈ layer n → cut n x = x
  total : ∀ x, ∃ s : Finset ℕ, (∑ n ∈ s, cut n x) = x
  mul_mem : ∀ {n x y}, x ∈ layer 1 → y ∈ layer n → x*y ∈ layer (n+1)
  constant : ∀ {x}, x ∈ layer 1 → ∀ y, cut 0 (x*y) = 0
  shift : ∀ {x}, x ∈ layer 1 → ∀ n y, cut (n+1) (x*y) = x * cut n y

variable (G : Grading k A) {S : Set A} {x : A}

def imageLayer (J : Ideal A) (n : ℕ) : Submodule k (A ⧸ J) :=
  (G.layer n).map (Ideal.Quotient.mkₐ k J).toLinearMap

instance imageFinite (J : Ideal A) (n : ℕ) : Module.Finite k (imageLayer G J n) := by
  let _ := G.finite n
  unfold imageLayer
  infer_instance

def size (S : Set A) (n : ℕ) : ℕ := finrank k (imageLayer G (Ideal.span S) n)

theorem mem_imageLayer {J : Ideal A} {n : ℕ} {z : A ⧸ J} :
    z ∈ imageLayer G J n ↔ ∃ x ∈ G.layer n, Ideal.Quotient.mk J x = z := Iff.rfl

theorem cut_mem (hS : S ⊆ G.layer 1) (hx : x ∈ Ideal.span S) (n : ℕ) :
    G.cut n x ∈ Ideal.span S := by
  have h : ∀ r, G.cut n (r*x) ∈ Ideal.span S := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro r
      rw [mul_comm]
      cases n with
      | zero => rw [G.constant (hS hy)]; exact Ideal.zero_mem _
      | succ n =>
        rw [G.shift (hS hy)]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span hy)
    | zero =>
      intro r
      rw [mul_zero,map_zero]
      exact Ideal.zero_mem _
    | add y z _ _ hy hz =>
      intro r
      rw [mul_add,map_add]
      exact Ideal.add_mem _ (hy r) (hz r)
    | smul b y _ hy =>
      intro r
      rw [smul_eq_mul,← mul_assoc]
      exact hy _
  simpa using h 1

theorem cut_iff (hS : S ⊆ G.layer 1) :
    x ∈ Ideal.span S ↔ ∀ n, G.cut n x ∈ Ideal.span S := by
  refine ⟨fun hx => cut_mem G hS hx, fun h => ?_⟩
  obtain ⟨s,hs⟩ := G.total x
  rw [← hs]
  exact (Ideal.span S).sum_mem fun i _ => h i

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable (G : Grading k A) {S T : Set A} {x : A}

def project {I J : Ideal A} (h : I ≤ J) (n : ℕ) :
    imageLayer G I n →ₗ[k] (A ⧸ J) :=
  (Ideal.Quotient.factorₐ k h).toLinearMap.domRestrict (imageLayer G I n)

theorem project_apply {I J : Ideal A} (h : I ≤ J) {n : ℕ} {u : imageLayer G I n}
    {y : A} (he : Ideal.Quotient.mk I y = u.val) :
    project G h n u = Ideal.Quotient.mk J y := by
  change Ideal.Quotient.factor h u.val = _
  rw [← he, Ideal.Quotient.factor_mk]

theorem project_range {I J : Ideal A} (h : I ≤ J) (n : ℕ) :
    LinearMap.range (project G h n) = imageLayer G J n := by
  ext z
  rw [LinearMap.mem_range, mem_imageLayer]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨y,hy,he⟩ := (mem_imageLayer G).mp u.property
    exact ⟨y,hy,(project_apply G h he).symm⟩
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨_,(mem_imageLayer G).mpr ⟨y,hy,rfl⟩⟩, ?_⟩
    exact project_apply G h (y:=y) rfl

theorem antitone {s t : Set A} (h : Ideal.span s ≤ Ideal.span t) :
    size G t ≤ size G s := by
  intro n
  unfold size
  rw [← project_range G h]
  exact (project G h n).finrank_range_le

theorem size_empty (n : ℕ) : size G ∅ n = finrank k (G.layer n) := by
  unfold size imageLayer
  rw [Ideal.span_empty,← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro a b h
  change Ideal.Quotient.mk (⊥ : Ideal A) a.val = Ideal.Quotient.mk (⊥ : Ideal A) b.val at h
  exact Subtype.ext (sub_eq_zero.mp (Ideal.Quotient.eq.mp h))

theorem size_zero (hS : S ⊆ G.layer 1) (hx : x ∈ G.layer 1) :
    size G (insert x S) 0 = size G S 0 := by
  let h : Ideal.span S ≤ Ideal.span (insert x S) := Ideal.span_mono (Set.subset_insert _ _)
  unfold size
  rw [← project_range G h]
  apply LinearMap.finrank_range_of_inj
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr ?_
  intro z hz
  obtain ⟨y,hy,he⟩ := (mem_imageLayer G).mp z.property
  rw [LinearMap.mem_ker,project_apply G h he,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_insert] at hz
  obtain ⟨a,b,hb,rfl⟩ := hz
  have hm := G.fixed hy
  rw [map_add,mul_comm a,G.constant hx,zero_add] at hm
  rw [Submodule.mem_bot]
  apply Subtype.ext
  change z.val = 0
  rw [← he,Ideal.Quotient.eq_zero_iff_mem,mul_comm a,← hm]
  exact cut_mem G hS hb 0

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable (G : Grading k A) {S T : Set A} {x : A}

def action (I : Ideal A) (hx : x ∈ G.layer 1) (n : ℕ) :
    imageLayer G I n →ₗ[k] imageLayer G I (n+1) := by
  let t := ((LinearMap.mulLeft k (Ideal.Quotient.mk I x)).domRestrict (imageLayer G I n))
  refine t.codRestrict _ fun y => ?_
  obtain ⟨z,hz,he⟩ := (mem_imageLayer G).mp y.property
  refine (mem_imageLayer G).mpr ⟨x*z,G.mul_mem hx hz,?_⟩
  change _ = Ideal.Quotient.mk I x * y.val
  rw [map_mul,he]

theorem action_value {I : Ideal A} (hx : x ∈ G.layer 1) {n : ℕ} (z : imageLayer G I n) :
    (action G I hx n z).val = Ideal.Quotient.mk I x * z.val := rfl

theorem inclusion (S : Set A) (x : A) : Ideal.span S ≤ Ideal.span (insert x S) :=
  Ideal.span_mono (Set.subset_insert _ _)

theorem exact_step (hS : S ⊆ G.layer 1) (hx : x ∈ G.layer 1) (n : ℕ) :
    LinearMap.ker (project G (inclusion S x) (n+1)) =
      LinearMap.range (action G (Ideal.span S) hx n) := by
  ext z
  obtain ⟨y,hy,he⟩ := (mem_imageLayer G).mp z.property
  rw [LinearMap.mem_ker,project_apply G _ he,Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_insert,LinearMap.mem_range]
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    have hu := G.fixed hy
    rw [map_add,mul_comm a,G.shift hx] at hu
    refine ⟨⟨_,(mem_imageLayer G).mpr ⟨G.cut n a,G.lands n _,rfl⟩⟩,?_⟩
    apply Subtype.ext
    rw [action_value,← he,mul_comm a,← hu]
    rw [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr (cut_mem G hS hb _),add_zero]
  · rintro ⟨w,hw⟩
    obtain ⟨a,_,ha⟩ := (mem_imageLayer G).mp w.property
    have hm := congrArg Subtype.val hw
    rw [action_value,← ha,← he,← map_mul] at hm
    refine ⟨a,y-x*a,Ideal.Quotient.eq.mp hm.symm,?_⟩
    ring

theorem size_step (hS : S ⊆ G.layer 1) (hx : x ∈ G.layer 1) (n : ℕ) :
    size G (insert x S) (n+1) + finrank k (LinearMap.range (action G (Ideal.span S) hx n)) =
      size G S (n+1) := by
  have h := (project G (inclusion S x) (n+1)).finrank_range_add_finrank_ker
  rw [project_range,exact_step G hS hx] at h
  exact h

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable (G : Grading k A) {S T : Set A} {x : A}

def acc (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range (n+1), a i

theorem acc_zero (a : ℕ → ℕ) : acc a 0 = a 0 := by simp [acc]

theorem acc_succ (a : ℕ → ℕ) (n : ℕ) : acc a (n+1) = acc a n + a (n+1) :=
  sum_range_succ _ _

theorem acc_mono {a b : ℕ → ℕ} (h : a ≤ b) : acc a ≤ acc b :=
  fun _ => sum_le_sum fun i _ => h i

theorem iterate_mono {a b : ℕ → ℕ} (r : ℕ) (h : a ≤ b) : acc^[r] a ≤ acc^[r] b := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact acc_mono ih

theorem acc_inj : Function.Injective acc := by
  intro a b h
  funext i
  cases i with
  | zero => rw [← acc_zero a,h,acc_zero]
  | succ i =>
    have he := congrFun h (i+1)
    rw [acc_succ,acc_succ,congrFun h i] at he
    exact Nat.add_left_cancel he

theorem size_le (hS : S ⊆ G.layer 1) (hx : x ∈ G.layer 1) :
    size G S ≤ acc (size G (insert x S)) := by
  intro n
  induction n with
  | zero => rw [acc_zero,size_zero G hS hx]
  | succ n ih =>
    have he := size_step G hS hx n
    have hm : finrank k (LinearMap.range (action G (Ideal.span S) hx n)) ≤ size G S n :=
      LinearMap.finrank_range_le _
    rw [acc_succ,← he,add_comm (size G (insert x S) (n+1))]
    exact Nat.add_le_add_right (hm.trans ih) _

theorem reg_of_eq (hS : S ⊆ G.layer 1) (hx : x ∈ G.layer 1)
    (h : size G S = acc (size G (insert x S))) :
    IsSMulRegular (A ⧸ Ideal.span S) x := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro y hy
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,← map_mul,
    Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem,cut_iff G hS]
  intro n
  let F := action G (Ideal.span S) hx n
  have he := size_step G hS hx n
  rw [congrFun h (n+1),acc_succ,← congrFun h n] at he
  have hk : finrank k (LinearMap.ker F) = 0 := by
    have hw : finrank k (LinearMap.range F) + finrank k (LinearMap.ker F) = size G S n :=
      F.finrank_range_add_finrank_ker
    change size G (insert x S) (n+1) + finrank k (LinearMap.range F) = _ at he
    omega
  let t : imageLayer G (Ideal.span S) n :=
    ⟨_,(mem_imageLayer G).mpr ⟨G.cut n z,G.lands _ _,rfl⟩⟩
  have ht : t ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ (G.cut n z) = 0
    rw [←map_mul,← G.shift hx,Ideal.Quotient.eq_zero_iff_mem]
    exact cut_mem G hS hy _
  rw [Submodule.finrank_eq_zero.mp hk,Submodule.mem_bot] at ht
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val ht)

theorem eq_of_reg (hS : S ⊆ G.layer 1) (hx : x ∈ G.layer 1)
    (h : IsSMulRegular (A ⧸ Ideal.span S) x) :
    size G S = acc (size G (insert x S)) := by
  funext n
  induction n with
  | zero => rw [acc_zero,size_zero G hS hx]
  | succ n ih =>
    have hi : Function.Injective (action G (Ideal.span S) hx n) := by
      intro u v he
      apply Subtype.ext
      apply h
      simp only [Algebra.smul_def,Ideal.Quotient.algebraMap_eq]
      exact congrArg Subtype.val he
    have he := size_step G hS hx n
    rw [LinearMap.finrank_range_of_inj hi] at he
    rw [acc_succ,← ih,Nat.add_comm (size G S n)]
    exact he.symm

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable (G : Grading k A) {S : Set A}

def members (l : List A) : Set A := {x | x ∈ l}

omit [CommRing A] in
theorem members_nil : members ([] : List A) = ∅ := by ext; simp [members]

omit [CommRing A] in
theorem members_cons (x : A) (l : List A) : members (x :: l) = insert x (members l) := by
  ext
  simp [members]

omit [CommRing A] in
theorem members_append (l r : List A) : members (l ++ r) = members l ∪ members r := by
  ext
  simp [members]

theorem list_lower (l : List A) (hl : members l ⊆ G.layer 1) :
    (fun n => finrank k (G.layer n)) ≤ acc^[l.length] (size G (members l)) := by
  induction l with
  | nil =>
    rw [members_nil]
    exact fun n => (size_empty G n).ge
  | cons x l ih =>
    rw [members_cons] at hl ⊢
    obtain ⟨hx,hs⟩ := Set.insert_subset_iff.mp hl
    rw [List.length_cons, Function.iterate_succ_apply]
    exact (ih hs).trans (iterate_mono _ (size_le G hs hx))

theorem numerical {l : List A} {b : ℕ → ℕ} (hl : members l ⊆ G.layer 1)
    (h : (fun n => finrank k (G.layer n)) = acc^[l.length] b)
    (hb : size G (members l) ≤ b) : size G (members l) = b := by
  have hw := list_lower G l hl
  rw [h] at hw
  exact acc_inj.iterate _ (le_antisymm (iterate_mono _ hb) hw)

theorem remove_one {x : A} {l : List A} {b : ℕ → ℕ}
    (hl : members l ⊆ G.layer 1) (hx : x ∈ G.layer 1)
    (h : (fun n => finrank k (G.layer n)) = acc^[l.length+1] b)
    (hb : size G (insert x (members l)) ≤ b) :
    IsSMulRegular (A ⧸ Ideal.span (members l)) x ∧ size G (members l) = acc b := by
  have hle := (size_le G hl hx).trans (acc_mono hb)
  rw [Function.iterate_succ_apply] at h
  have hh := numerical G hl h hle
  refine ⟨reg_of_eq G hl hx ?_,hh⟩
  exact le_antisymm (size_le G hl hx) ((acc_mono hb).trans_eq hh.symm)

end

/- Cut the graded algebra one homogeneous element at a time. -/

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable [IsNoetherianRing A] [Infinite k]

theorem regular_choice (I : Ideal A) (W : Submodule k A) {x : A}
    (hx : IsSMulRegular (A ⧸ I) x) (h : x ∈ (Ideal.span (W : Set A)).radical) :
    ∃ y ∈ W, IsSMulRegular (A ⧸ I) y := by
  let T := associatedPrimes A (A ⧸ I)
  have hT (z : A) : IsSMulRegular (A ⧸ I) z ↔ ∀ P ∈ T, z ∉ P := by
    have hv : z ∈ (⋃ P ∈ T, (P : Set A)) ↔ ¬IsSMulRegular (A ⧸ I) z := by
      unfold T
      rw [biUnion_associatedPrimes_eq_compl_regular]
      rfl
    simp only [Set.mem_iUnion,SetLike.mem_coe] at hv
    simpa using not_congr hv.symm
  have : Finite T := (associatedPrimes.finite A (A ⧸ I)).to_subtype
  let p (P : T) : Submodule k W :=
    (P.val.restrictScalars k).comap W.subtype
  have hne (P : T) : p P ≠ ⊤ := by
    intro he
    have hw : Ideal.span (W : Set A) ≤ P.val := by
      refine Ideal.span_le.mpr ?_
      intro z hz
      have hmem : (⟨z,hz⟩ : W) ∈ p P := by rw [he]; exact Submodule.mem_top
      exact hmem
    have hp : P.val.IsPrime := (AssociatedPrimes.mem_iff.mp P.property).isPrime
    exact (hT _).mp hx P P.property ((Ideal.radical_mono hw h) |> fun ht => hp.radical ▸ ht)
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hne
  exact ⟨z,z.property,(hT _).mpr (fun P hP => hz ⟨P,hP⟩)⟩

variable (G : Grading k A) {x : A}

theorem exchange {l : List A} {b : ℕ → ℕ} (hl : members l ⊆ G.layer 1) (hx : x ∈ G.layer 1)
    (h : (fun n => finrank k (G.layer n)) = acc^[l.length+1] b)
    (hb : size G (insert x (members l)) ≤ b)
    (W : Submodule k A) (hw : W ≤ G.layer 1) (hr : x ∈ (Ideal.span (W : Set A)).radical) :
    ∃ y ∈ W, size G (insert y (members l)) = b := by
  obtain ⟨hf,he⟩ := remove_one G hl hx h hb
  obtain ⟨y,hy,hm⟩ := regular_choice _ W hf hr
  exact ⟨y,hy,acc_inj ((eq_of_reg G hl (hw hy) hm).symm.trans he)⟩

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable [IsNoetherianRing A] [Infinite k] (G : Grading k A)

theorem rotate (W : Submodule k A) (hw : W ≤ G.layer 1)
    {b : ℕ → ℕ} (l r : List A) (hl : members l ⊆ G.layer 1)
    (hr : members r ⊆ W)
    (hx : members l ⊆ (Ideal.span (W : Set A)).radical)
    (h : (fun n => finrank k (G.layer n)) = acc^[(l++r).length] b)
    (hb : size G (members (l++r)) ≤ b) :
    size G (W : Set A) ≤ b := by
  induction l generalizing r with
  | nil =>
    simp only [List.nil_append] at hb
    exact (antitone G (Ideal.span_mono hr)).trans hb
  | cons x l ih =>
    rw [members_cons] at hl hx
    obtain ⟨hx',hl'⟩ := Set.insert_subset_iff.mp hl
    obtain ⟨hx1,hx2⟩ := Set.insert_subset_iff.mp hx
    rw [List.cons_append,List.length_cons] at h
    rw [List.cons_append,members_cons] at hb
    have htt : members (l++r) ⊆ G.layer 1 := by
      rw [members_append]
      exact Set.union_subset hl' (hr.trans (show (W:Set A) ⊆ _ from hw))
    obtain ⟨y,hy,he⟩ := exchange G htt hx' h hb W hw hx1
    refine ih (y::r) hl' ?_ hx2 ?_ ?_
    · rw [members_cons]
      exact Set.insert_subset_iff.mpr ⟨hy,hr⟩
    · rwa [List.length_append,List.length_cons,← Nat.add_assoc,← List.length_append]
    · rw [members_append,members_cons,Set.union_insert,← members_append]
      exact he.le

theorem transfer {b : ℕ → ℕ} (l : List A) (hl : members l ⊆ G.layer 1)
    (h : (fun n => finrank k (G.layer n)) = acc^[l.length] b)
    (hb : size G (members l) ≤ b) (t : List A) (ht : members t ⊆ G.layer 1)
    (he : t.length = l.length) (hx : members l ⊆ (Ideal.span (members t)).radical) :
    size G (members t) = b := by
  let W := Submodule.span k (members t)
  have hw : W ≤ G.layer 1 := Submodule.span_le.mpr ht
  have hW : Ideal.span (W : Set A) = Ideal.span (members t) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      have ht' : W ≤ (Ideal.span (members t)).restrictScalars k :=
        Submodule.span_le.mpr (fun _ h => Ideal.subset_span h)
      exact ht'
    · exact Ideal.span_mono Submodule.subset_span
  refine numerical G ht (he.symm ▸ h) ?_
  refine (antitone G (le_of_eq hW)).trans ?_
  exact rotate G W hw l [] hl (by simp [members]) (by rwa [hW])
    (by simpa using h) (by simpa using hb)

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {M : Type} (B : Basis M k A) (w : M → ℕ)

def slice (n : ℕ) : Submodule k A :=
  Submodule.span k (Set.range fun i : {i // w i = n} => B i.val)

theorem count_slice (n : ℕ) [Fintype {i // w i = n}] :
    finrank k (slice B w n) = Fintype.card {i // w i = n} :=
  finrank_span_eq_card (B.linearIndependent.comp _ Subtype.val_injective)

theorem slice_basic {i : M} {n : ℕ} (hi : w i = n) : B i ∈ slice B w n :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem span_all (a : A) : a ∈ Submodule.span k (Set.range B) := by
  rw [B.span_eq]; exact Submodule.mem_top

def truncate (n : ℕ) : A →ₗ[k] A :=
  B.constr k (fun i => if w i = n then B i else 0)

theorem trunc_basis (n : ℕ) (i : M) : truncate B w n (B i) = if w i = n then B i else 0 :=
  B.constr_basis _ _ _

theorem trunc_fixed {n : ℕ} {a : A} (ha : a ∈ slice B w n) : truncate B w n a = a := by
  unfold slice at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [trunc_basis, ite_eq_left i.property]
  | zero => rw [map_zero]
  | add _ _ _ _ hx hy => rw [map_add,hx,hy]
  | smul _ _ _ hx => rw [map_smul,hx]

theorem trunc_lands (n : ℕ) (a : A) : truncate B w n a ∈ slice B w n := by
  induction span_all B a using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    rw [trunc_basis]
    split
    · next h => exact slice_basic B w h
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem trunc_all (a : A) : ∃ s : Finset ℕ, ∑ n ∈ s, truncate B w n a = a := by
  let S := (B.repr a).support
  refine ⟨S.image w,?_⟩
  have he : (∑ i ∈ S, (B.repr a) i • B i) = a := B.linearCombination_repr a
  conv_lhs => rw [← he]
  simp_rw [map_sum, map_smul,trunc_basis,smul_ite,smul_zero]
  rw [sum_comm]
  exact (Finset.sum_congr rfl fun i hi => by rw [sum_ite_eq,ite_eq_left
    (show w i ∈ S.image w from mem_image_of_mem _ hi)]).trans he

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {M : Type} [AddCommMonoid M] (k : Type) [Field k] (w : M →+ ℕ)

def mon : Basis M k (AddMonoidAlgebra k M) :=
  Basis.ofRepr (AddMonoidAlgebra.coeffLinearEquiv k)

omit [AddCommMonoid M] in
theorem mon_eq (i : M) : mon k i = AddMonoidAlgebra.single i (1:k) := rfl

theorem mon_mul (i j : M) : mon k i * mon k j = mon k (i+j) := by
  simp [mon_eq,AddMonoidAlgebra.single_mul_single]

theorem mon_zero : mon k (0:M) = 1 := rfl

variable {k} {w}

theorem slice_mul {a b : AddMonoidAlgebra k M} {j n : ℕ}
    (ha : a ∈ slice (mon k) w j) (hb : b ∈ slice (mon k) w n) :
    a*b ∈ slice (mon k) w (j+n) := by
  unfold slice at ha hb
  induction ha, hb using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨l,rfl⟩ := hy
    rw [mon_mul]
    exact slice_basic _ _ ((map_add w _ _).trans (congrArg₂ (·+·) i.property l.property))
  | zero_left _ _ =>
    rw [zero_mul]; exact Submodule.zero_mem _
  | zero_right _ _ =>
    rw [mul_zero]; exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ hx hy =>
    rw [add_mul]; exact Submodule.add_mem _ hx hy
  | add_right _ _ _ _ _ _ hx hy =>
    rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul_left _ _ _ _ _ hx =>
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | smul_right _ _ _ _ _ hx =>
    rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem slice_proj {a : AddMonoidAlgebra k M} {j : ℕ}
    (ha : a ∈ slice (mon k) w j) (n : ℕ) :
    truncate (mon k) w n a = if j = n then a else 0 := by
  unfold slice at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    rw [trunc_basis,i.property]
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [map_add,hx,hy]
    split <;> simp
  | smul _ _ _ hx =>
    rw [map_smul,hx]
    split <;> simp

theorem cut_mul {a : AddMonoidAlgebra k M} (ha : a ∈ slice (mon k) w 1)
    (n : ℕ) (y : AddMonoidAlgebra k M) :
    truncate (mon k) w n (a*y) = if n=0 then 0 else a * truncate (mon k) w (n-1) y := by
  induction span_all (mon k) y using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    have hj := slice_basic (mon (M:=M) k) w (i:=j) (n:=w j) rfl
    have hm := slice_mul (M:=M) (k:=k) (w:=w) (a:=a) (b:=mon k j) (j:=1) (n:=w j) ha hj
    have ht := slice_proj (M:=M) (k:=k) (w:=w) (a:=a*mon k j) (j:=1+w j) hm n
    rw [ht,trunc_basis]
    cases n with
    | zero => rw [ite_eq_right (by omega : ¬ 1 + w j = 0),ite_eq_left rfl]
    | succ n =>
      rw [Nat.add_comm 1,ite_eq_right (Nat.succ_ne_zero _),
        Nat.add_sub_cancel, mul_ite,mul_zero]
      simp only [Nat.add_right_cancel_iff]
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [mul_add,map_add,hx,hy,map_add,mul_add]
    split <;> simp
  | smul _ _ _ hx =>
    rw [mul_smul_comm,map_smul,hx,map_smul,mul_smul_comm]
    split <;> simp

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {M : Type} [AddCommMonoid M] (k : Type) [Field k] (w : M →+ ℕ)

structure Thin (w : M →+ ℕ) : Prop where
  small : ∀ n : ℕ, Finite {i // w i = n}

def Thin.grading (hw : Thin w) : Grading k (AddMonoidAlgebra k M) where
  layer := slice (mon (M:=M) k) w
  finite n := by
    have := hw.small n
    exact Module.Finite.span_of_finite k (Set.finite_range (fun i : {i // w i = n} => mon k i.val))
  cut := truncate (mon (M:=M) k) w
  lands := trunc_lands (mon (M:=M) k) w
  fixed := trunc_fixed (mon (M:=M) k) w
  total := trunc_all (mon (M:=M) k) w
  mul_mem := fun {n a b} ha hb => by
    rw [Nat.add_comm]
    exact slice_mul (w:=w) (k:=k) (a:=a) (b:=b) (j:=1) (n:=n) ha hb
  constant := fun {a} ha b => by rw [cut_mul (w:=w) (k:=k) (a:=a) ha,ite_eq_left rfl]
  shift := fun {a} ha n b => by
    rw [cut_mul (w:=w) (k:=k) (a:=a) ha,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]

theorem grade_rank (hw : Thin w) (n : ℕ) :
    finrank k ((hw.grading k w).layer n) = Nat.card {i // w i = n} := by
  let _ := @Fintype.ofFinite _ (hw.small n)
  rw [Nat.card_eq_fintype_card]
  exact count_slice (mon (M:=M) k) w n

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B : Type} [Fintype I] (b : B → ℕ)

abbrev Frame (I B : Type) := (I → ℕ) × B

def level (a : Frame I B) := (∑ i, a.1 i) + b a.2

abbrev Shell (I : Type) [Fintype I] (b : B → ℕ) (n : ℕ) :=
  {a : Frame I B // level b a = n}

def content (n : ℕ) := Nat.card {v // b v = n}

theorem shell_finite [Finite B] (I : Type) [Fintype I] (n : ℕ) : Finite (Shell I b n) := by
  have h (s : Shell I b n) (i : I) : s.val.1 i < n+1 := by
    have hv := s.property
    unfold level at hv
    have hi : s.val.1 i ≤ ∑ j, s.val.1 j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  let f : Shell I b n → (I → Fin (n+1)) × B :=
    fun s => (fun i => ⟨s.val.1 i,h s i⟩,s.val.2)
  refine Finite.of_injective f ?_
  intro s t he
  have h₂ := congrArg Prod.snd he
  exact Subtype.ext (Prod.ext (funext fun i => congrArg Fin.val (congrFun (congrArg Prod.fst he) i))
    h₂)

def shell_option (I : Type) [Fintype I] (n : ℕ) :
    Shell (Option I) b n ≃ Σ i : Fin (n+1), Shell I b i.val where
  toFun s :=
    let a : Frame I B := (fun i => s.val.1 (some i),s.val.2)
    have he : s.val.1 none + level b a = n := by
      have h := s.property
      unfold level at h ⊢
      rw [Fintype.sum_option,add_assoc] at h
      exact h
    ⟨⟨level b a,by omega⟩,a,rfl⟩
  invFun t :=
    ⟨(fun i => i.elim (n-t.1.val) t.2.val.1,t.2.val.2), by
      rw [level,Fintype.sum_option,add_assoc]
      change n - t.1.val + level b t.2.val = n
      rw [t.2.property,Nat.sub_add_cancel (Nat.le_of_lt_succ t.1.isLt)]⟩
  left_inv s := by
    apply Subtype.ext
    refine Prod.ext (funext ?_) rfl
    rintro (_|i)
    · change n - level (I:=I) b (fun i => s.val.1 (some i),s.val.2) = s.val.1 none
      have h := s.property
      rw [level,Fintype.sum_option,add_assoc] at h
      unfold level
      dsimp
      omega
    · rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩
    change level b a = i at ha
    subst i
    rfl

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B : Type} [Fintype I] (b : B → ℕ)

def shell_empty (n : ℕ) :
    Shell PEmpty b n ≃ {z // b z = n} where
  toFun s := ⟨s.val.2,by simpa [level] using s.property⟩
  invFun z := ⟨(fun a => a.elim,z.val),by simp [level,z.property]⟩
  left_inv s := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  right_inv z := rfl

def shell_equiv {J : Type} [Fintype J] (e : I ≃ J) (n : ℕ) :
    Shell I b n ≃ Shell J b n where
  toFun s := ⟨(fun j => s.val.1 (e.symm j),s.val.2),by
    rw [level, e.symm.sum_comp s.val.1]
    exact s.property⟩
  invFun t := ⟨(fun i => t.val.1 (e i),t.val.2),by
    rw [level,e.sum_comp t.val.1]
    exact t.property⟩
  left_inv s := Subtype.ext (Prod.ext (funext fun _ => by simp) rfl)
  right_inv t := Subtype.ext (Prod.ext (funext fun _ => by simp) rfl)

theorem count_frame [Finite B] (I : Type) [Fintype I] :
    (fun n => Nat.card (Shell I b n)) = acc^[Fintype.card I] (content b) := by
  refine Fintype.induction_empty_option (P:=fun I _ =>
    (fun n => Nat.card (Shell I b n)) = acc^[Fintype.card I] (content b)) ?_ ?_ ?_ I
  · intro I J _ e ih
    let _ := Fintype.ofEquiv J e.symm
    rw [← Fintype.card_congr e,← ih]
    exact funext fun n => Nat.card_congr (shell_equiv b e.symm n)
  · rw [Fintype.card_ofIsEmpty,Function.iterate_zero_apply]
    exact funext fun n => Nat.card_congr (shell_empty b n)
  · intro I _ ih
    rw [Fintype.card_option,Function.iterate_succ_apply',← ih]
    funext n
    have h (i : Fin (n+1)) : Finite (Shell I b i.val) := shell_finite b I _
    rw [Nat.card_congr (shell_option b I n),Nat.card_sigma]
    exact Fin.sum_univ_eq_sum_range (fun i => Nat.card (Shell I b i)) _

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B M : Type} [Fintype I] [Finite B] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ}

structure Indexing (I : Type) [Fintype I] (b : B → ℕ) (w : M →+ ℕ) where
  equiv : Frame I B ≃ M
  deg : ∀ z : Frame I B, w (equiv z) = level b z

variable (E : Indexing I b w)

def Indexing.part (n : ℕ) : Shell I b n ≃ {m // w m = n} :=
  E.equiv.subtypeEquiv (fun z => by rw [E.deg])

theorem Indexing.thin (E : Indexing I b w) : Thin w :=
  ⟨fun n => by
    have := shell_finite b I n
    exact Finite.of_equiv _ (E.part n)⟩

theorem Indexing.count (E : Indexing I b w) (k : Type) [Field k] :
    (fun n => finrank k ((E.thin.grading k w).layer n)) =
      acc^[Fintype.card I] (content b) := by
  rw [← count_frame b I]
  refine funext fun n => (grade_rank k w E.thin n).trans ?_
  exact (Nat.card_congr (E.part n)).symm

omit [CommRing A] in
theorem ordered_list (f : I → A) :
    ∃ l : List A, l.length = Fintype.card I ∧ members l = Set.range f := by
  refine ⟨(univ : Finset I).toList.map f,by simp,?_⟩
  ext
  simp [members]

theorem by_index [IsNoetherianRing A] [Infinite k] (G : Grading k A) {d : ℕ → ℕ}
    (f g : I → A) (hf : ∀ i, f i ∈ G.layer 1) (hg : ∀ i, g i ∈ G.layer 1)
    (h : (fun n => finrank k (G.layer n)) = acc^[Fintype.card I] d)
    (hb : size G (Set.range f) ≤ d)
    (hx : ∀ i, f i ∈ (Ideal.span (Set.range g)).radical) : size G (Set.range g) = d := by
  obtain ⟨l,hl,he⟩ := ordered_list f
  obtain ⟨r,hr,he'⟩ := ordered_list g
  rw [← he']
  refine transfer G l ?_ (by rwa [hl]) (by rwa [he]) r ?_ (hr.trans hl.symm) ?_
  · rw [he]; exact Set.range_subset_iff.mpr hf
  · rw [he']; exact Set.range_subset_iff.mpr hg
  · rw [he,he']; exact Set.range_subset_iff.mpr hx

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {B M : Type} [Finite B] {b : B → ℕ}

theorem span_part {V : Type} [AddCommGroup V] [Module k V] [Finite M]
    (v : M → V) (h : finrank k (Submodule.span k (Set.range v)) = Nat.card B) :
    ∃ r : B → M, Submodule.span k (Set.range (v ∘ r)) = Submodule.span k (Set.range v) := by
  obtain ⟨U,i,hi,hs,hl⟩ := exists_linearIndependent' k v
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofInjective _ hi
  rw [← hs,finrank_span_eq_card hl,Nat.card_eq_fintype_card] at h
  let e : B ≃ U := Fintype.equivOfCardEq h.symm
  refine ⟨i ∘ e, ?_⟩
  change Submodule.span k (Set.range ((v ∘ i) ∘ e)) = _
  rw [e.surjective.range_comp,hs]

def samples (b : B → ℕ) (r : B → A) (n : ℕ) : Submodule k A :=
  Submodule.span k (Set.range fun u : {v // b v = n} => r u.val)

theorem image_samples (w : M → ℕ) (v : Basis M k A) (J : Ideal A)
    (hw : ∀ n, Finite {m // w m = n})
    (h : ∀ n, finrank k ((slice v w n).map (Ideal.Quotient.mkₐ k J).toLinearMap) = content b n) :
    ∃ r : B → M, (∀ j, w (r j) = b j) ∧ ∀ n,
      (samples b (v ∘ r) n).map (Ideal.Quotient.mkₐ k J).toLinearMap =
        (slice v w n).map (Ideal.Quotient.mkₐ k J).toLinearMap := by
  let L := (Ideal.Quotient.mkₐ k J).toLinearMap
  let u (n : ℕ) := fun i : {m // w m = n} => v i.val
  have h' (n : ℕ) : finrank k (Submodule.span k (Set.range (L ∘ u n))) =
      Nat.card {j // b j = n} := by
    rw [Set.range_comp,← Submodule.map_span]
    exact h n
  choose f hf using fun n => span_part (L ∘ u n) (h' n)
  let r : B → M := fun j => (f (b j) ⟨j,rfl⟩).val
  refine ⟨r,fun j => (f (b j) ⟨j,rfl⟩).property,fun n => ?_⟩
  have hr : (fun j : {j // b j = n} => (v ∘ r) j.val) = u n ∘ f n := by
    funext j
    obtain ⟨j,rfl⟩ := j
    rfl
  unfold samples slice
  rw [hr,Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp]
  exact hf n

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B : Type} [Fintype I] (b : B → ℕ) (f : I → A) (r : B → A)

def raised (z : Frame I B) : A := (∏ i, f i ^ z.1 i) * r z.2

def generations (n : ℕ) : Submodule k A :=
  Submodule.span k (Set.range fun z : Shell I b n => raised f r z.val)

theorem sample_le (n : ℕ) : samples (k:=k) b r n ≤ generations b f r n := by
  refine Submodule.span_mono ?_
  rintro _ ⟨j,rfl⟩
  exact ⟨⟨(0,j.val),by simp [level,j.property]⟩,by simp [raised]⟩

def step (i : I) (z : Frame I B) : Frame I B := (Pi.single i 1 + z.1,z.2)

theorem step_level (i : I) (z : Frame I B) :
    level b (step i z) = level b z + 1 := by
  simp [level,step,Pi.single_apply,sum_add_distrib, add_assoc, add_comm]

theorem step_raised (i : I) (z : Frame I B) :
    raised f r (step i z) = f i * raised f r z := by
  simp only [raised,step,Pi.add_apply,pow_add,prod_mul_distrib]
  simp [Pi.single_apply,pow_ite,mul_assoc]

theorem generate_next {n : ℕ} {y : A} (i : I)
    (hy : y ∈ generations (k:=k) b f r n) : f i * y ∈ generations (k:=k) b f r (n+1) := by
  unfold generations at hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z,rfl⟩ := h
    exact Submodule.subset_span ⟨⟨step i z.val, by rw [step_level,z.property]⟩,
      step_raised f r i z.val⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B : Type} [Fintype I] (b : B → ℕ) (f : I → A) (r : B → A)

theorem induct_frame (P : Frame I B → Prop) (base : ∀ j, P (0,j))
    (next : ∀ i z, P z → P (step i z)) (z : Frame I B) : P z := by
  obtain ⟨a,j⟩ := z
  by_cases ha : a = 0
  · rw [ha]; exact base j
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hi' : 0 < a i := Nat.pos_of_ne_zero hi
  let a' := a - Pi.single i (1 : ℕ)
  have h : step i (a',j) = (a,j) := by
    refine Prod.ext (funext fun l => ?_) rfl
    change (Pi.single i 1 : I → ℕ) l + (a l - (Pi.single i 1 : I → ℕ) l) = _
    by_cases hl : l=i
    · subst l; simp; omega
    · simp [hl]
  rw [← h]
  exact next i _ (induct_frame P base next (a',j))
termination_by level (fun _ => 0) z
decreasing_by
  rw [← h, step_level]
  exact Nat.lt_succ_self _

theorem gens_le (G : Grading k A) (hf : ∀ i, f i ∈ G.layer 1)
    (hr : ∀ j, r j ∈ G.layer (b j)) (n : ℕ) : generations b f r n ≤ G.layer n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨z,rfl⟩
  change raised f r z.val ∈ G.layer n
  have ha : ∀ x, raised f r x ∈ G.layer (level b x) := by
    apply induct_frame
    · intro j; simpa [raised,level] using hr j
    · intro i u hu; rw [step_raised,step_level]; exact G.mul_mem (hf i) hu
  simpa only [z.property] using ha z.val

theorem cut_covers (G : Grading k A) (hf : ∀ i, f i ∈ G.layer 1)
    (n : ℕ) (hi : ∀ m, m+1 = n → G.layer m ≤ generations b f r m)
    {x : A} (hx : x ∈ Ideal.span (Set.range f)) :
    G.cut n x ∈ generations (k:=k) b f r n := by
  have h : ∀ t, G.cut n (t*x) ∈ generations (k:=k) b f r n := by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      intro t
      rw [mul_comm]
      cases n with
      | zero => rw [G.constant (hf i)]; exact Submodule.zero_mem _
      | succ n =>
        rw [G.shift (hf i)]
        exact generate_next b f r i (hi n rfl (G.lands _ _))
    | zero => intro t; rw [mul_zero,map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hy hz =>
      intro t; rw [mul_add,map_add]; exact Submodule.add_mem _ (hy t) (hz t)
    | smul u y _ hy =>
      intro t; rw [smul_eq_mul,← mul_assoc]; exact hy _
  simpa using h 1

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B : Type} [Fintype I] (b : B → ℕ) (f : I → A) (r : B → A)

theorem gens_eq (G : Grading k A) (hf : ∀ i, f i ∈ G.layer 1)
    (hr : ∀ j, r j ∈ G.layer (b j))
    (he : ∀ n, (samples b r n).map (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f))).toLinearMap =
      imageLayer G (Ideal.span (Set.range f)) n) (n : ℕ) :
    generations b f r n = G.layer n := by
  have h := gens_le b f r G hf hr
  refine le_antisymm (h n) ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    let J := Ideal.span (Set.range f)
    have hq : Ideal.Quotient.mk J x ∈ imageLayer G J n := (mem_imageLayer G).mpr ⟨x,hx,rfl⟩
    rw [he n |>.symm] at hq
    obtain ⟨y,hy,hey⟩ := Submodule.mem_map.mp hq
    change Ideal.Quotient.mk J y = Ideal.Quotient.mk J x at hey
    have hy' := sample_le (k:=k) b f r n hy
    have hm := cut_covers b f r G hf n (fun m he => ih m (by omega))
      (Ideal.Quotient.eq.mp hey.symm)
    rw [G.fixed ((G.layer n).sub_mem hx (h n hy'))] at hm
    simpa using (generations (k:=k) b f r n).add_mem hm hy'

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I B : Type} [Fintype I] (b : B → ℕ) (f : I → A) (r : B → A)

structure Free (G : Grading k A) : Prop where
  rad : ∀ i, f i ∈ G.layer 1
  rep : ∀ j, r j ∈ G.layer (b j)
  spans : ∀ n, generations b f r n = G.layer n
  indep : ∀ n, LinearIndependent k (fun z : Shell I b n => raised f r z.val)

theorem free_of_eq [Finite B] (G : Grading k A)
    (hf : ∀ i, f i ∈ G.layer 1) (hr : ∀ j, r j ∈ G.layer (b j))
    (he : ∀ n, (samples b r n).map (Ideal.Quotient.mkₐ k (Ideal.span (Set.range f))).toLinearMap =
      imageLayer G (Ideal.span (Set.range f)) n)
    (h : (fun n => finrank k (G.layer n)) = acc^[Fintype.card I] (content b)) :
    Free b f r G := by
  have hg := gens_eq b f r G hf hr he
  refine ⟨hf,hr,hg,fun n => ?_⟩
  let _ := @Fintype.ofFinite _ (shell_finite b I n)
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Fintype.card (Shell I b n) = finrank k (generations (k:=k) b f r n)
  rw [hg n,← Nat.card_eq_fintype_card]
  exact congrFun ((count_frame b I).trans h.symm) n

variable {M : Type} [Finite B] [AddCommMonoid M] {w : M →+ ℕ}

theorem free_mono (E : Indexing I b w) (g : I → AddMonoidAlgebra k M)
    (hg : ∀ i, g i ∈ (E.thin.grading k w).layer 1)
    (he : size (E.thin.grading k w) (Set.range g) = content b) :
    ∃ r : B → M, Free b g (mon k ∘ r) (E.thin.grading k w) ∧ ∀ j, w (r j) = b j := by
  obtain ⟨u,hw,hu⟩ := image_samples (b:=b) w (mon (M:=M) k) (Ideal.span (Set.range g))
    E.thin.small (congrFun he)
  refine ⟨u, free_of_eq b g _ _ hg ?_ hu (E.count k), hw⟩
  exact fun j => slice_basic (mon (M:=M) k) w (hw j)

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I : Type}

theorem radical_of_zeros [Algebra.FiniteType k A] [IsAlgClosed k]
    (g : I → A) (x : A) (h : ∀ φ : A →ₐ[k] k, (∀ i, φ (g i) = 0) → φ x = 0) :
    x ∈ (Ideal.span (Set.range g)).radical := by
  let _ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A:=k)
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.mpr ?_
  rintro J ⟨hJ,hM⟩
  let _ : Field (A ⧸ J) := Ideal.Quotient.field J
  let _ := finite_of_finite_type_of_isJacobsonRing k (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  have hx := h (ψ.comp (Ideal.Quotient.mkₐ k J)) fun i => by
    change ψ (Ideal.Quotient.mk J (g i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.subset_span ⟨i,rfl⟩)),map_zero]
  change ψ (Ideal.Quotient.mk J x) = 0 at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp (ψ.injective (hx.trans (map_zero ψ).symm))

end

/- A Vandermonde system separates the candidate generators. -/

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

structure Cells (I : Type) [Fintype I] (b : B → ℕ) (w : M →+ ℕ) (a : S → M)
    extends Indexing I b w where
  pick : B → I ↪ S
  cost : S → ℕ
  score : M → ℕ
  one : ∀ e, w (a e) = 1
  move : ∀ (z : Frame I B) (i : I), equiv (step i z) = equiv z + a (pick z.2 i)
  exact_cost : ∀ z i, score (equiv z + a (pick z.2 i)) = score (equiv z) + cost (pick z.2 i)
  high : ∀ z e, e ∉ Set.range (pick z.2) → score (equiv z + a e) < score (equiv z) + cost e

namespace Cells
variable (C : Cells I b w a)
def roots (j : B) := C.equiv (0,j)

theorem finite_basis [Finite B] [Finite S] (C : Cells I b w a)
    (v : Basis M k A) (mulv : ∀ i j, v i * v j = v (i+j)) :
    Algebra.FiniteType k A := by
  let s := Set.range (v ∘ C.roots) ∪ Set.range (v ∘ a)
  have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  let T := Algebra.adjoin k s
  have h : ∀ z, v (C.equiv z) ∈ T := by
    apply induct_frame
    · intro j; exact Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)
    · intro i z hz
      rw [C.move,← mulv]
      exact T.mul_mem hz (Algebra.subset_adjoin (Or.inr ⟨C.pick z.2 i,rfl⟩))
  refine ⟨⟨hs.toFinset,?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  refine top_unique ?_
  intro x _
  have hg : Submodule.span k (Set.range v) ≤ T.toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m,rfl⟩
    obtain ⟨z,rfl⟩ := C.equiv.surjective m
    exact h z
  exact hg (span_all v x)

theorem algebraic (k : Type) [Field k] [Finite B] [Finite S] (C : Cells I b w a) :
    Algebra.FiniteType k (AddMonoidAlgebra k M) :=
  C.finite_basis (mon (M:=M) k) (mon_mul k)
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I : Type} [Fintype I]

structure Rows (k I S : Type) [Field k] [Fintype I] where
  val : I → S → k
  dual : (I ↪ S) → I → I → k
  identity : ∀ p i l, ∑ j, dual p i j * val j (p l) = if i = l then 1 else 0

theorem rows_exist (k I S : Type) [Field k] [Infinite k] [Fintype I] [Finite S] :
    Nonempty (Rows k I S) := by
  let _ := Fintype.ofFinite S
  let u : S ↪ k := ⟨fun s => Infinite.natEmbedding k (Fintype.equivFin S s).val,
    (Infinite.natEmbedding k).injective.comp (Fin.val_injective.comp (Fintype.equivFin S).injective)⟩
  let v := Fintype.equivFin I
  let V (p : I ↪ S) := Matrix.vandermonde (fun x => u (p (v.symm x)))
  refine ⟨⟨fun i e => u e ^ (v i).val, fun p i j => (V p)⁻¹ (v j) (v i), ?_⟩⟩
  intro p i l
  have hu : IsUnit (V p).det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (u.injective.comp (p.injective.comp v.symm.injective)))
  have he := congrArg (fun T => T (v l) (v i)) ((V p).mul_nonsing_inv hu)
  simp only [Matrix.mul_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq] at he
  rw [← v.sum_comp] at he
  simp only [V,Matrix.vandermonde_apply,Equiv.symm_apply_apply] at he
  simpa only [mul_comm,eq_comm] using he

theorem solve_subspace {V : Type} [AddCommGroup V] [Module k V] [DecidableEq I]
    (N : Submodule k V) (T : Matrix I I k) (hT : T.det ≠ 0)
    (x : I → V) (h : ∀ i, ∑ j, T i j • x j ∈ N) (l : I) : x l ∈ N := by
  have hu := N.sum_mem (t:=univ) (fun i _ => N.smul_mem (T⁻¹ l i) (h i))
  simp_rw [Finset.smul_sum,smul_smul] at hu
  rw [sum_comm] at hu
  simp_rw [← Finset.sum_smul,← Matrix.mul_apply,T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hT),
    Matrix.one_apply,ite_smul,one_smul,zero_smul] at hu
  simpa using hu

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

open Polynomial

variable {J S V : Type} [Fintype J] [AddCommGroup V] [Module k V]

def atom [DecidableEq J] (i : J) (d : ℕ) (c : k) (j : J) : k[X] :=
  if i = j then C c * X^d else 0

theorem atom_sum [DecidableEq J] (i : J) (d : ℕ) (c t : k) (v : J → V) :
    ∑ j, eval t (atom i d c j) • v j = (c * t^d) • v i := by
  rw [Fintype.sum_eq_single i]
  · simp [atom]
  · intro j hj
    simp [atom,Ne.symm hj]

theorem add_atoms [Fintype S] [DecidableEq J] (u : S → J) (d : S → ℕ) (c : S → k)
    (t : k) (v : J → V) : ∑ j, eval t (∑ e, atom (u e) (d e) (c e) j) • v j =
      ∑ e, (c e * t ^ d e) • v (u e) := by
  simp_rw [← coe_evalRingHom,map_sum,coe_evalRingHom,Finset.sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => atom_sum (u e) _ _ t v

omit [Fintype J] in
theorem atoms_at_zero [Fintype S] [DecidableEq J] (u : S → J) (d : S → ℕ) (c : S → k)
    (e : S) (he : d e = 0) (hc : c e = 1) (hd : ∀ a, a ≠ e → d a = 0 → c a = 0)
    (j : J) : eval 0 (∑ a, atom (u a) (d a) (c a) j) = if u e = j then 1 else 0 := by
  rw [← coe_evalRingHom,map_sum,Fintype.sum_eq_single e]
  · simp [atom,hc,he,apply_ite]
  · intro a ha
    by_cases h : d a = 0
    · simp [atom,hd a ha h]
    · simp [atom,apply_ite,zero_pow h]

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

open Polynomial

variable {J V : Type} [Fintype J] [AddCommGroup V] [Module k V]

theorem layer_poly [DecidableEq J] (N : k → Submodule k V) (v : k → J → V)
    (h : ∀ i, ∃ r : J → k[X], (∀ j, eval 0 (r j) = if i = j then 1 else 0) ∧
      ∀ t, ∑ j, eval t (r j) • v t j ∈ N t) :
    ∃ P : k[X], eval 0 P = 1 ∧ ∀ t : k, eval t P ≠ 0 → ∀ i, v t i ∈ N t := by
  choose r he hr using h
  let T : Matrix J J k[X] := Matrix.of r
  refine ⟨T.det,?_,?_⟩
  · have h0 : (evalRingHom 0).mapMatrix T = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact he i j
    rw [← coe_evalRingHom,RingHom.map_det,h0,Matrix.det_one]
  intro t ht
  rw [← coe_evalRingHom,RingHom.map_det] at ht
  exact solve_subspace (N t) _ ht (v t) (fun i => hr i t)

theorem common_param [Infinite k] (d : ℕ) (P : ℕ → k[X]) (h : ∀ n, eval 0 (P n) = 1) :
    ∃ t : k, t ≠ 0 ∧ ∀ n ≤ d, eval t (P n) ≠ 0 := by
  let Q := ∏ n ∈ Finset.range (d+1), P n
  have hQ : eval 0 Q = 1 := by
    rw [← coe_evalRingHom]
    simp only [Q,map_prod,coe_evalRingHom,h,prod_const_one]
  have hn : X * Q ≠ 0 :=
    mul_ne_zero X_ne_zero (fun e => by rw [e,eval_zero] at hQ; exact zero_ne_one hQ)
  obtain ⟨t,ht⟩ := exists_eval_ne_zero_of_natDegree_lt_card _ hn
    (Cardinal.natCast_lt_aleph0 |>.trans_le (Cardinal.aleph0_le_mk k))
  rw [eval_mul,eval_X,← coe_evalRingHom] at ht
  refine ⟨t,left_ne_zero_of_mul ht,fun n nle => ?_⟩
  have hq := right_ne_zero_of_mul ht
  unfold Q at hq
  rw [map_prod,Finset.prod_ne_zero_iff] at hq
  exact hq n (mem_range.mpr (by omega))

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

namespace Cells
variable (C : Cells I b w a)

def slack (z : Frame I B) (e : S) : ℕ :=
  C.score (C.equiv z) + C.cost e - C.score (C.equiv z + a e)

theorem slack_sum (z : Frame I B) (e : S) :
    C.slack z e + C.score (C.equiv z + a e) = C.score (C.equiv z) + C.cost e := by
  apply Nat.sub_add_cancel
  by_cases h : e ∈ Set.range (C.pick z.2)
  · obtain ⟨i,rfl⟩ := h; exact (C.exact_cost z i).le
  exact (C.high z e h).le

theorem slack_zero (z : Frame I B) (i : I) : C.slack z (C.pick z.2 i) = 0 := by
  rw [slack,C.exact_cost,Nat.sub_self]

def coeff (R : Rows k I S) (z : Frame I B) (i : I) (e : S) : k :=
  ∑ j, R.dual (C.pick z.2) i j * R.val j e

theorem coeff_one (R : Rows k I S) (z : Frame I B) (i : I) :
    C.coeff R z i (C.pick z.2 i) = 1 := (R.identity _ i i).trans (ite_eq_left rfl)

theorem coeff_other (R : Rows k I S) (z : Frame I B) (i : I) (e : S)
    (hne : e ≠ C.pick z.2 i) (hs : C.slack z e = 0) : C.coeff R z i e = 0 := by
  by_cases h : e ∈ Set.range (C.pick z.2)
  · obtain ⟨l,rfl⟩ := h
    exact (R.identity _ _ _).trans (ite_eq_right fun he => hne (congrArg _ he.symm))
  exact False.elim ((Nat.sub_pos_of_lt (C.high z e h)).ne' hs)
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

namespace Cells
variable (C : Cells I b w a)
variable [Fintype S] (v : M → A) (R : Rows k I S)

def forms (t : k) (i : I) : A := ∑ e, (R.val i e * t ^ C.cost e) • v (a e)

def param (t : k) : Ideal A := Ideal.span (Set.range (C.forms v R t))

theorem combine_mem (t : k) (z : Frame I B) (i : I) :
    ∑ e, (C.coeff R z i e * t ^ C.cost e) • v (a e) ∈ C.param v R t := by
  have h : ∑ j, R.dual (C.pick z.2) i j • C.forms v R t j ∈ C.param v R t :=
    (C.param v R t).sum_mem fun j _ => ((C.param v R t).restrictScalars k).smul_mem _ (show C.forms v R t j ∈ C.param v R t from Ideal.subset_span ⟨j,rfl⟩)
  simp_rw [forms,Finset.smul_sum,smul_smul,← mul_assoc] at h
  rw [sum_comm] at h
  simp_rw [coeff,Finset.sum_mul,Finset.sum_smul]
  exact h

theorem combine_shift (mulv : ∀ i j, v i * v j = v (i+j)) (t : k) (z : Frame I B) (i : I) :
    ∑ e, (C.coeff R z i e * t ^ C.slack z e) •
      (t ^ C.score (C.equiv z + a e) • v (C.equiv z + a e)) ∈ C.param v R t := by
  have h := ((C.param v R t).restrictScalars k).smul_mem (t ^ C.score (C.equiv z))
    (Ideal.mul_mem_left (C.param v R t) (v (C.equiv z)) (C.combine_mem v R t z i))
  rw [Finset.mul_sum,Finset.smul_sum] at h
  change ∑ e, _ ∈ (C.param v R t).restrictScalars k
  convert h using 1
  refine sum_congr rfl (fun e _ => ?_)
  rw [mul_smul_comm,mulv,smul_smul,smul_smul,mul_assoc,← pow_add,C.slack_sum,pow_add]
  ring_nf
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

namespace Cells
variable (C : Cells I b w a)
variable [Fintype S] (v : M → A) (R : Rows k I S)

open Polynomial

abbrev SlicePt {M : Type} [AddCommMonoid M] (w : M →+ ℕ) (n : ℕ) := {m // w m = n}

def together (t : k) (n : ℕ) : Submodule k A :=
  (C.param v R t).restrictScalars k ⊔ samples b (v ∘ C.roots) n

def valued (n : ℕ) (t : k) (m : SlicePt w n) : A := t ^ C.score m.val • v m.val

def toNext (n : ℕ) (z : Frame I B) (hz : level b z + 1 = n) (e : S) : SlicePt w n :=
  ⟨C.equiv z + a e,by rw [map_add,C.deg,C.one,hz]⟩

theorem point_row (mulv : ∀ i j, v i * v j = v (i+j)) (n : ℕ)
    [Fintype (SlicePt w n)] (m : SlicePt w n) :
    ∃ r : SlicePt w n → k[X], (∀ j, eval 0 (r j) = if m = j then 1 else 0) ∧
      ∀ t, ∑ j, eval t (r j) • C.valued v n t j ∈ C.together v R t n := by
  obtain ⟨z,hz⟩ := C.equiv.surjective m.val
  have hdeg := (C.deg z).symm.trans ((congrArg w hz).trans m.property)
  have h : (∃ j, z = (0,j)) ∨ ∃ i u, z = step i u := by
    refine induct_frame (P:=fun z => (∃ j, z = (0,j)) ∨ ∃ i u, z = step i u)
      (fun j => Or.inl ⟨j,rfl⟩) (fun i u _ => Or.inr ⟨i,u,rfl⟩) z
  rcases h with (⟨j,rfl⟩|⟨i,u,rfl⟩)
  · refine ⟨atom m 0 1,fun l => by simp [atom,apply_ite],fun t => ?_⟩
    rw [atom_sum,pow_zero,mul_one,one_smul]
    apply Submodule.smul_mem
    apply (le_sup_right : samples (k:=k) b (v ∘ C.roots) n ≤ C.together v R t n)
    exact Submodule.subset_span ⟨⟨j,by simpa [level] using hdeg⟩,congrArg v hz⟩
  · rw [step_level] at hdeg
    let p := C.toNext n u hdeg
    have hp : p (C.pick u.2 i) = m := Subtype.ext (by
      change C.equiv u + _ = m.val
      rw [← C.move,hz])
    refine ⟨fun j => ∑ e, atom (p e) (C.slack u e) (C.coeff R u i e) j,fun j => ?_,fun t => ?_⟩
    · rw [atoms_at_zero _ _ _ _ (C.slack_zero u i) (C.coeff_one R u i)
        (C.coeff_other R u i), hp]
    · rw [add_atoms]
      exact (le_sup_left : (C.param v R t).restrictScalars k ≤ C.together v R t n)
        (C.combine_shift v R mulv t u i)
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

namespace Cells
variable (C : Cells I b w a)
variable [Fintype S] (v : M → A) (R : Rows k I S)

open Polynomial

theorem before [Finite B] [Infinite k] (mulv : ∀ i j, v i * v j = v (i+j)) (d : ℕ) :
    ∃ t : k, ∀ n ≤ d, ∀ m, w m = n → v m ∈ C.together v R t n := by
  have h (n : ℕ) : ∃ P : k[X], eval 0 P = 1 ∧ ∀ t : k, eval t P ≠ 0 →
      ∀ m : SlicePt w n, C.valued v n t m ∈ C.together v R t n := by
    let _ := @Fintype.ofFinite _ (C.toIndexing.thin.small n)
    exact layer_poly (fun t => C.together v R t n) (C.valued v n) (C.point_row v R mulv n)
  choose P h0 hP using h
  obtain ⟨t,ht,hall⟩ := common_param d P h0
  refine ⟨t,fun n hn m hm => ?_⟩
  have hmem := hP n t (hall n hn) ⟨m,hm⟩
  change t ^ C.score m • v m ∈ C.together v R t n at hmem
  simpa only [inv_smul_smul₀ (pow_ne_zero (C.score m) ht)] using
    (C.together v R t n).smul_mem (t ^ C.score m)⁻¹ hmem

theorem exhaust (mulv : ∀ i j, v i * v j = v (i+j))
    (t : k) (d : ℕ) (hd : ∀ j, b j ≤ d)
    (h : ∀ n ≤ d+1, ∀ m, w m = n → v m ∈ C.together v R t n)
    (n : ℕ) (hn : d < n) (m : M) (hm : w m = n) : v m ∈ C.param v R t := by
  induction n,hn using Nat.le_induction generalizing m with
  | base =>
    have he : samples (k:=k) b (v ∘ C.roots) (d+1) = ⊥ := by
      refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
      rintro _ ⟨j,rfl⟩
      exact False.elim ((hd j.val).not_gt (by rw [j.property]; omega))
    have hmem := h (d+1) le_rfl _ hm
    rw [together,he,sup_bot_eq] at hmem
    exact hmem
  | succ n hn ih =>
    obtain ⟨z,rfl⟩ := C.equiv.surjective m
    rw [C.deg] at hm
    have hstep : (∃ j, z = (0,j)) ∨ ∃ i u, z = step i u :=
      induct_frame (P:=fun z => (∃ j, z = (0,j)) ∨ ∃ i u, z = step i u)
        (fun j => Or.inl ⟨j,rfl⟩) (fun i u _ => Or.inr ⟨i,u,rfl⟩) z
    rcases hstep with (⟨j,rfl⟩|⟨i,u,rfl⟩)
    · simp only [level,Pi.zero_apply,sum_const_zero,zero_add] at hm
      have := hd j
      omega
    · rw [step_level] at hm
      rw [C.move,← mulv]
      exact Ideal.mul_mem_right _ _ (ih _ ((C.deg u).trans (Nat.succ.inj hm)))
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

namespace Cells
variable (C : Cells I b w a)
variable [Fintype S] (v : M → A) (R : Rows k I S)

theorem cap [Finite B] (t : k) (n : ℕ) (G : Grading k A)
    (hg : G.layer n = Submodule.span k (Set.range fun m : SlicePt w n => v m.val))
    (h : ∀ m, w m = n → v m ∈ C.together v R t n) :
    size G (Set.range (C.forms v R t)) n ≤ content b n := by
  let J := C.param v R t
  let L := (Ideal.Quotient.mkₐ k J).toLinearMap
  let u := fun i : {j // b j = n} => v (C.roots i.val)
  let _ := Fintype.ofFinite {j // b j = n}
  have he : (G.layer n).map L ≤ Submodule.span k (Set.range (L ∘ u)) := by
    rw [Submodule.map_le_iff_le_comap,hg,Set.range_comp,← Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (h x.val x.property)
    refine Submodule.mem_map.mpr ⟨z,hz,?_⟩
    have hv : L y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    change L z = L (v x.val)
    rw [← e,map_add,hv,zero_add]
  have := Module.Finite.span_of_finite k (Set.finite_range (L ∘ u))
  unfold content
  rw [Nat.card_eq_fintype_card]
  exact (Submodule.finrank_mono he).trans (finrank_range_le_card (L ∘ u))

theorem initial [Finite B] [Infinite k] (mulv : ∀ i j, v i * v j = v (i+j))
    (G : Grading k A)
    (hg : ∀ n, G.layer n = Submodule.span k (Set.range fun m : SlicePt w n => v m.val)) :
    ∃ t, size G (Set.range (C.forms v R t)) ≤ content b := by
  let _ := Fintype.ofFinite B
  let d := ∑ j, b j
  obtain ⟨t,h⟩ := C.before v R mulv (d+1)
  refine ⟨t,fun n => C.cap v R t n G (hg n) ?_⟩
  intro m hm
  by_cases hn : n ≤ d+1
  · exact h n hn m hm
  have hd : ∀ j, b j ≤ d := fun j => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact (le_sup_left : (C.param v R t).restrictScalars k ≤ C.together v R t n)
    (C.exhaust v R mulv t d hd h n (by omega) m hm)
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {S I B M : Type} [Fintype I] [AddCommMonoid M] {w : M →+ ℕ} {b : B → ℕ} {a : S → M}

namespace Cells
variable (C : Cells I b w a)
variable [Fintype S] (v : M → A) (R : Rows k I S)

include C in
theorem stable [Finite B] [IsAlgClosed k] [Infinite k] [Algebra.FiniteType k A]
    (mulv : ∀ i j, v i * v j = v (i+j)) (G : Grading k A)
    (hg : ∀ n, G.layer n = Submodule.span k (Set.range fun m : SlicePt w n => v m.val))
    (h : (fun n => finrank k (G.layer n)) = acc^[Fintype.card I] (content b))
    (g : I → A) (hd : ∀ i, g i ∈ G.layer 1)
    (hz : ∀ φ : A →ₐ[k] k, (∀ i, φ (g i) = 0) → ∀ e, φ (v (a e)) = 0) :
    size G (Set.range g) = content b := by
  let _ := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨T⟩ := rows_exist k I S
  obtain ⟨t,ht⟩ := C.initial v T mulv G hg
  refine by_index G (C.forms v T t) g ?_ hd h ht ?_
  · intro i
    rw [hg]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨a e,C.one e⟩,rfl⟩)
  · intro i
    apply radical_of_zeros (k:=k)
    intro φ hφ
    simp [forms,map_sum,hz φ hφ]

theorem basis [Finite B] [IsAlgClosed k] [Infinite k] (C : Cells I b w a)
    (g : I → AddMonoidAlgebra k M)
    (hd : ∀ i, g i ∈ slice (mon k) w 1)
    (hz : ∀ φ : AddMonoidAlgebra k M →ₐ[k] k, (∀ i, φ (g i) = 0) →
      ∀ e, φ (mon k (a e)) = 0) :
    ∃ r : B → M, Free b g (mon k ∘ r) (C.toIndexing.thin.grading k w) ∧
      ∀ j, w (r j) = b j := by
  let _ := C.algebraic k
  exact free_mono b C.toIndexing g hd
    (C.stable (mon (M:=M) k) (mon_mul k) (C.toIndexing.thin.grading k w) (fun _ => rfl)
      (C.toIndexing.count k) g hd hz)
end Cells

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

open Filter
open scoped Topology

theorem perturb {J H V : Type} [Finite J] [Finite H] [AddCommGroup V] [Module ℚ V]
    (f : J → V →ₗ[ℚ] ℚ) (g : H → V →ₗ[ℚ] ℚ) (x : V)
    (hf : ∀ j, f j ≠ 0) (hg : ∀ i, 0 < g i x) :
    ∃ y, (∀ j, f j y ≠ 0) ∧ (∀ i, 0 < g i y) := by
  obtain ⟨z,hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun j => LinearMap.ker (f j)) (fun j he => hf j (LinearMap.ker_eq_top.mp he))
  have hi : Tendsto (fun t : ℚ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ j, f j (x+t • z) ≠ 0 := by
    rw [eventually_all]
    intro j
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases h : f j x = 0
    · rw [h]
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (zero_add _).trans_ne (mul_ne_zero (show (0:ℚ) < t from ht).ne' (hz j))
    · have hc : Tendsto (fun t : ℚ => f j x + t * f j z) (𝓝[>] 0) (𝓝 (f j x)) := by
        simpa using (tendsto_const_nhds (x:=f j x)).add
          (hi.mul_const (f j z))
      exact hc.eventually (eventually_ne_nhds h)
  have h₂ : ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ i, 0 < g i (x+t • z) := by
    rw [eventually_all]
    intro i
    simp only [map_add,map_smul,smul_eq_mul]
    have hc : Tendsto (fun t : ℚ => g i x + t * g i z) (𝓝[>] 0) (𝓝 (g i x)) := by
      simpa using (tendsto_const_nhds (x:=g i x)).add
        (hi.mul_const (g i z))
    exact hc.eventually (lt_mem_nhds (hg i))
  obtain ⟨t,ht⟩ := (h₁.and h₂).exists
  exact ⟨_,ht⟩

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

abbrev Chart (I : Type) (v : S → V) :=
  {p : I → S // ∃ B : Basis I ℚ V, ∀ i, B i = v (p i)}

namespace Chart
variable (P : Chart I v)

def base : Basis I ℚ V := P.property.choose

theorem axis (i : I) : P.base i = v (P.val i) := P.property.choose_spec i

def pick : I ↪ S := ⟨P.val,fun i j e =>
  P.base.injective ((P.axis i).trans ((congrArg v e).trans (P.axis j).symm))⟩

abbrev coord (i : I) := P.base.coord i

theorem coords (i j : I) : P.coord j (v (P.val i)) = if i = j then 1 else 0 := by
  rw [← P.axis,Basis.coord_apply,Basis.repr_self_apply]

theorem recover [Fintype I] (x : V) : ∑ i, P.coord i x • v (P.val i) = x := by
  simp_rw [← P.axis]
  exact P.base.sum_repr x

def fit (c : S → ℚ) : V →ₗ[ℚ] ℚ := P.base.constr ℚ (c ∘ P.val)

theorem fit_axis (c : S → ℚ) (i : I) : P.fit c (v (P.val i)) = c (P.val i) := by
  rw [← P.axis,fit,Basis.constr_basis]
  rfl

theorem exist [Fintype I] [Fintype S] (v : S → V)
    (hd : finrank ℚ V = Fintype.card I)
    (h : Submodule.span ℚ (Set.range v) = ⊤) : Nonempty (Chart I v) := by
  obtain ⟨J,i,hi,hs,hl⟩ := exists_linearIndependent' ℚ v
  let _ := Fintype.ofInjective i hi
  rw [h] at hs
  let B := Basis.mk hl hs.ge
  let e : I ≃ J := Fintype.equivOfCardEq (hd.symm.trans (finrank_eq_card_basis B))
  exact ⟨⟨i ∘ e,B.reindex e.symm,fun j => by simp [B]⟩⟩
end Chart

end

/- Choose strictly separating heights using only finitely many tests. -/

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)

def gap (e : S) : (S → ℚ) →ₗ[ℚ] ℚ where
  toFun c := c e - P.fit c (v e)
  map_add' c d := by
    have he : P.fit (c + d) = P.fit c + P.fit d := by
      apply P.base.ext
      intro i; rw [P.axis,LinearMap.add_apply,fit_axis,fit_axis,fit_axis]; rfl
    rw [he,LinearMap.add_apply,Pi.add_apply]; ring
  map_smul' t c := by
    have he : P.fit (t • c) = t • P.fit c := by
      apply P.base.ext
      intro i; rw [P.axis,LinearMap.smul_apply,fit_axis,fit_axis]; rfl
    rw [he,LinearMap.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_sub]

theorem gap_one (e : S) {c : S → ℚ}
    (h : c e = 1) (hz : ∀ i, c (P.val i) = 0) : P.gap e c = 1 := by
  have hv : P.fit c = 0 := by
    apply P.base.ext
    intro i; rw [P.axis,fit_axis,hz,LinearMap.zero_apply]
  change c e - P.fit c (v e) = _
  rw [h,hv,LinearMap.zero_apply,sub_zero]

theorem gap_ne (e : S) (he : e ∉ Set.range P.val) : P.gap e ≠ 0 := by
  let c : S → ℚ := fun s => if s ∈ Set.range P.val then 0 else 1
  have h := P.gap_one e (c:=c) (ite_eq_right he)
    (fun i => ite_eq_left (Set.mem_range_self _))
  intro hz
  rw [hz,LinearMap.zero_apply] at h
  exact zero_ne_one h

def Good (c : S → ℚ) : Prop := ∀ e, e ∉ Set.range P.val → P.fit c (v e) < c e

def General (I : Type) (v : S → V) (c : S → ℚ) : Prop :=
  ∀ P : Chart I v, ∀ e, e ∉ Set.range P.val → P.fit c (v e) ≠ c e

theorem heights [Finite I] [Finite S] (P : Chart I v) :
    ∃ c, General I v c ∧ P.Good c := by
  let c : S → ℚ := fun s => if s ∈ Set.range P.val then 0 else 1
  let J := {p : Chart I v × S // p.2 ∉ Set.range p.1.val}
  let H := {s : S // s ∉ Set.range P.val}
  obtain ⟨r,h,hg⟩ := perturb (fun j : J => j.val.1.gap j.val.2) (fun i : H => P.gap i.val)
    c (fun j => j.val.1.gap_ne j.val.2 j.property) (fun i => by
      rw [P.gap_one _ (ite_eq_right i.property)
        (fun _ => ite_eq_left (Set.mem_range_self _))]
      exact zero_lt_one)
  exact ⟨r,fun Q e he => fun hh => h ⟨(Q,e),he⟩ (sub_eq_zero.mpr hh.symm),
    fun e he => sub_pos.mp (hg ⟨e,he⟩)⟩
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)

def Inner (v : S → V) (x : V) : Prop :=
  ∀ L : V →ₗ[ℚ] ℚ, (∀ e, 0 ≤ L (v e)) → 0 ≤ L x

def View (I : Type) (v : S → V) (z : V) : Prop :=
  Inner v z ∧ ∀ P : Chart I v, ∀ i, P.coord i z ≠ 0

def combo [Fintype S] (v : S → V) : (S → ℚ) →ₗ[ℚ] V where
  toFun c := ∑ e, c e • v e
  map_add' c d := by simp [add_smul,sum_add_distrib]
  map_smul' t c := by simp [Finset.smul_sum,smul_smul]

theorem coord_combo [Fintype S] (i : I) : (P.coord i).comp (combo v) ≠ 0 := by
  intro h
  have hv := LinearMap.congr_fun h (Pi.single (P.val i) (1:ℚ))
  simp [combo,Pi.single_apply,ite_smul,← P.axis] at hv

theorem view_exists [Fintype S] (I : Type) [Finite I] (v : S → V) :
    ∃ z : V, View I v z := by
  obtain ⟨r,h,hp⟩ := perturb (fun j : Chart I v × I => (j.1.coord j.2).comp (combo v))
    (fun e : S => LinearMap.proj e) (fun _ => (1:ℚ)) (fun j => j.1.coord_combo _)
    (fun _ => zero_lt_one)
  refine ⟨combo v r,?_,fun Q i => h (Q,i)⟩
  intro L hL
  change 0 ≤ L (∑ e, r e • v e)
  rw [map_sum]
  refine Finset.sum_nonneg fun e _ => ?_
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (hp e).le (hL e)
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)

def swap [Fintype I] (i : I) (e : S) (h : P.coord i (v e) ≠ 0) : Chart I v := by
  let q := Function.update P.val i e
  let T := Submodule.span ℚ (Set.range (v ∘ q))
  have hu (l : I) : v (q l) ∈ T := Submodule.subset_span ⟨l,rfl⟩
  have ho (l : I) (hl : l ≠ i) : v (P.val l) ∈ T := by
    simpa only [q,Function.update_of_ne hl] using hu l
  have hi : v (P.val i) ∈ T := by
    have he : v e ∈ T := by simpa [q] using hu i
    have hh := P.recover (v e)
    rw [← add_sum_erase _ _ (mem_univ i)] at hh
    have ht := T.sub_mem he (T.sum_mem (t:=univ.erase i) (fun l hl =>
      T.smul_mem (P.coord l (v e)) (ho l (mem_erase.mp hl).1)))
    rw [eq_sub_iff_add_eq.mpr hh |>.symm] at ht
    simpa only [inv_smul_smul₀ h] using T.smul_mem (P.coord i (v e))⁻¹ ht
  have hT : ⊤ ≤ T := by
    rw [← P.base.span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l,rfl⟩
    rw [P.axis]
    by_cases hl : l = i
    · rw [hl]; exact hi
    · exact ho l hl
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank
    (b:=v ∘ q) (R:=ℚ) hT (finrank_eq_card_basis P.base).symm
  exact ⟨q, Basis.mk hli hT,fun j => Basis.mk_apply _ _ j⟩

theorem swap_val [Fintype I] (i : I) (e : S) (h : P.coord i (v e) ≠ 0) :
    (P.swap i e h).val = Function.update P.val i e := rfl
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)
variable {c : S → ℚ}

theorem le_price (h : P.Good c) (e : S) : P.fit c (v e) ≤ c e := by
  by_cases he : e ∈ Set.range P.val
  · obtain ⟨i,rfl⟩ := he; exact (P.fit_axis c i).le
  exact (h e he).le

theorem tight {L : V →ₗ[ℚ] ℚ} (hL : ∀ e, L (v e) ≤ c e)
    (hc : General I v c) (ht : ∀ i, L (v (P.val i)) = c (P.val i)) :
    L = P.fit c ∧ P.Good c := by
  have he : L = P.fit c := by
    apply P.base.ext
    intro i; rw [P.axis,P.fit_axis,ht]
  subst L
  exact ⟨rfl,fun e he => lt_of_le_of_ne (hL e) (hc P e he)⟩

theorem ratio_positive (h : P.Good c) (i : I) (e : S) (he : P.coord i (v e) < 0) :
    0 < (c e - P.fit c (v e)) / (-P.coord i (v e)) := by
  refine div_pos (sub_pos.mpr (h e ?_)) (neg_pos.mpr he)
  rintro ⟨l,rfl⟩
  rw [coords] at he
  split at he <;> norm_num at he

theorem best_ratio [Fintype S] (h : P.Good c) (i : I) (ha : ∃ e, P.coord i (v e) < 0) :
    ∃ e t, 0 < t ∧ P.coord i (v e) < 0 ∧
      P.fit c (v e) - t * P.coord i (v e) = c e ∧
      ∀ s, P.fit c (v s) - t * P.coord i (v s) ≤ c s := by
  let T := univ.filter (fun e => P.coord i (v e) < 0)
  let r : S → ℚ := fun e => (c e - P.fit c (v e)) / (-P.coord i (v e))
  obtain ⟨e,he,hmin⟩ := T.exists_min_image r (by
    obtain ⟨s,hs⟩ := ha
    exact ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩)
  have hn := (mem_filter.mp he).2
  have hp : 0 < r e := P.ratio_positive h i e hn
  refine ⟨e,r e,hp,hn,?_,fun s => ?_⟩
  · have hh : r e * (-P.coord i (v e)) = c e - P.fit c (v e) :=
      div_mul_cancel₀ _ (neg_ne_zero.mpr hn.ne)
    linarith only [hh]
  · by_cases hs : P.coord i (v s) < 0
    · have hx := (le_div_iff₀ (neg_pos.mpr hs)).mp (hmin s (mem_filter.mpr ⟨mem_univ _,hs⟩))
      linarith only [hx]
    · exact (sub_le_self _ (mul_nonneg hp.le (not_lt.mp hs))).trans (P.le_price h s)
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)
variable {c : S → ℚ}

variable {x z : V}

theorem pivot [Fintype S] [Fintype I] (h : P.Good c) (hc : General I v c)
    (i : I) (ha : ∃ e, P.coord i (v e) < 0) :
    ∃ Q : Chart I v, Q.Good c ∧ ∃ t : ℚ, 0 < t ∧ Q.fit c = P.fit c - t • P.coord i := by
  obtain ⟨e,t,ht,he,hs,hb⟩ := P.best_ratio h i ha
  let Q := P.swap i e he.ne
  let L := P.fit c - t • P.coord i
  have hu : ∀ l, L (v (Q.val l)) = c (Q.val l) := by
    intro l
    change P.fit c _ - t * P.coord i _ = _
    rw [show Q.val = _ from P.swap_val _ _ _]
    by_cases hl : l = i
    · rw [hl,Function.update_self]; exact hs
    · rw [Function.update_of_ne hl,P.fit_axis,P.coords,ite_eq_right hl,mul_zero,sub_zero]
  obtain ⟨heq,hg⟩ := Q.tight (L:=L) hb hc hu
  exact ⟨Q,hg,t,ht,heq.symm⟩

def Best (c : S → ℚ) (x z : V) : Prop :=
  P.Good c ∧ ∀ Q : Chart I v, Q.Good c → Q.fit c x ≤ P.fit c x ∧
    (Q.fit c x = P.fit c x → Q.fit c z ≤ P.fit c z)

theorem winner [Finite S] [Finite I] (h : P.Good c) (x z : V) :
    ∃ Q : Chart I v, Q.Best c x z := by
  let _ := Fintype.ofFinite (Chart I v)
  let T := univ.filter fun Q : Chart I v => Q.Good c
  obtain ⟨R,hR,hr⟩ := T.exists_max_image (fun Q => Q.fit c x)
    ⟨P,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let U := T.filter fun Q => Q.fit c x = R.fit c x
  obtain ⟨Q,hQ,hq⟩ := U.exists_max_image (fun Q => Q.fit c z)
    ⟨R,mem_filter.mpr ⟨hR,rfl⟩⟩
  have ht := (mem_filter.mp hQ).2
  refine ⟨Q,(mem_filter.mp (mem_filter.mp hQ).1).2,?_⟩
  intro W hw
  have hu : W ∈ T := mem_filter.mpr ⟨mem_univ _,hw⟩
  exact ⟨(hr W hu).trans ht.ge,fun he => hq W (mem_filter.mpr ⟨hu,he.trans ht⟩)⟩
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)
variable {c : S → ℚ}

variable {x z : V}

def Inside (x z : V) : Prop :=
  ∀ i, 0 ≤ P.coord i x ∧ (P.coord i x = 0 → 0 < P.coord i z)

theorem inside_of_best [Fintype I] [Fintype S] (h : P.Best c x z) (hc : General I v c)
    (hx : Inner v x) (hz : View I v z) : P.Inside x z := by
  intro i
  by_cases he : ∃ e, P.coord i (v e) < 0
  · obtain ⟨Q,hQ,t,ht,hq⟩ := P.pivot h.1 hc i he
    have ho := h.2 Q hQ
    simp only [hq,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at ho
    refine ⟨le_of_not_gt fun hn => ?_, fun heq => ?_⟩
    · exact (not_lt_of_ge ho.1) (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hn)))
    · have hu := ho.2 (by rw [heq,mul_zero,sub_zero])
      refine lt_of_le_of_ne (le_of_not_gt fun hn => ?_) (hz.2 P i).symm
      exact (not_lt_of_ge hu) (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hn)))
  · have hr : ∀ e, 0 ≤ P.coord i (v e) := fun e => not_lt.mp (fun hh => he ⟨e,hh⟩)
    exact ⟨hx _ hr, fun _ => lt_of_le_of_ne (hz.1 _ hr) (hz.2 P i).symm⟩

theorem difference [Fintype I] (y : V) (L : V →ₗ[ℚ] ℚ) :
    (P.fit c - L) y = ∑ i, P.coord i y * (c (P.val i) - L (v (P.val i))) := by
  conv_lhs => rw [← P.recover y]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,smul_eq_mul,LinearMap.sub_apply,P.fit_axis]
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Chart
variable (P : Chart I v)
variable {c : S → ℚ}

variable {x z : V}

theorem compete [Fintype I] (hx : P.Inside x z) (Q : Chart I v) (hQ : Q.Good c) :
    Q.fit c x ≤ P.fit c x ∧ (Q.fit c x = P.fit c x → Q.fit c z ≤ P.fit c z ∧
      (Q.fit c z = P.fit c z → Q.fit c = P.fit c)) := by
  let d (i : I) := c (P.val i) - Q.fit c (v (P.val i))
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (Q.le_price hQ _)
  have hx' (i : I) (_ : i ∈ univ) : 0 ≤ P.coord i x * d i :=
    mul_nonneg (hx i).1 (hd i)
  have hdif (y : V) : P.fit c y - Q.fit c y = ∑ i, P.coord i y * d i :=
    P.difference y (Q.fit c)
  refine ⟨sub_nonneg.mp ((hdif x).symm ▸ sum_nonneg hx'), fun he => ?_⟩
  have he0 := (sum_eq_zero_iff_of_nonneg hx').mp ((hdif x).symm.trans (sub_eq_zero.mpr he.symm))
  have hpos (i) (h : d i ≠ 0) : 0 < P.coord i z :=
    (hx i).2 ((mul_eq_zero.mp (he0 i (mem_univ _))).resolve_right h)
  have hz (i) (_ : i ∈ univ) : 0 ≤ P.coord i z * d i := by
    by_cases h : d i = 0
    · rw [h,mul_zero]
    · exact mul_nonneg (hpos i h).le (hd _)
  refine ⟨sub_nonneg.mp ((hdif z).symm ▸ sum_nonneg hz),fun hq => ?_⟩
  have hz0 := (sum_eq_zero_iff_of_nonneg hz).mp ((hdif z).symm.trans (sub_eq_zero.mpr hq.symm))
  apply P.base.ext
  intro i
  rw [P.axis,P.fit_axis]
  suffices d i = 0 from (sub_eq_zero.mp this).symm
  by_contra hn
  exact (mul_ne_zero (hpos i hn).ne' hn) (hz0 i (mem_univ _))

theorem of_inside [Fintype I] (hx : P.Inside x z) (h : P.Good c) : P.Best c x z :=
  ⟨h, fun Q hQ => ⟨(P.compete hx Q hQ).1,fun he => ((P.compete hx Q hQ).2 he).1⟩⟩
end Chart

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

structure Scheme (I : Type) (v : S → V) where
  c : S → ℚ
  z : V
  diff : Chart.General I v c
  view : Chart.View I v z
  feasible : ∃ P : Chart I v, P.Good c

namespace Scheme
variable [Fintype I] [Fintype S] (T : Scheme I v)

theorem nonempty [Nonempty (Chart I v)] : Nonempty (Scheme I v) := by
  obtain ⟨P⟩ := ‹Nonempty (Chart I v)›
  obtain ⟨c,hc,h⟩ := P.heights
  obtain ⟨z,hz⟩ := Chart.view_exists I v
  exact ⟨⟨c,z,hc,hz,P,h⟩⟩

theorem best_exists (x : V) : ∃ P : Chart I v, P.Best T.c x T.z := by
  obtain ⟨P,hP⟩ := T.feasible
  exact P.winner hP x T.z

def owner (x : V) : Chart I v := (T.best_exists x).choose
def value (x : V) := (T.owner x).fit T.c

theorem best (x : V) : (T.owner x).Best T.c x T.z := (T.best_exists x).choose_spec

theorem good (x : V) : (T.owner x).Good T.c := (T.best x).1

theorem inside {x : V} (hx : Chart.Inner v x) : (T.owner x).Inside x T.z :=
  (T.owner x).inside_of_best (T.best x) T.diff hx T.view

omit [Fintype S] in
theorem optimal {P : Chart I v} {x : V} (hP : P.Good T.c) (hx : P.Inside x T.z)
    (Q : Chart I v) : Q.Best T.c x T.z ↔ Q.Good T.c ∧ Q.fit T.c = P.fit T.c := by
  constructor
  · intro hQ
    have hp := P.compete hx Q hQ.1
    have hq := hQ.2 P hP
    have eq := le_antisymm hp.1 hq.1
    exact ⟨hQ.1,(hp.2 eq).2 (le_antisymm (hp.2 eq).1 (hq.2 eq.symm))⟩
  · rintro ⟨h,he⟩
    refine ⟨h,?_⟩
    rw [he]
    exact (P.of_inside hx hP).2

theorem locked {x y : V} (hx : Chart.Inner v x) (hy : (T.owner x).Inside y T.z) :
    T.owner y = T.owner x := by
  have h : (fun Q : Chart I v => Q.Best T.c y T.z) = (fun Q => Q.Best T.c x T.z) :=
    funext fun Q => propext ((T.optimal (T.good x) hy Q).trans (T.optimal (T.good x) (T.inside hx) Q).symm)
  have aux {f g : Chart I v → Prop} (he : f = g) (h₁ : ∃ Q, f Q) (h₂ : ∃ Q, g Q) :
      h₁.choose = h₂.choose := by subst g; rfl
  exact aux h _ _
end Scheme

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}

namespace Scheme
variable [Fintype I] [Fintype S] (T : Scheme I v)

def price (x : V) := T.value x x
def tie (x : V) := T.value x T.z

theorem line (x : V) (e : S) :
    T.price (x + v e) ≤ T.price x + T.c e := by
  let Q := T.owner (x + v e)
  change Q.fit T.c _ ≤ _
  rw [map_add]
  exact add_le_add ((T.best x).2 Q (T.good _)).1 (Q.le_price (T.good _) _)

theorem split {x : V} (hx : Chart.Inner v x) {e : S} (he : e ∉ Set.range (T.owner x).val)
    (heq : T.price (x + v e) = T.price x + T.c e) : T.tie (x + v e) < T.tie x := by
  let P := T.owner x
  let Q := T.owner (x + v e)
  have h := P.compete (T.inside hx) Q (T.good _)
  have hu := Q.le_price (T.good _) e
  change Q.fit T.c (x + v e) = P.fit T.c x + T.c e at heq
  rw [map_add] at heq
  have hq := h.2 (by linarith only [heq,h.1,hu])
  refine lt_of_le_of_ne hq.1 (fun hze => ?_)
  rw [hq.2 hze] at heq
  exact ((T.good x) e he).ne (add_left_cancel heq)

theorem add_locked {x : V} (hx : Chart.Inner v x) (i : I) :
    T.owner (x + v ((T.owner x).val i)) = T.owner x := by
  apply T.locked hx
  intro l
  rw [map_add,Chart.coords]
  by_cases h : i = l
  · rw [ite_eq_left h]
    have := (T.inside hx l).1
    constructor
    · linarith
    · intro he; linarith
  rw [ite_eq_right h,add_zero]
  exact T.inside hx l
end Scheme

end

/- Enumerate the lattice points in the cells, including the boundary convention. -/

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

theorem Chart.in_cone [Fintype I] (P : Chart I v) {x : V}
    (hx : ∀ i, 0 ≤ P.coord i x) : Chart.Inner v x := by
  intro f hf
  rw [← P.recover x,map_sum]
  apply sum_nonneg
  intro i _
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (hx i) (hf _)

structure Lattice (v : S → V) (a : S → M) (w : M →+ ℕ) where
  x : M →+ V
  inj : Function.Injective x
  lift : ∀ e, x (a e) = v e
  one : ∀ e, w (a e) = 1
  inner : ∀ m, Chart.Inner v (x m)
  sub : ∀ m e, Chart.Inner v (x m - v e) → ∃ r, m = r + a e
  thin : Thin w
  deg : V →ₗ[ℚ] ℚ
  at_x : ∀ m, deg (x m) = (w m : ℚ)

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

omit [Fintype I] [Fintype S] in
theorem at_vertex (e : S) : L.deg (v e) = 1 := by
  rw [← L.lift,L.at_x,L.one,Nat.cast_one]

def cell (m : M) := T.owner (L.x m)

def small (m : M) : Prop := ∀ i,
  (L.cell T m).coord i (L.x m) ≤ 1 ∧
    ((L.cell T m).coord i (L.x m) = 1 → (L.cell T m).coord i T.z ≤ 0)

omit [Fintype S] in
theorem total (P : Chart I v) (m : M) : ∑ i, P.coord i (L.x m) = (w m : ℚ) := by
  have h := congrArg L.deg (P.recover (L.x m))
  simp only [map_sum,map_smul,smul_eq_mul,L.at_vertex,mul_one,L.at_x] at h
  exact h

theorem bounded {m : M} (hm : L.small T m) : w m ≤ Fintype.card I := by
  have h := sum_le_sum (s:=univ) fun i _ => (hm i).1
  rw [L.total,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h
end Lattice

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

abbrev Box := {m // L.small T m}

instance finite_box : Finite (L.Box T) := by
  have hd (i : Fin (Fintype.card I+1)) : Finite {m // w m = i.val} := L.thin.small _
  let f : L.Box T → Σ i : Fin (Fintype.card I+1), {m // w m = i.val} :=
    fun z => ⟨⟨w z.val,Nat.lt_succ_of_le (L.bounded T z.property)⟩,z.val,rfl⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext
    (congrArg (fun z : Σ i : Fin (Fintype.card I+1), {m // w m = i.val} => z.2.val) he))

theorem lower {m : M} (hm : ¬ L.small T m) :
    ∃ (y : M) (i : I), m = y + a ((L.cell T m).val i) ∧ L.cell T y = L.cell T m := by
  unfold small at hm
  obtain ⟨i,hi⟩ := not_forall.mp hm
  let P := L.cell T m
  have hg : 1 ≤ P.coord i (L.x m) := le_of_not_gt fun h =>
    hi ⟨h.le,fun he => False.elim (h.ne he)⟩
  have ht : P.coord i (L.x m) = 1 → 0 < P.coord i T.z :=
    fun h => lt_of_not_ge fun e => hi ⟨h.le,fun _ => e⟩
  have hu : P.Inside (L.x m - v (P.val i)) T.z := by
    intro l
    rw [map_sub,P.coords]
    by_cases hil : i = l
    · subst l
      rw [ite_eq_left rfl]
      exact ⟨sub_nonneg.mpr hg,fun h => ht (sub_eq_zero.mp h)⟩
    rw [ite_eq_right hil,sub_zero]
    exact T.inside (L.inner m) l
  obtain ⟨y,hy⟩ := L.sub m (P.val i) (P.in_cone (fun j => (hu j).1))
  refine ⟨y,i,hy,T.locked (L.inner m) ?_⟩
  have hi' := congrArg L.x hy
  rw [map_add,L.lift] at hi'
  rw [← eq_sub_of_add_eq hi'.symm] at hu
  exact hu
end Lattice

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

def fill (z : Frame I (L.Box T)) : M :=
  z.2.val + ∑ i, z.1 i • a ((L.cell T z.2.val).val i)

theorem fill_zero (j : L.Box T) : L.fill T (0,j) = j.val := by
  simp [fill]

theorem fill_step (i : I) (z : Frame I (L.Box T)) :
    L.fill T (step i z) = L.fill T z + a ((L.cell T z.2.val).val i) := by
  simp only [fill,step,Pi.add_apply,add_smul,sum_add_distrib]
  simp [Pi.single_apply,ite_smul]
  ac_rfl

theorem same (z : Frame I (L.Box T)) : L.cell T (L.fill T z) = L.cell T z.2.val := by
  revert z
  apply induct_frame
  · intro j; rw [fill_zero]
  · intro i z hz
    rw [L.fill_step,← hz]
    change T.owner (L.x _) = L.cell T z.2.val
    rw [map_add,L.lift]
    exact (T.add_locked (L.inner _) i).trans hz

theorem fill_degrees (z : Frame I (L.Box T)) :
    w (L.fill T z) = level (fun j : L.Box T => w j.val) z := by
  revert z
  apply induct_frame
  · intro j; simp [fill_zero,level]
  · intro i z hz; rw [L.fill_step,map_add,hz,L.one,step_level]

theorem covers : Function.Surjective (L.fill T) := by
  intro m
  induction h : w m using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hm : L.small T m
    · exact ⟨(0,⟨m,hm⟩),L.fill_zero T _⟩
    obtain ⟨y,i,hy,hc⟩ := L.lower T hm
    have he : w y < n := by rw [hy,map_add,L.one] at h; omega
    obtain ⟨z,rfl⟩ := ih _ he y rfl
    refine ⟨step i z,?_⟩
    rw [L.fill_step,← L.same T z,hc]
    exact hy.symm
end Lattice

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

theorem on_coord (z : Frame I (L.Box T)) (P : Chart I v)
    (hp : L.cell T z.2.val = P) (i : I) :
    P.coord i (L.x (L.fill T z)) = P.coord i (L.x z.2.val) + z.1 i := by
  rw [fill,hp,map_add,map_sum,map_add,map_sum]
  simp [map_nsmul,L.lift,P.coords,nsmul_eq_mul]

theorem unique_le (z u : Frame I (L.Box T)) (h : L.fill T z = L.fill T u) (i : I) :
    z.1 i ≤ u.1 i := by
  let P := L.cell T z.2.val
  have he : L.cell T u.2.val = P := by rw [← L.same T u,← h,L.same]
  have hh := L.on_coord T z P rfl i
  rw [h,L.on_coord T u P he] at hh
  have hz := u.2.property i
  rw [he] at hz
  have hu : 0 ≤ P.coord i (L.x z.2.val) ∧
      (P.coord i (L.x z.2.val) = 0 → 0 < P.coord i T.z) := T.inside (L.inner _) i
  by_contra hgt
  have h₁ : (u.1 i : ℚ) + 1 ≤ z.1 i := by exact_mod_cast (show u.1 i + 1 ≤ z.1 i by omega)
  exact (hu.2 (by linarith only [hh,hz.1,hu.1,h₁])).not_ge
    (hz.2 (by linarith only [hh,hz.1,hu.1,h₁]))

theorem unique : Function.Injective (L.fill T) := by
  intro z u h
  have he : L.cell T u.2.val = L.cell T z.2.val := by rw [← L.same T u,← h,L.same]
  have h₁ := funext fun i => le_antisymm (L.unique_le T z u h i) (L.unique_le T u z h.symm i)
  refine Prod.ext h₁ (Subtype.ext (L.inj ?_))
  rw [fill,fill,h₁,he] at h
  exact add_right_cancel (by simpa only [map_add] using congrArg L.x h)

def index : Indexing I (fun j : L.Box T => w j.val) w :=
  ⟨Equiv.ofBijective _ ⟨L.unique T,L.covers T⟩,L.fill_degrees T⟩
end Lattice

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem natural_weights (R : Set ℚ) (hR : R.Finite) :
    ∃ (d : ℚ) (u : ℕ), 0 < d ∧ ∀ r ∈ R, ∃ n : ℕ, (n:ℚ) = d * r + u := by
  let s := hR.toFinset
  let d := ∏ i ∈ s, Rat.den i
  have hd : 0 < d := prod_pos fun _ _ => Rat.den_pos _
  let t (r : ℚ) := (∏ i ∈ s.erase r, Rat.den i) * (r.num : ℤ)
  let u := ∑ i ∈ s, (t i).natAbs
  refine ⟨d,u,by positivity,fun r hr => ?_⟩
  have hr' : r ∈ s := hR.mem_toFinset.mpr hr
  have ht : (t r : ℚ) = d * r := by
    unfold t d
    rw [← prod_erase_mul _ Rat.den hr']
    push_cast
    rw [mul_assoc,Rat.den_mul_eq_num]
  have hu : (t r).natAbs ≤ u := single_le_sum (fun i _ => Nat.zero_le (t i).natAbs) hr'
  have hn : 0 ≤ t r + u := by omega
  refine ⟨(t r + u).toNat,?_⟩
  rw [← ht,← Int.cast_natCast (R:=ℚ) ((t r + u).toNat),Int.toNat_of_nonneg hn]
  push_cast
  rfl

variable {J : Type} [Fintype J]
def smaller (f : J → ℚ) (j : J) : ℕ := #(univ.filter fun i => f i < f j)

theorem smaller_le (f : J → ℚ) (j : J) : smaller f j ≤ Fintype.card J :=
  card_le_univ _

theorem smaller_lt (f : J → ℚ) {i j : J} (h : f i < f j) : smaller f i < smaller f j := by
  refine card_lt_card ⟨fun _ he => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp he).2 h⟩,?_⟩
  intro hh
  exact lt_irrefl _ (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,h⟩))).2

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

theorem same_price (z : Frame I (L.Box T)) (i : I) :
    T.price (L.x (L.fill T (step i z))) =
      T.price (L.x (L.fill T z)) + T.c ((L.cell T z.2.val).val i) := by
  change (L.cell T _).fit T.c _ = (L.cell T _).fit T.c _ + _
  rw [L.same,L.same,L.fill_step,map_add,L.lift,map_add]
  exact congrArg _ ((L.cell T z.2.val).fit_axis T.c i)

theorem rescale :
    ∃ (d : ℚ) (u : ℕ) (cost : S → ℕ) (h : M → ℕ),
      0 < d ∧ (∀ e, (cost e : ℚ) = d * T.c e + u) ∧
      ∀ m, (h m : ℚ) = d * T.price (L.x m) + (u : ℚ) * ((w m:ℚ) + 1) := by
  let f := fun j : L.Box T => T.price (L.x j.val)
  obtain ⟨d,u,hd,h⟩ := natural_weights (Set.range T.c ∪ Set.range f)
    ((Set.finite_range _).union (Set.finite_range _))
  choose c hc using (fun e => h _ (Or.inl (Set.mem_range_self e)))
  have hv (z : Frame I (L.Box T)) : ∃ k : ℕ, (k:ℚ) =
      d * T.price (L.x (L.fill T z)) + (u : ℚ) * ((w (L.fill T z):ℚ) + 1) := by
    revert z
    apply induct_frame
    · intro j
      obtain ⟨k,hk⟩ := h _ (Or.inr (Set.mem_range_self (f:=f) j))
      refine ⟨k + u * w j.val,?_⟩
      rw [L.fill_zero]
      push_cast
      rw [hk]
      unfold f
      ring
    · rintro i z ⟨k,hk⟩
      refine ⟨k + c ((L.cell T z.2.val).val i),?_⟩
      rw [Nat.cast_add,hk,hc,L.same_price,L.fill_step,map_add,L.one]
      push_cast
      ring
  have hm (m : M) : ∃ k : ℕ, (k:ℚ) =
      d * T.price (L.x m) + (u : ℚ) * ((w m : ℚ) + 1) := by
    obtain ⟨z,rfl⟩ := L.covers T m
    exact hv _
  choose r hr using hm
  exact ⟨d,u,c,r,hd,hc,hr⟩
end Lattice

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

def rank (m : M) : ℕ := smaller (fun P : Chart I v => P.fit T.c T.z) (L.cell T m)

theorem weights :
    ∃ (cost : S → ℕ) (h : M → ℕ),
      (∀ (z : Frame I (L.Box T)) (i : I), h (L.fill T (step i z)) =
        h (L.fill T z) + cost ((L.cell T z.2.val).val i)) ∧
      ∀ (m : M) (e : S), e ∉ Set.range (L.cell T m).val →
        h (m + a e) < h m + cost e := by
  obtain ⟨d,u,c,r,hd,hc,hr⟩ := L.rescale T
  let N := Fintype.card (Chart I v) + 1
  refine ⟨fun e => c e * N,fun m => r m * N + L.rank T m,?_,?_⟩
  · intro z i
    dsimp only
    have hs : r (L.fill T (step i z)) = r (L.fill T z) + c ((L.cell T z.2.val).val i) := by
      apply Nat.cast_injective (R:=ℚ)
      rw [Nat.cast_add,hr,hr,hc,L.same_price,L.fill_step,map_add,L.one]
      push_cast; ring
    rw [hs,Nat.add_mul]
    have ht : L.rank T (L.fill T (step i z)) = L.rank T (L.fill T z) := by
      unfold rank
      rw [L.same,L.same]; rfl
    rw [ht]; omega
  · intro m e he
    dsimp only
    have hu := T.line (L.x m) e
    have hh : ((r m : ℚ) + c e) - r (m + a e) =
        d * ((T.price (L.x m) + T.c e) - T.price (L.x m + v e)) := by
      rw [hr,hc,hr,map_add,L.lift,map_add,L.one]
      push_cast; ring
    rcases hu.eq_or_lt with h|h
    · have ht : L.rank T (m + a e) < L.rank T m := by
        apply smaller_lt
        change T.tie (L.x (m + a e)) < T.tie (L.x m)
        rw [map_add,L.lift]
        exact T.split (L.inner _) he h
      have hr' : r (m + a e) = r m + c e := by
        rw [h,sub_self,mul_zero] at hh
        exact_mod_cast (sub_eq_zero.mp hh).symm
      rw [hr',Nat.add_mul]
      omega
    · have hr' : r (m + a e) < r m + c e := by
        have hp := sub_pos.mp ((hh.symm) ▸ mul_pos hd (sub_pos.mpr h))
        exact_mod_cast hp
      have hl : L.rank T (m + a e) < N := Nat.lt_succ_of_le (smaller_le _ _)
      have hb := Nat.mul_le_mul_right N (show r (m + a e) + 1 ≤ r m + c e from hr')
      rw [Nat.add_mul,Nat.add_mul,one_mul] at hb
      omega
end Lattice

end

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

variable {I S V : Type} [AddCommGroup V] [Module ℚ V] {v : S → V}
variable {M : Type} [AddCommMonoid M] {a : S → M} {w : M →+ ℕ}

namespace Lattice
variable [Fintype I] [Fintype S] (L : Lattice v a w) (T : Scheme I v)

theorem subdivision :
    Nonempty (Cells I (fun j : L.Box T => w j.val) w a) := by
  obtain ⟨c,h,he,hl⟩ := L.weights T
  refine ⟨⟨L.index T,fun j => (L.cell T j.val).pick,c,h,L.one,?_,?_,?_⟩⟩
  · intro z i; exact L.fill_step T i z
  · intro z i
    rw [show (L.index T).equiv z + a ((L.cell T z.2.val).pick i) =
        L.fill T (step i z) from (L.fill_step T i z).symm]
    exact he z i
  · intro z e hne
    apply hl
    change e ∉ Set.range (L.cell T (L.fill T z)).val
    rw [L.same]
    exact hne

end Lattice

end

end HilbertStep

end TgfqtShortProof
