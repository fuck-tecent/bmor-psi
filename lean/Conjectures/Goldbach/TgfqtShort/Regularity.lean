import Conjectures.Goldbach.TgfqtShort.ToricWeight

/-
The torus for a prescribed product in each column.

After eliminating one row, the linear equations and the product equations
give a homogeneous Laurent polynomial. We exclude singular faces by counting
algebraically independent parameters. A Cauchy numerator controls those rows
which already lie on the required affine line.
-/

noncomputable section
namespace TgfqtShortProof

open Finset
section
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
abbrev Core (o : A) := {i : A // i ≠ o}
abbrev Axis (o : A) (B J : Type) := A × B ⊕ Core o × J
abbrev Key (A B J : Type) := (A × B) × Option J

def row (y : A × B) : Axis o B J → ℤ := singleZ (.inl y)

def col (i : A) (j : J) : Axis o B J → ℤ :=
  Sum.elim (fun _ => 0) (fun z =>
    if z.2 = j then (if z.1.val = i then 1 else 0) - (if o = i then 1 else 0) else 0)

def opt (i : A) : Option J → Axis o B J → ℤ
  | none => 0
  | some j => col o i j

def term (e : Key A B J) := row (J:=J) o e.1 + opt o e.1.1 e.2

theorem row_val (a b : A × B) :
    row (J:=J) o a (.inl b) = if b = a then 1 else 0 := by
  simp [row,singleZ,Pi.single_apply]

theorem row_rest (a : A × B) (z : Core o × J) : row o a (.inr z) = 0 := by
  simp [row,singleZ]

theorem col_single (i : Core o) (j : J) :
    col (B:=B) o i.val j = singleZ (.inr (i,j)) := by
  funext x
  rcases x with y|⟨k,l⟩
  · simp [col,singleZ]
  · by_cases h : k = i
    · subst k; simp [col,Ne.symm i.property,singleZ,Pi.single_apply]
    · have h' : k.val ≠ i.val := fun e => h (Subtype.ext e)
      simp [col,h,h',Ne.symm i.property,singleZ]

theorem term_left (e : Key A B J) (a : A × B) :
    term o e (.inl a) = if a = e.1 then 1 else 0 := by
  rcases e with ⟨b,_|j⟩ <;> simp [term,opt,col,row_val]

theorem sum_col [Fintype A] (j : J) : (∑ i, col (B:=B) o i j) = 0 := by
  funext x
  rcases x with y|⟨k,l⟩
  · simp [col]
  · by_cases h : l = j <;> simp [col,h,sum_sub_distrib]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
def pick (b : B) : Axis o B J → Key A B J
  | .inl y => (y,none)
  | .inr (i,j) => ((i.val,b),some j)

theorem pick_row (y : A × B) : term (J:=J) o (y,none) = row o y := add_zero _

theorem pick_col (b : B) (i : Core o) (j : J) :
    term o ((i.val,b),some j) - term o ((i.val,b),none) = singleZ (.inr (i,j)) := by
  rw [pick_row,term]
  exact (add_sub_cancel_left _ _).trans (col_single o i j)

variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]

theorem table_full :
    Submodule.span ℚ (Set.range (castQ (Axis o B J) ∘ term o)) = ⊤ := by
  let V := Submodule.span ℚ (Set.range (castQ (Axis o B J) ∘ term o))
  have ht (e : Key A B J) : castQ _ (term o e) ∈ V :=
    Submodule.subset_span (Set.mem_range_self (f:=castQ _ ∘ term o) e)
  have hf (i : Axis o B J) : castQ _ (singleZ i) ∈ V := by
    rcases i with y|⟨i,j⟩
    · change castQ _ (row (J:=J) o y) ∈ V
      rw [← pick_row]; exact ht _
    · rw [← pick_col o (Classical.arbitrary B) i j,map_sub]
      exact V.sub_mem (ht _) (ht _)
  apply top_unique
  intro x _
  have h : ∑ i, x i • castQ _ (singleZ i) = x := by
    funext j; simp [singleZ,coord_cast,Pi.single_apply]
  exact h ▸ V.sum_mem fun i _ => V.smul_mem _ (hf _)

def fan : Fan (Axis o B J) (Key A B J) where
  ray := term o
  linear := Sum.elim (fun _ => 1) (fun _ => 0)
  unit e := by simp [Fintype.sum_sum_type,term_left]
  full := table_full o

theorem marking (b : B) : (fan (J:=J) o).marking (p:=p) (pick o b) := by
  intro x y h
  have hx (z : A × B) : x (row (J:=J) o z) = y (row o z) := by
    rw [← pick_row];exact h (.inl z)
  have he (i : Axis o B J) : x (singleZ i) = y (singleZ i) := by
    rcases i with z|⟨i,j⟩
    · exact hx z
    · have ht : x (row (J:=J) o (i.val,b) + col o i.val j) =
          y (row o (i.val,b) + col o i.val j) := h (.inr (i,j))
      rw [AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,hx,col_single] at ht
      exact mul_left_cancel₀ (char_nz y _) ht
  apply AddChar.ext
  intro m
  rw [char_expansion,char_expansion y]
  exact prod_congr rfl fun i _ => by rw [he]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
def left (y : A × B) : (Axis o B J → ℤ) →+ ℤ where
  toFun m := m (.inl y)
  map_zero' := rfl
  map_add' _ _ := rfl

def raw (i : A) (j : J) : (Axis o B J → ℤ) →+ ℤ where
  toFun m := if hi : i ≠ o then m (.inr (⟨i,hi⟩,j)) else 0
  map_zero' := by split <;> rfl
  map_add' _ _ := by split <;> simp

def read (i u : A) (j : J) : (Axis o B J → ℤ) →+ ℤ := raw o i j - raw o u j

theorem raw_row (i : A) (j : J) (y : A × B) : raw o i j (row o y) = 0 := by
  simp [raw,row_rest]

theorem raw_col (i k : A) (j l : J) :
    raw (B:=B) o i j (col o k l) =
    if j = l then (if i = k then 1 else 0) - (if o = k then 1 else 0) else 0 := by
  by_cases h : i = o
  · subst i; simp [raw]
  · simp [raw,h,col]

theorem read_col (i u k : A) (j l : J) :
    read (B:=B) o i u j (col o k l) =
    if j = l then (if i = k then 1 else 0) - (if u = k then 1 else 0) else 0 := by
  simp only [read,AddMonoidHom.sub_apply,raw_col]
  split <;> abel

theorem read_term (i u : A) (j : J) (y : A × B) (l : Option J) :
    read o i u j (term o (y,l)) =
    if some j = l then (if i = y.1 then 1 else 0) - (if u = y.1 then 1 else 0) else 0 := by
  have h : read o i u j (row o y) = 0 := by simp [read,raw_row]
  cases l <;> simp [term,opt,h,read_col]

theorem term_inj [Nontrivial A] : Function.Injective (term (B:=B) (J:=J) o) := by
  rintro ⟨y,l⟩ ⟨z,k⟩ he
  have hy := congrFun he (.inl y)
  simp only [term_left] at hy
  by_cases h : y = z
  · subst z
    obtain ⟨u,hu⟩ := exists_ne y.1
    have hm (j : J) := congrArg (read o y.1 u j) he
    simp only [read_term,ite_eq_right hu,sub_zero] at hm
    congr 1
    cases l <;> cases k
    · rfl
    · rename_i j;simpa using hm j
    · rename_i j;simpa using hm j
    · rename_i j l
      by_contra hh
      simpa [hh] using hm j
  · simp [h] at hy
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]

variable {o}
abbrev Grid (o : A) (B J : Type) [Fintype B] [Fintype J] [Nonempty B] :=
  (fan (J:=J) (B:=B) o).cone

def pt (i : A) (b : B) (j : Option J) : Grid o B J := (fan o).point ((i,b),j)

theorem exchange (i : A) (b c : B) (j k : Option J) :
    pt (o:=o) i b j + pt i c k = pt i b k + pt i c j := by
  apply Subtype.ext
  change term o ((i,b),j) + term o ((i,c),k) = term o ((i,b),k) + term o ((i,c),j)
  simp only [term]
  abel

theorem sum_swap (b : A → B) (j k : Option J) :
    (∑ i, pt (o:=o) i (b i) j) = ∑ i, pt i (b i) k := by
  apply Subtype.ext
  change (fan o).cone.subtype (∑ i, pt (o:=o) i (b i) j) =
    (fan o).cone.subtype (∑ i, pt (o:=o) i (b i) k)
  rw [map_sum,map_sum]
  change (∑ i, term o ((i,b i),j)) = ∑ i, term o ((i,b i),k)
  have hv (t : Option J) : (∑ i, opt (B:=B) o i t) = 0 := by
    cases t
    · simp [opt]
    · exact sum_col o _
  simp only [term,sum_add_distrib,hv]

theorem mask_sum {G : Type} [AddCommMonoid G] (P : Mask G) (v : I → G) (s : Finset I) :
    P.onFace (∑ i ∈ s, v i) ↔ ∀ i ∈ s, P.onFace (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert i s hi ih => simp [sum_insert hi,P.add,ih]

variable (P : Mask (Grid o B J))

def active (y : A × B) := ∃ j, P.onFace (pt y.1 y.2 j)
def seen (i : A) (j : Option J) := ∃ b, P.onFace (pt i b j)

theorem visible (i : A) (b : B) (j : Option J) :
    P.onFace (pt i b j) ↔ active P (i,b) ∧ seen P i j := by
  refine ⟨fun h => ⟨⟨j,h⟩,⟨b,h⟩⟩,fun ⟨⟨k,hk⟩,⟨c,hc⟩⟩ => ?_⟩
  have ha := (P.add _ _).mpr ⟨show P.onFace (pt i b k) from hk,hc⟩
  rw [exchange] at ha
  exact ((P.add _ _).mp ha).1

theorem all_seen (j : Option J) (hj : ∀ i, seen P i j) (i : A) (k : Option J) :
    seen P i k := by
  unfold seen at hj
  choose b hb using hj
  have h := (mask_sum P (fun i => pt i (b i) j) univ).mpr (fun i _ => hb i)
  rw [sum_swap b j k,mask_sum] at h
  exact ⟨b i,h i (mem_univ i)⟩
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {P : Mask (Grid o B J)}

structure Plan (P : Mask (Grid o B J)) where
  ref : A → Option J
  anchor : A → B
  skip : J → A
  base : ∀ i j, seen P i j → P.onFace (pt i (anchor i) (ref i))
  prior : ∀ i, seen P i none → ref i = none
  missing : ∀ j, seen P (skip j) (some j) → ∀ i l, seen P i l

theorem plan_exists (P : Mask (Grid o B J)) : Nonempty (Plan P) := by
  have hh (i : A) : ∃ (r : Option J) (b : B),
      (∀ j, seen P i j → P.onFace (pt i b r)) ∧ (seen P i none → r = none) := by
    by_cases h : seen P i none
    · obtain ⟨b,hb⟩ := h
      exact ⟨none,b,fun _ _ => hb,fun _ => rfl⟩
    by_cases h' : ∃ j, seen P i j
    · obtain ⟨j,b,hb⟩ := h'
      exact ⟨j,b,fun _ _ => hb,fun h'' => (h h'').elim⟩
    exact ⟨none,Classical.arbitrary B,fun j hj => (h' ⟨j,hj⟩).elim,fun _ => rfl⟩
  have ht (j : J) : ∃ i, seen P i (some j) → ∀ k l, seen P k l := by
    by_cases h : ∀ i, seen P i (some j)
    · exact ⟨o,fun _ => all_seen P _ h⟩
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,fun h => (hi h).elim⟩
  choose r b hb using hh
  choose f hf using ht
  exact ⟨⟨r,b,f,fun i => (hb i).1,fun i => (hb i).2,hf⟩⟩

namespace Plan
variable (D : Plan P)

def extra (i : A) (j : J) := seen P i (some j) ∧ some j ≠ D.ref i ∧ i ≠ D.skip j

def keep (e : Key A B J) := (active P e.1 ∧ e.2 = D.ref e.1.1) ∨
  ∃ j : J, e.2 = some j ∧ e.1.2 = D.anchor e.1.1 ∧ D.extra e.1.1 j

def box := univ.filter D.keep

theorem mem_main {i : A} {b : B} (h : active P (i,b)) :
    ((i,b),D.ref i) ∈ D.box := mem_filter.mpr ⟨mem_univ _,Or.inl ⟨h,rfl⟩⟩

theorem mem_extra {i : A} {j : J} (h : D.extra i j) :
    ((i,D.anchor i),some j) ∈ D.box := mem_filter.mpr ⟨mem_univ _,Or.inr ⟨j,rfl,rfl,h⟩⟩

theorem cases_mem {i : A} {b : B} {l : Option J} (h : ((i,b),l) ∈ D.box) :
    (active P (i,b) ∧ l = D.ref i) ∨ ∃ j, l = some j ∧ b = D.anchor i ∧ D.extra i j :=
  (mem_filter.mp h).2

theorem on_face (e : Key A B J) (h : e ∈ D.box) : P.onFace ((fan o).point e) := by
  rcases e with ⟨⟨i,b⟩,l⟩
  apply (visible P i b l).mpr
  rcases D.cases_mem h with ⟨ha,rfl⟩|⟨j,rfl,rfl,hj⟩
  · exact ⟨ha,⟨D.anchor i,D.base i ha.choose ⟨b,Classical.choose_spec ha⟩⟩⟩
  · exact ⟨⟨_,D.base i _ hj.1⟩,hj.1⟩

end Plan
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {P : Mask (Grid o B J)}
namespace Plan
variable (D : Plan P)
def value (i : A) (j : J) : (Axis o B J → ℤ) →+ ℤ := read o i (D.skip j) j

theorem value_main {i : A} {j : J} (h : D.extra i j) (k : A) (b : B)
    (hb : active P (k,b)) : D.value i j (term o ((k,b),D.ref k)) = 0 := by
  rw [value, read_term]
  by_cases he : some j = D.ref k
  · have h1 : i ≠ k := by rintro rfl; exact h.2.1 he
    have h2 : D.skip j ≠ k := by
      rintro rfl
      have hs : seen P (D.skip j) (some j) :=
        ⟨D.anchor _,he.symm ▸ D.base _ _ ⟨b,hb.choose_spec⟩⟩
      rw [D.prior _ (D.missing j hs _ _)] at he
      contradiction
    simp [h1,h2]
  simp [he]

theorem value_extra {k : A} {l : J} (hl : D.extra k l) (i : A) (j : J) :
    D.value i j (term o ((k,D.anchor k),some l)) =
      if i = k ∧ j = l then 1 else 0 := by
  rw [value,read_term]
  by_cases h : j = l
  · subst j; simp [Ne.symm hl.2.2]
  simp [h]

def rowSum (i : A) : (Axis o B J → ℤ) →+ ℤ where
  toFun x := ∑ j ∈ univ.filter (D.extra i), D.value i j x
  map_zero' := by simp
  map_add' _ _ := by simp [sum_add_distrib]

theorem sum_main (i k : A) (b : B) (hb : active P (k,b)) :
    D.rowSum i (term o ((k,b),D.ref k)) = 0 := by
  simp only [rowSum,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  exact sum_eq_zero fun j hj => D.value_main (mem_filter.mp hj).2 _ _ hb

theorem sum_extra {k : A} {l : J} (hl : D.extra k l) (i : A) :
    D.rowSum i (term o ((k,D.anchor k),some l)) = if i = k then 1 else 0 := by
  simp only [rowSum,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  simp only [D.value_extra hl]
  by_cases h : i = k
  · subst i; simp [hl]
  simp [h]

def dual (e : Key A B J) : (Axis o B J → ℤ) →+ ℤ :=
  if e.2 = D.ref e.1.1 then
    left o e.1 - (if e.1.2 = D.anchor e.1.1 then D.rowSum e.1.1 else 0)
  else e.2.elim 0 (D.value e.1.1)
end Plan
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {P : Mask (Grid o B J)}
namespace Plan
variable (D : Plan P)
theorem dual_main (i : A) (b : B) :
    D.dual ((i,b),D.ref i) =
      left o (i,b) - (if b = D.anchor i then D.rowSum i else 0) := by simp [dual]

theorem dual_extra {i : A} {j : J} (hj : D.extra i j) :
    D.dual ((i,D.anchor i),some j) = D.value i j := by simp [dual,hj.2.1]

omit [Fintype A] [Fintype B] [Fintype J] [Nonempty B] in
theorem left_at (y : A × B) (e : Key A B J) :
    left o y (term o e) = if y = e.1 then 1 else 0 := term_left o e y

theorem unit (e : Key A B J) (he : e ∈ D.box) (f : Key A B J) (hf : f ∈ D.box) :
    D.dual e (term o f) = if e = f then 1 else 0 := by
  rcases e with ⟨⟨i,b⟩,l⟩
  rcases f with ⟨⟨k,c⟩,r⟩
  rcases D.cases_mem he with ⟨_,rfl⟩|⟨j,rfl,rfl,hj⟩ <;>
    rcases D.cases_mem hf with ⟨hc,rfl⟩|⟨t,rfl,rfl,ht⟩
  · rw [D.dual_main,AddMonoidHom.sub_apply,left_at]
    by_cases h : i = k
    · subst k
      by_cases hb : b = D.anchor i <;> simp [hb,D.sum_main _ _ _ hc]
    by_cases hb : b = D.anchor i <;> simp [hb,D.sum_main _ _ _ hc,h]
  · rw [D.dual_main,AddMonoidHom.sub_apply,left_at]
    by_cases h : i = k
    · subst k;by_cases hb : b = D.anchor i <;> simp [hb,D.sum_extra ht,Ne.symm ht.2.1]
    by_cases hb : b = D.anchor i <;> simp [hb,D.sum_extra ht,h]
  · rw [D.dual_extra hj,D.value_main hj _ _ hc]
    by_cases h : i = k
    · subst k; simp [hj.2.1]
    simp [h]
  · rw [D.dual_extra hj,D.value_extra ht]
    by_cases h : i = k
    · subst k; simp
    simp [h]
end Plan
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {P : Mask (Grid o B J)}
namespace Plan
variable (D : Plan P)
def project : (Axis o B J → ℤ) →+ (Axis o B J → ℤ) where
  toFun m := ∑ e ∈ D.box, D.dual e m • term o e
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul,sum_add_distrib]

theorem project_fix {e : Key A B J} (h : e ∈ D.box) :
    D.project (term o e) = term o e := by
  change (∑ f ∈ D.box, D.dual f (term o e) • term o f) = _
  rw [sum_eq_single_of_mem e h]
  · rw [D.unit _ h _ h,ite_eq_left rfl,one_smul]
  intro f hf hfe
  rw [D.unit _ hf _ h,ite_eq_right hfe,zero_smul]

theorem step (i : A) (j : J) (hj : seen P i (some j)) (hne : i ≠ D.skip j) :
    D.project (col o i j - opt o i (D.ref i)) = col o i j - opt o i (D.ref i) := by
  by_cases he : some j = D.ref i
  · rw [← he]; simp [opt]
  have ha : active P (i,D.anchor i) := ⟨_,D.base _ _ hj⟩
  have hx : col (B:=B) o i j - opt o i (D.ref i) =
      term o ((i,D.anchor i),some j) - term o ((i,D.anchor i),D.ref i) := by
    simp [term,opt]
  rw [hx,map_sub,D.project_fix (D.mem_main ha),
    D.project_fix (D.mem_extra ⟨hj,he,hne⟩)]

theorem step_all (i : A) (j : J) (hj : seen P i (some j)) :
    D.project (col o i j - opt o i (D.ref i)) = col o i j - opt o i (D.ref i) := by
  by_cases h : i ≠ D.skip j
  · exact D.step _ _ hj h
  rw [not_ne_iff] at h
  subst i
  have ha := D.missing _ hj
  have hr (u : A) := D.prior u (ha u _)
  rw [hr,opt,sub_zero]
  have he := congrArg D.project (sum_col (B:=B) o j)
  rw [map_sum,map_zero,← sum_col o j] at he
  rw [← add_sum_erase _ _ (mem_univ (D.skip j)),
      ← add_sum_erase _ (fun i => col (B:=B) o i j) (mem_univ (D.skip j))] at he
  have hu (i : A) (hi : i ∈ univ.erase (D.skip j)) :
      D.project (col o i j) = col o i j := by
    have hx := D.step i j (ha i _) (mem_erase.mp hi).1
    rw [hr,opt,sub_zero] at hx
    exact hx
  rw [sum_congr rfl hu] at he
  exact add_right_cancel he
end Plan
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {P : Mask (Grid o B J)}

theorem Plan.recover (D : Plan P) (e : Key A B J) (h : P.onFace ((fan o).point e)) :
    D.project (term o e) = term o e := by
  rcases e with ⟨⟨i,b⟩,l⟩
  obtain ⟨ha,hs⟩ := (visible P i b l).mp h
  have hm := D.project_fix (D.mem_main ha)
  cases l with
  | none => rwa [D.prior i hs] at hm
  | some j =>
    have he : term o ((i,b),some j) =
        term o ((i,b),D.ref i) + (col o i j - opt o i (D.ref i)) := by
      simp only [term,opt];abel
    rw [he,map_add,hm,D.step_all _ _ hs]

theorem table_unimod (o : A) : (fan (B:=B) (J:=J) o).unimod := by
  intro Q
  obtain ⟨D⟩ := plan_exists Q
  refine ⟨⟨D.box,D.dual,D.on_face,?_,D.recover⟩⟩
  intro i hi j hj
  rw [show (fan o).ray j = term o j from rfl,D.unit i hi j hj]
  split <;> simp_all
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

def moved : Axis o B J → Axis o B J → ℤ
  | .inl (i,b) => row o (σ.symm i,b)
  | .inr (i,j) => col o (σ.symm i.val) (τ.symm j)

def act : Module.End ℤ (Axis o B J → ℤ) where
  toFun x := ∑ i, x i • moved o σ τ i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

theorem act_single (i : Axis o B J) : act o σ τ (singleZ i) = moved o σ τ i := by
  change (∑ k, singleZ i k • moved o σ τ k) = _
  simp [singleZ,Pi.single_apply,ite_smul]

theorem act_row (i : A) (b : B) :
    act o σ τ (row o (i,b)) = row o (σ.symm i,b) := act_single o σ τ (.inl (i,b))

theorem act_col (i : A) (j : J) :
    act (B:=B) o σ τ (col o i j) = col o (σ.symm i) (τ.symm j) := by
  have h (k : A) (hk : k ≠ o) :
      act (B:=B) o σ τ (col o k j) = col o (σ.symm k) (τ.symm j) := by
    rw [col_single o (⟨k,hk⟩ : Core o),act_single]; rfl
  by_cases he : i ≠ o
  · exact h i he
  rw [not_ne_iff] at he
  subst i
  have ha := congrArg (act (B:=B) o σ τ) (sum_col (B:=B) o j)
  rw [map_sum,map_zero,← sum_col o (τ.symm j),← Equiv.sum_comp σ.symm
    (fun k => col (B:=B) o k (τ.symm j))] at ha
  rw [← add_sum_erase _ _ (mem_univ o),
      ← add_sum_erase _ (fun k => col (B:=B) o (σ.symm k) (τ.symm j)) (mem_univ o)] at ha
  have hr (k : A) (hk : k ∈ univ.erase o) := h k (mem_erase.mp hk).1
  rw [sum_congr rfl hr] at ha
  exact add_right_cancel ha

def spin [Nonempty B] : Spin (fan (B:=B) o (J:=J)) where
  l := act o σ τ
  e := Equiv.prodCongr (Equiv.prodCongr σ.symm (Equiv.refl B)) (Equiv.optionCongr τ.symm)
  ray := by
    rintro ⟨⟨i,b⟩,_|j⟩ <;> change act o σ τ (term o _) = term o _ <;>
      simp [term,opt,act_row,act_col] <;> rfl
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {L : Type} [Field L]

def damp (t : A → J → L) (i : A) : Option J → L
  | none => 1
  | some j => t i j

def coef (c : A → B → Option J → L) (t : A → J → L) (e : Key A B J) : L :=
  c e.1.1 e.1.2 e.2 * damp t e.1.1 e.2

def sample (χ : AddChar (Grid o B J) L) (t : A → J → L)
    (i : A) (b : B) (l : Option J) := damp t i l * χ (pt i b l)

variable {c : A → B → Option J → L} {t : A → J → L} {χ : AddChar (Grid o B J) L}

theorem balance (h : stationary (fan o) (coef c t) χ) (i : A) (b : B) :
    ∑ j, c i b j * sample χ t i b j = 0 := by
  have he := stationary_along h (left o (J:=J) (i,b))
  rw [Fintype.sum_prod_type,sum_eq_single (i,b)] at he
  · simp only [fan,Plan.left_at,ite_true,Int.cast_one,one_mul] at he
    simp only [coef,sample,mul_assoc] at he ⊢
    exact he
  · intro y _ hy
    apply sum_eq_zero
    intro l _
    simp [fan,Plan.left_at,Ne.symm hy]
  simp

theorem flow (h : stationary (fan o) (coef c t) χ) (i k : A) (j : J) :
    ∑ b, c i b (some j) * sample χ t i b (some j) =
      ∑ b, c k b (some j) * sample χ t k b (some j) := by
  have he := stationary_along h (read o (B:=B) i k j)
  rw [Fintype.sum_prod_type] at he
  have hf (y : A × B) :
      (∑ l, ((read o i k j (term o (y,l)):L) * coef c t (y,l)) *
        χ ((fan o).point (y,l))) =
        ((if i = y.1 then 1 else 0) - (if k = y.1 then 1 else 0)) *
        (c y.1 y.2 (some j) * sample χ t y.1 y.2 (some j)) := by
    rw [sum_eq_single (some j)]
    · simp [read_term,coef,sample,pt,mul_assoc]
    · intro l _ hl
      simp [read_term,Ne.symm hl]
    simp
  change (∑ y : A × B, ∑ l, ((read o i k j (term o (y,l)):L) * coef c t (y,l)) *
        χ ((fan o).point (y,l))) = 0 at he
  simp only [hf,Fintype.sum_prod_type,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib] at he
  have ha (a : A) :
      (∑ x, ∑ y, if a = x then c x y (some j) * sample χ t x y (some j) else 0) =
        ∑ y, c a y (some j) * sample χ t a y (some j) := by rw [sum_comm]; simp
  rw [ha i,ha k] at he
  exact sub_eq_zero.mp he
end Table

end

/- Separate the zero column flow from the case where a defect is present. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {L : Type} [Field L]
variable {c : A → B → Option J → L} {t : A → J → L} {χ : AddChar (Grid o B J) L}

theorem sample_rank (χ : AddChar (Grid o B J) L) (t : A → J → L) (i : A) (b a : B)
    (j k : Option J) :
    sample χ t i b j * sample χ t i a k = sample χ t i b k * sample χ t i a j := by
  simp only [sample]
  calc
    _ = (damp t i j * damp t i k) * χ (pt i b j + pt i a k) := by
      rw [AddChar.map_add_eq_mul];ring
    _ = _ := by rw [exchange,AddChar.map_add_eq_mul];ring

theorem sample_outer (χ : AddChar (Grid o B J) L) (t : A → J → L) (i : A)
    {a : B} {k : Option J} (hk : sample χ t i a k ≠ 0) :
    ∃ (X : Option J → L) (Y : B → L), X k = 1 ∧ Y a ≠ 0 ∧
      ∀ b j, sample χ t i b j = Y b * X j := by
  refine ⟨fun j => sample χ t i a j / sample χ t i a k,
    fun b => sample χ t i b k,div_self hk,hk,fun b j => ?_⟩
  rw [← mul_div_assoc,eq_div_iff hk,sample_rank]

theorem sample_prod (χ : AddChar (Grid o B J) L) (t : A → J → L) (a : A → B)
    (j : J) :
    (∏ i, sample χ t i (a i) (some j)) =
      (∏ i, t i j) * ∏ i, sample χ t i (a i) none := by
  simp only [sample,damp,one_mul,prod_mul_distrib]
  rw [← basis_sum,← basis_sum, sum_swap a (some j) none]

theorem sample_cols (h : stationary (fan o) (coef c t) χ) (i : A)
    (hz : ∀ j, (∑ b, c i b (some j) * sample χ t i b (some j)) = 0) (l : Option J) :
    ∑ b, c i b l * sample χ t i b l = 0 := by
  cases l with
  | some j => exact hz j
  | none =>
    have he := sum_eq_zero (s:=univ) (fun b _ => balance h i b)
    rw [sum_comm,Fintype.sum_option] at he
    simp only [hz,sum_const_zero,add_zero] at he
    exact he
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {L : Type} [Field L]
variable {c : A → B → Option J → L} {t : A → J → L} {χ : AddChar (Grid o B J) L}

def RowGood (d : B → Option J → L) := ∀ (X : Option J → L) (Y : B → L),
  (∃ j, X j ≠ 0) → (∃ b, Y b ≠ 0) →
  (∀ b, Y b ≠ 0 → ∑ j, d b j * X j = 0) →
  (∀ j, X j ≠ 0 → ∑ b, d b j * Y b = 0) → False

structure Defect (c : A → B → Option J → L) (β : J → L) where
  T : A → J → L
  Y : A → B → L
  v : J → L
  nz : ∃ j, v j ≠ 0
  prod : ∀ j, (∏ i, T i j) = β j
  lines : ∀ i b, Y i b ≠ 0 → c i b none + ∑ j, c i b (some j) * T i j = 0
  cols : ∀ i j, T i j * ∑ b, c i b (some j) * Y i b = v j

def flux (c : A → B → Option J → L) (χ : AddChar (Grid o B J) L) (t : A → J → L)
    (i : A) (j : J) := ∑ b, c i b (some j) * sample χ t i b (some j)

theorem flux_some (h : stationary (fan o) (coef c t) χ) (i : A) (hG : RowGood (c i))
    {a : B} {k : Option J} (hk : sample χ t i a k ≠ 0) :
    ∃ j, flux c χ t i j ≠ 0 := by
  by_contra! h0
  obtain ⟨X,Y,hX,hY,he⟩ := sample_outer χ t i hk
  apply hG X Y ⟨k,hX ▸ one_ne_zero⟩ ⟨a,hY⟩
  · intro b hb
    have hr := balance h i b
    simp only [he,mul_left_comm (c i b _) (Y b),← Finset.mul_sum] at hr
    exact (mul_eq_zero.mp hr).resolve_left hb
  intro l hl
  have hr := sample_cols h i h0 l
  simp only [he,← mul_assoc,← Finset.sum_mul] at hr
  exact (mul_eq_zero.mp hr).resolve_right hl

theorem flux_pivot (h : stationary (fan o) (coef c t) χ)
    {i : A} {j : J} (hj : flux c χ t i j ≠ 0) :
    ∃ a : A → B, ∀ k, sample χ t k (a k) none ≠ 0 := by
  have hu (k : A) : ∃ b : B, sample χ t k b (some j) ≠ 0 := by
    by_contra! hh
    apply hj
    rw [flux,flow h i k]
    simp [hh]
  choose a ha using hu
  have hm := prod_ne_zero_iff.mpr (fun k (_ : k ∈ univ) => ha k)
  rw [sample_prod] at hm
  exact ⟨a,fun k => prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hm).2 k (mem_univ _)⟩
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} (o : A)
variable [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable {o} {L : Type} [Field L]
variable {c : A → B → Option J → L} {t : A → J → L} {χ : AddChar (Grid o B J) L}

theorem defect_of_flux (h : stationary (fan o) (coef c t) χ) {β : J → L}
    (ht : ∀ j, (∏ i, t i j) = β j) {k : A} {l : J} (hl : flux c χ t k l ≠ 0) :
    Nonempty (Defect c β) := by
  obtain ⟨a,ha⟩ := flux_pivot h hl
  choose X Y hX hY he using fun i => sample_outer χ t i (ha i)
  refine ⟨⟨fun i j => X i (some j),Y,flux c χ t k,⟨l,hl⟩,?_,?_,?_⟩⟩
  · intro j
    have h0 := sample_prod χ t a j
    simp only [he,hX,mul_one,prod_mul_distrib,ht] at h0
    rw [mul_comm (β j)] at h0
    exact mul_left_cancel₀ (prod_ne_zero_iff.mpr fun i _ => hY i) h0
  · intro i b hb
    have hr := balance h i b
    simp only [he,mul_left_comm (c i b _) (Y i b),← Finset.mul_sum] at hr
    have hv := (mul_eq_zero.mp hr).resolve_left hb
    rw [Fintype.sum_option,hX,mul_one] at hv
    exact hv
  intro i j
  rw [flux,flow h k i,Finset.mul_sum]
  exact sum_congr rfl fun b _ => by rw [he];ring

theorem criterion {β : J → L} (hG : ∀ i, RowGood (c i)) (hD : IsEmpty (Defect c β))
    (ht : ∀ j, (∏ i, t i j) = β j) (hn : ∀ j, β j ≠ 0) :
    (fan o).ND (coef c t) := by
  intro f h0 hm hh
  let x : AddChar (Grid o B J) L := ⟨f,h0,hm⟩
  have h : stationary (fan o) (coef c t) x := hh
  rintro ⟨⟨i,b⟩,l⟩
  by_contra hne
  have he : damp t i l ≠ 0 := by
    cases l with
    | none => exact one_ne_zero
    | some j => exact prod_ne_zero_iff.mp ((ht j).symm ▸ hn j) i (mem_univ _)
  have hx : sample x t i b l ≠ 0 := mul_ne_zero he hne
  obtain ⟨j,hj⟩ := flux_some h i (hG i) hx
  exact hD.false (Classical.choice (defect_of_flux h ht hj))
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]

theorem match_variables (x : I → L) (y : I → E) (hx : AlgebraicIndependent k x)
    (hy : AlgebraicIndependent k y) :
    ∃ f : IntermediateField.adjoin k (Set.range x) →ₐ[k] E,
      ∀ i, f ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ = y i := by
  let f := (IntermediateField.adjoin k (Set.range y)).val.comp
    (hx.aevalEquivField.symm.trans hy.aevalEquivField).toAlgHom
  refine ⟨f,fun i => ?_⟩
  let t := algebraMap (MvPolynomial I k) (FractionRing (MvPolynomial I k)) (MvPolynomial.X i)
  have he : hx.aevalEquivField t = ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩ :=
    Subtype.ext ((hx.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _))
  rw [← he]
  change (hy.aevalEquivField (hx.aevalEquivField.symm (hx.aevalEquivField t))).val = _
  rw [AlgEquiv.symm_apply_apply]
  exact (hy.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X _ _)

theorem varied [IsAlgClosed E] (x : I → L) (y : I → E) (hx : IsTranscendenceBasis k x)
    (hy : AlgebraicIndependent k y) : ∃ f : L →ₐ[k] E, ∀ i, f (x i) = y i := by
  obtain ⟨f,hf⟩ := match_variables x y hx.1 hy
  have := hx.isAlgebraic_field
  obtain ⟨g,hg⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E:=L) f
  rw [← hg] at hf
  exact ⟨g,hf⟩

theorem many_vars (k I : Type) [Field k] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E)
      (x : I → E), AlgebraicIndependent k x := by
  let R := MvPolynomial I k
  let F := FractionRing R
  let U := AlgebraicClosure F
  let f := IsScalarTower.toAlgHom k R F
  let g := IsScalarTower.toAlgHom k F U
  have hf : Function.Injective f := IsFractionRing.injective R F
  exact ⟨U,_,_,inferInstance,_,((MvPolynomial.algebraicIndependent_X I k).map' hf).map' g.injective⟩

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]

theorem many_maps {x : L} (hx : Transcendental k x) (I : Type) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E)
      (f : I → L →ₐ[k] E), Function.Injective (fun i => f i x) := by
  have h : AlgebraicIndepOn k id ({x} : Set L) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set L))).mpr hx
  obtain ⟨T,hT,ht⟩ := exists_isTranscendenceBasis_superset h
  obtain ⟨U,fU,aU,gU,y,hy⟩ := many_vars k (I × T)
  choose f hf using fun i : I => varied _ _ ht
    (hy.comp (fun t : T => (i,t)) (fun _ _ h => congrArg Prod.snd h))
  refine ⟨U,_,_,f,?_⟩
  let u : T := ⟨x,hT rfl⟩
  intro i j he
  have hv : y (i,u) = y (j,u) := (hf i u).symm.trans (he.trans (hf j u))
  exact congrArg Prod.fst (hy.injective hv)

end

end Toric

end

section
open scoped Classical Topology BigOperators

/- Recover a tuple up to algebraicity from products at distinct labels. -/

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

def factor (α : J → K) (e : ℕ) (j : J) : K[X] := (X - C (α j)) ^ e

omit [Fintype J] in
theorem factor_degree (α : J → K) (e : ℕ) (j : J) :
    (factor α e j).natDegree = e := by
  rw [factor, natDegree_pow, natDegree_X_sub_C, mul_one]

theorem parts {α : J → K} (hα : Function.Injective α) {e : ℕ}
    (p : K[X]) (hp : p.natDegree < Fintype.card J * e) :
    ∃ u : J → K[X], p = ∑ j, u j ∧
      (∀ j, (u j).natDegree < Fintype.card J * e) ∧
      ∀ j k, k ≠ j → factor α e k ∣ u j := by
  let f := factor α e
  let H := ∏ j, f j
  have hc : Pairwise fun i j => IsCoprime (f i) (f j) := by
    intro i j hij
    exact (pairwise_coprime_X_sub_C hα hij).pow
  have hH : H.natDegree = Fintype.card J * e := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp [f, factor_degree]
  have hpos : H.natDegree ≠ 0 := by omega
  let G (j : J) := ∏ i ∈ univ.erase j, f i
  have hG (j : J) : IsCoprime (f j) (G j) :=
    IsCoprime.prod_right fun i hi => hc (mem_erase.mp hi).1.symm
  choose s t hst using hG
  let v (j : J) := p * t j * G j
  let u (j : J) := v j % H
  have hu (j : J) : H ∣ v j - u j :=
    ⟨v j / H, sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod _ _).symm⟩
  have hv (j k : J) (hk : k ≠ j) : f k ∣ u j := by
    have hk' : f k ∣ G j := dvd_prod_of_mem f (mem_erase.mpr ⟨hk,mem_univ _⟩)
    exact (dvd_sub_right (dvd_mul_of_dvd_right hk' (p*t j))).mp
      ((dvd_prod_of_mem f (mem_univ k)).trans (hu j))
  have hu' (j : J) : (u j).natDegree < Fintype.card J * e := by
    rw [← hH]
    exact natDegree_mod_lt _ hpos
  refine ⟨u, ?_, hu', hv⟩
  have hd : H ∣ p - ∑ j, u j := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ h => hc h) ?_
    intro j hj
    have hd : f j ∣ p - v j := by
      refine ⟨p * s j, ?_⟩
      unfold v
      linear_combination -p * hst j
    have hd' := dvd_add hd ((dvd_prod_of_mem f hj).trans (hu j))
    rw [sub_add_sub_cancel] at hd'
    have hs : f j ∣ ∑ i ∈ univ.erase j, u i := dvd_sum fun i hi =>
      hv i j (mem_erase.mp hi).1.symm
    rw [sum_erase_eq_sub hj] at hs
    have ho := dvd_sub hd' hs
    rwa [sub_sub_sub_cancel_right] at ho
  by_contra hn
  have hle := natDegree_le_of_dvd hd (sub_ne_zero.mpr hn)
  have hx := natDegree_sum_le_of_forall_le univ u
    (n:=Fintype.card J * e - 1) (fun j _ => Nat.le_sub_one_of_lt (hu' j))
  have hy := natDegree_sub_le p (∑ j, u j)
  omega

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

def ev (x : R → I → K) (p : I → K[X]) : R → K :=
  fun s => ∏ i, (p i).eval (x s i)

def word (x : R → I → K) (d : I → ℕ) (u : ∀ i, Fin (d i)) : R → K :=
  fun s => ∏ i, (x s i)^(u i).val

def box (x : R → I → K) (d : I → ℕ) : Submodule K (R → K) :=
  Submodule.span K (Set.range (word x d))

theorem box_word (x : R → I → K) (d : I → ℕ) (u : ∀ i, Fin (d i)) :
    word x d u ∈ box x d := Submodule.subset_span (Set.mem_range_self u)

theorem box_ev (x : R → I → K) (d : I → ℕ) (p : I → K[X])
    (hp : ∀ i, (p i).natDegree < d i) : ev x p ∈ box x d := by
  have h : ev x p = ∑ u : ∀ i, Fin (d i),
      (∏ i, (p i).coeff (u i).val) • word x d u := by
    funext s
    have hu (i : I) : (p i).eval (x s i) =
        ∑ k : Fin (d i), (p i).coeff k.val * (x s i)^k.val := by
      rw [eval_eq_sum_range' (hp i)]
      exact (Fin.sum_univ_eq_sum_range (fun v => (p i).coeff v * (x s i)^v) _).symm
    simp_rw [ev, hu]
    rw [Fintype.prod_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun u _ => by rw [prod_mul_distrib]; rfl
  rw [h]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (box_word x d u)

theorem ev_parts (x : R → I → K) {p : I → K[X]} {u : I → J → K[X]}
    (hu : ∀ i, p i = ∑ j, u i j) :
    ev x p = ∑ v : I → J, ev x (fun i => u i (v i)) := by
  funext s
  have hw (i : I) : (p i).eval (x s i) = ∑ j, (u i j).eval (x s i) := by
    rw [hu i]
    exact map_sum (evalRingHom (x s i)) _ _
  unfold ev
  rw [Finset.sum_apply]
  simp_rw [hw]
  exact Fintype.prod_sum _

theorem ex_free (hIJ : Fintype.card I ≤ Fintype.card J) (l : I) (v : I → J) :
    ∃ j, ∀ i, i ≠ l → j ≠ v i := by
  have hh := card_erase_of_mem (mem_univ l)
  have hp := Fintype.card_pos_iff.mpr ⟨l⟩
  have hx : ((univ.erase l).image v).card < (univ : Finset J).card := by
    have h := card_image_le (f:=v) (s:=univ.erase l)
    rw [card_univ] at hh ⊢
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hx
  exact ⟨j,fun i hi h => hj (mem_image.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,h.symm⟩)⟩

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

theorem div_degree {d : ℕ} {f u : K[X]} (hf : 0 < f.natDegree)
    (hd : 0 < d) (hu : u.natDegree ≤ d) : (u / f).natDegree < d := by
  by_cases h : u / f = 0
  · rwa [h,natDegree_zero]
  have hf' : f ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hf; omega
  have hx := natDegree_mod_lt u hf.ne'
  have hu' : f * (u / f) = u - (u % f) :=
    eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod _ _)
  have hle := natDegree_sub_le u (u % f)
  rw [← hu',natDegree_mul hf' h] at hle
  omega

def condition (α : J → K) (e : I → ℕ) (b : J → K) (x : R → I → K) : Prop :=
  ∀ s j, (∏ i, (x s i - α j)^(e i)) = b j

def bound (J : Type) [Fintype J] (e : I → ℕ) (i : I) := Fintype.card J * e i

theorem lower {α : J → K} {e : I → ℕ} {b : J → K} {x : R → I → K}
    (he : ∀ i, 0 < e i) (hx : condition α e b x)
    (p : I → K[X]) (hp : ∀ i, (p i).natDegree < bound J e i) (l : I) (j : J)
    (hd : ∀ i, i ≠ l → factor α (e i) j ∣ p i) :
    (fun s => x s l * ev x p s) ∈ box x (bound J e) := by
  let f (i : I) := factor α (e i) j
  let u (i : I) := if i = l then X * p i else p i
  let r (i : I) := if i = l then u i % f i else p i
  let q (i : I) := u i / f i
  have hf (i : I) : 0 < (f i).natDegree := by rw [factor_degree]; exact he i
  have hr (i : I) : (r i).natDegree < bound J e i := by
    unfold r
    split
    · refine lt_of_lt_of_le (natDegree_mod_lt _ (hf i).ne') ?_
      rw [factor_degree]
      exact Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨j⟩)
    · exact hp i
  have hq (i : I) : (q i).natDegree < bound J e i := by
    refine div_degree (hf i) (Nat.zero_lt_of_lt (hp i)) ?_
    have h := hp i
    unfold u
    split
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · exact h.le
  have hl : X * p l = r l + f l * q l := by
    simp [r,u,q,EuclideanDomain.mod_add_div]
  have hu (i : I) (hi : i ≠ l) : f i * q i = p i := by
    simp only [q,u,hi,↓reduceIte]
    have h := EuclideanDomain.div_add_mod (p i) (f i)
    rwa [EuclideanDomain.mod_eq_zero.mpr (hd i hi), add_zero] at h
  have hw : (fun s => x s l * ev x p s) = ev x r + b j • ev x q := by
    funext s
    have H : b j = ∏ i, (f i).eval (x s i) := by
      rw [← hx s j]
      simp only [f,factor,eval_pow,eval_sub,eval_X,eval_C]
    have A := congrArg (Polynomial.eval (x s l)) hl
    rw [eval_mul, eval_X, eval_add] at A
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, H, ← prod_mul_distrib, ← eval_mul]
    rw [← mul_prod_erase _ _ (mem_univ l), ← mul_assoc, A, add_mul,
      ← mul_prod_erase _ (fun i => (r i).eval (x s i)) (mem_univ l),
      ← mul_prod_erase _ (fun i => (f i*q i).eval (x s i)) (mem_univ l)]
    congr 2
    · exact Finset.prod_congr rfl fun i hi => by rw [show r i = p i by simp [r,(mem_erase.mp hi).1]]
    · exact Finset.prod_congr rfl fun i hi => by rw [hu i (mem_erase.mp hi).1]
  rw [hw]
  exact Submodule.add_mem _ (box_ev x _ r hr)
    (Submodule.smul_mem _ _ (box_ev x _ q hq))

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

theorem stable_word {α : J → K} {e : I → ℕ} {b : J → K} {x : R → I → K}
    (hα : Function.Injective α) (he : ∀ i, 0 < e i) (hx : condition α e b x)
    (hIJ : Fintype.card I ≤ Fintype.card J)
    (l : I) (z : ∀ i, Fin (bound J e i)) :
    (fun s => x s l * word x (bound J e) z s) ∈ box x (bound J e) := by
  let p (i : I) : K[X] := X^(z i).val
  have hw : word x (bound J e) z = ev x p := by
    funext s
    simp only [ev,p,eval_pow,eval_X,word]
  have hp (i : I) : (p i).natDegree < Fintype.card J * e i := by
    rw [natDegree_X_pow]
    exact (z i).isLt
  choose u hu hdeg hd using fun i => parts hα (p i) (hp i)
  have hw' : (fun s => x s l * word x (bound J e) z s) =
      ∑ v : I → J, (fun s => x s l * ev x (fun i => u i (v i)) s) := by
    funext s
    rw [hw, ev_parts x hu, Finset.sum_apply, Finset.sum_apply, mul_sum]
  rw [hw']
  apply Submodule.sum_mem
  intro v _
  obtain ⟨j,hj⟩ := ex_free hIJ l v
  exact lower he hx _ (fun i => hdeg i (v i)) l j (fun i hi => hd i (v i) j (hj i hi))

theorem stable {α : J → K} {e : I → ℕ} {b : J → K} {x : R → I → K}
    (hα : Function.Injective α) (he : ∀ i, 0 < e i) (hx : condition α e b x)
    (hIJ : Fintype.card I ≤ Fintype.card J) (l : I)
    {w : R → K} (hw : w ∈ box x (bound J e)) :
    (fun s => x s l * w s) ∈ box x (bound J e) := by
  unfold box at hw
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨z,rfl⟩ := hu
    exact stable_word hα he hx hIJ l z
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    simp only [Pi.add_apply, mul_add]
    exact Submodule.add_mem _ hu hv
  | smul a u _ hu =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (x _ l) a]
    exact Submodule.smul_mem _ a hu

theorem spans_one {x : R → I → K} {d : I → ℕ} (hd : ∀ i, 0 < d i) :
    (fun _ => (1:K)) ∈ box x d := by
  let z : ∀ i, Fin (d i) := fun i => ⟨0,hd i⟩
  have h : word x d z = fun _ => (1:K) := by funext s; simp [word,z]
  exact h ▸ box_word x d z

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

omit [Fintype I] in
theorem interpolate {x : R → I → K} {V : Submodule K (R → K)}
    (hx : Function.Injective x) (h1 : (fun _ => (1:K)) ∈ V)
    (hs : ∀ i (w : R → K), w ∈ V → (fun s => x s i * w s) ∈ V)
    (s : R) (T : Finset R) (hT : s ∉ T) :
    ∃ w ∈ V, w s = (1:K) ∧ ∀ t ∈ T, w t = 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨_,h1,rfl,by simp⟩
  | @insert t T _ ih =>
    rw [mem_insert, not_or] at hT
    obtain ⟨w,hw,hws,hwt⟩ := ih hT.2
    obtain ⟨i,hi⟩ : ∃ i, x s i ≠ x t i :=
      not_forall.mp fun h => hT.1 (hx (funext h))
    let a := x s i - x t i
    have ha : a ≠ 0 := sub_ne_zero.mpr hi
    refine ⟨_,V.smul_mem a⁻¹ (V.sub_mem (hs i w hw) (V.smul_mem (x t i) hw)),?_,?_⟩
    · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hws,mul_one]
      exact inv_mul_cancel₀ ha
    · intro u hu
      rcases mem_insert.mp hu with rfl | h
      · simp
      · simp [hwt u h]

omit [Fintype I] in
theorem full_space [Fintype R] {x : R → I → K} {V : Submodule K (R → K)}
    (hx : Function.Injective x) (h1 : (fun _ => (1:K)) ∈ V)
    (hs : ∀ i (w : R → K), w ∈ V → (fun s => x s i * w s) ∈ V) :
    V = ⊤ := by
  choose w hw hw1 hw0 using fun s =>
    interpolate hx h1 hs s (univ.erase s) (notMem_erase _ _)
  refine eq_top_iff.mpr fun u _ => ?_
  have hu : u = ∑ t, u t • w t := by
    funext s
    rw [Finset.sum_apply,sum_eq_single s]
    · simp [hw1]
    · intro t _ ht
      simp [hw0 t s (mem_erase.mpr ⟨ht.symm,mem_univ _⟩)]
    · simp
  rw [hu]
  exact V.sum_mem fun i _ => V.smul_mem _ (hw i)

theorem card [Fintype R] {α : J → K} {e : I → ℕ} {b : J → K} {x : R → I → K}
    (hα : Function.Injective α) (he : ∀ i, 0 < e i) (hx : condition α e b x)
    (hIJ : Fintype.card I ≤ Fintype.card J) (hi : Function.Injective x) :
    Fintype.card R ≤ ∏ i, Fintype.card J * e i := by
  have h1 : ∀ i, 0 < bound J e i :=
    fun i => Nat.mul_pos ((Fintype.card_pos_iff.mpr ⟨i⟩).trans_le hIJ) (he i)
  have hv : box x (bound J e) = ⊤ :=
    full_space hi (spans_one h1) (fun i _ => stable hα he hx hIJ i)
  have h : Module.finrank K (box x (bound J e)) ≤ Fintype.card (∀ i, Fin (bound J e i)) :=
    finrank_range_le_card (word x (bound J e))
  rw [hv,finrank_top,Module.finrank_pi,Fintype.card_pi] at h
  exact h.trans (le_of_eq (Finset.prod_congr rfl fun i _ => Fintype.card_fin _))

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

theorem fixed_labels [Fintype R] {α : J → K} {b : J → K} {x : R → I → K}
    (hα : Function.Injective α)
    (hx : ∀ s j, (∏ i, (x s i - α j)) = b j)
    (hi : Function.Injective x) (v : I → J)
    (hv : ∀ s i k, v i = v k → x s i = x s k) :
    Fintype.card R ≤ (Fintype.card J * Fintype.card I + 1)^Fintype.card J := by
  let A := Set.range v
  let w : I → A := Set.rangeFactorization v
  obtain ⟨t,ht⟩ : Function.HasRightInverse w := Set.rangeFactorization_surjective.hasRightInverse
  let z : R → A → K := fun s j => x s (t j)
  let e (j : A) := Fintype.card {i // w i = j}
  have hz (s : R) (i : I) : z s (w i) = x s i :=
    hv s _ _ (congrArg Subtype.val (ht (w i)))
  have hinj : Function.Injective z := by
    intro s u h
    apply hi
    funext i
    rw [← hz s, ← hz u, h]
  have he (j : A) : 0 < e j :=
    Fintype.card_pos_iff.mpr ⟨⟨t j,ht j⟩⟩
  have hcond : condition α e b z := by
    intro s j
    rw [← hx s j, ← Fintype.prod_fiberwise w (fun i => x s i - α j)]
    apply Finset.prod_congr rfl
    intro a _
    have hu (i : {i // w i = a}) : x s i.val - α j = z s a - α j := by
      rw [← hz s i.val,i.property]
    simp_rw [hu,prod_const,card_univ]
    rfl
  have hle : Fintype.card A ≤ Fintype.card J :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  refine (card hα he hcond hle hinj).trans ?_
  let B := Fintype.card J * Fintype.card I + 1
  have hb (i : A) : Fintype.card J * e i ≤ B :=
    Nat.le_succ_of_le (Nat.mul_le_mul_left _ (Fintype.card_subtype_le _))
  refine (Finset.prod_le_prod (s:=univ) (g:=fun _ => B) (fun i _ => hb i)).trans ?_
  rw [prod_const,card_univ]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) hle

end ProductFiber

end

section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial

variable {K I : Type} [Field K] [Fintype J] [Fintype I]
namespace ProductFiber

def numerator (α w : J → K) : K[X] :=
  ∑ j, C (w j) * ∏ k ∈ univ.erase j, (X - C (α k))

theorem num_degree (α w : J → K) :
    (numerator α w).natDegree ≤ Fintype.card J - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j hj
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp [card_erase_of_mem hj]

theorem eval_num (α w : J → K) (z : K) :
    (numerator α w).eval z = ∑ j, w j * ∏ k ∈ univ.erase j, (z - α k) := by
  unfold numerator
  change evalRingHom z _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [eval_prod]

theorem num_zero {α w : J → K} (hα : Function.Injective α)
    (h : numerator α w = 0) : ∀ j, w j = 0 := by
  intro j
  have hu := eval_num α w (α j)
  rw [h,eval_zero,sum_eq_single j] at hu
  · exact (mul_eq_zero.mp hu.symm).resolve_right
      (prod_ne_zero_iff.mpr fun k hk => sub_ne_zero.mpr (hα.ne (mem_erase.mp hk).1.symm))
  · intro k _ hk
    rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hk.symm,mem_univ j⟩) (sub_self (α j)),mul_zero]
  · simp

end ProductFiber

end

end

section
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]

open ProductFiber

variable [Fintype I] [Fintype J]

theorem cluster_algebraic {α : J → L} {z : I → L}
    (hα : Function.Injective α) (h : ∀ j, α j ∈ (algebraMap k L).range)
    (hp : ∀ j, (∏ i, (z i - α j)) ∈ (algebraMap k L).range)
    (v : I → J) (hv : ∀ i t, v i = v t → z i = z t) (a : I) : IsAlgebraic k (z a) := by
  by_contra ht
  let n := (Fintype.card J * Fintype.card I + 1)^Fintype.card J
  obtain ⟨U,fU,aU,f,hf⟩ := many_maps (k:=k) (x:=z a) ht (Fin (n+1))
  choose α' ha using fun j => show ∃ t : k, algebraMap k L t = α j from h j
  choose b hb using fun j => show ∃ t : k, algebraMap k L t = _ from hp j
  let x := fun s i => f s (z i)
  have hi : Function.Injective x := fun _ _ e => hf (congrFun e a)
  have hn : Function.Injective (algebraMap k U ∘ α') := by
    intro i j e
    apply hα
    rw [← ha,← ha,(algebraMap k U).injective e]
  have he (s : Fin (n+1)) (j : J) :
      (∏ i, (x s i - (algebraMap k U ∘ α') j)) = algebraMap k U (b j) := by
    have H := congrArg (f s) (hb j).symm
    rw [map_prod,AlgHom.commutes] at H
    simpa only [x,Function.comp_apply,← ha j,map_sub,AlgHom.commutes] using H
  have H := fixed_labels hn he hi v (fun s i t e => congrArg (f s) (hv i t e))
  rw [Fintype.card_fin] at H
  exact Nat.not_succ_le_self _ H

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def completeIn (W : IntermediateField k L) := ∀ x : L, IsAlgebraic W x → x ∈ W

theorem acl_complete (x : I → L) : completeIn (acl k x) := by
  intro a ha
  let S := IntermediateField.adjoin k (Set.range x)
  change IsAlgebraic (algebraicClosure S L) a at ha
  apply mem_acl.mpr
  have hh : IsIntegral S a := isIntegral_trans (A:=↥(algebraicClosure S L)) a ha.isIntegral
  exact hh.isAlgebraic

theorem completeIn.cluster [Fintype I] [Fintype J] {W : IntermediateField k L}
    (hW : completeIn W) {α : J → L} {z : I → L}
    (hα : Function.Injective α) (h : ∀ j, α j ∈ W) (hp : ∀ j, (∏ i, (z i - α j)) ∈ W)
    (v : I → J) (hv : ∀ i t, v i = v t → z i = z t) (a : I) : z a ∈ W :=
  hW _ (cluster_algebraic hα (fun j => ⟨⟨_,h j⟩,rfl⟩) (fun j => ⟨⟨_,hp j⟩,rfl⟩) v hv a)

def Cost (d : ℕ) (P : IntermediateField k L → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → L), Fintype.card I ≤ d ∧
    ∀ W : IntermediateField k L, completeIn W → (∀ i, x i ∈ W) → P W

namespace Cost
variable {d e : ℕ} {P Q : IntermediateField k L → Prop}

theorem of_all (h : ∀ W, completeIn W → P W) : Cost 0 P :=
  ⟨Empty,inferInstance,Empty.elim,by simp,fun W hw _ => h W hw⟩

theorem values [Fintype I] (x : I → L) :
    Cost (Fintype.card I) (fun W : IntermediateField k L => ∀ i, x i ∈ W) :=
  ⟨I,_,x,le_rfl,fun _ _ h => h⟩

theorem changeCost (h : Cost d P) (he : d ≤ e) : Cost e P := by
  obtain ⟨T,ft,x,hd,hx⟩ := h
  exact ⟨T,ft,x,hd.trans he,hx⟩

theorem use (h : Cost d P) (f : ∀ W, completeIn W → P W → Q W) : Cost d Q := by
  obtain ⟨T,ft,x,hd,hx⟩ := h
  exact ⟨T,ft,x,hd,fun W hw hs => f W hw (hx W hw hs)⟩

theorem both (h : Cost d P) (g : Cost e Q) : Cost (d+e) (fun W => P W ∧ Q W) := by
  obtain ⟨T,ft,x,hd,hx⟩ := h
  obtain ⟨U,fu,y,he,hy⟩ := g
  refine ⟨T ⊕ U,_,Sum.elim x y,by rw [Fintype.card_sum];omega,fun W hw hs => ?_⟩
  exact ⟨hx W hw (fun i => hs (.inl i)),hy W hw (fun j => hs (.inr j))⟩
end Cost

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

namespace Cost
variable {d : ℕ} {P : IntermediateField k L → Prop}

theorem family (s : Finset I) {n : I → ℕ} {Q : I → IntermediateField k L → Prop}
    (h : ∀ i ∈ s, Cost (n i) (Q i)) :
    Cost (∑ i ∈ s, n i) (fun W => ∀ i ∈ s, Q i W) := by
  induction s using Finset.induction_on with
  | empty => simp;exact of_all (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have hc := (h i (mem_insert_self _ _)).both (ih fun j hj => h j (mem_insert_of_mem hj))
    exact hc.use (fun W _ he => by simpa using he)

theorem many [Fintype I] {Q : I → IntermediateField k L → Prop}
    (h : ∀ i, Cost d (Q i)) :
    Cost (Fintype.card I * d) (fun W => ∀ i, Q i W) := by
  simpa using family univ (n:=fun _ : I => d) (Q:=Q) fun i _ => h i

theorem subset (s : Finset I) (x : I → L) :
    Cost s.card (fun W : IntermediateField k L => ∀ i ∈ s, x i ∈ W) := by
  have h := values (k:=k) (fun i : ↥s => x i.val)
  rw [Fintype.card_coe] at h
  exact h.use fun _ _ h i hi => h ⟨i,hi⟩

theorem lower [Fintype I] {x : I → L} (h : Cost d P) (hx : AlgebraicIndependent k x)
    (he : ∀ W, completeIn W → P W → ∀ i, x i ∈ W) : Fintype.card I ≤ d := by
  obtain ⟨T,ft,y,hd,hy⟩ := h
  have hc := acl_complete (k:=k) y
  exact le_trans (algebra_size hx (v:=y)
    fun i => mem_acl.mp (he _ hc (hy _ hc (acl_self y)) i)) hd
end Cost

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable {W : IntermediateField k L}

theorem solve_single [Fintype I] {f g : I → L} {z : L} (i : I)
    (h : ∑ j, f j * g j = z) (hz : z ∈ W)
    (hf : ∀ j, f j ∈ W) (hi : f i ≠ 0) (hg : ∀ j, j ≠ i → g j ∈ W) : g i ∈ W := by
  rw [← add_sum_erase _ _ (mem_univ i)] at h
  have hx : f i * g i = z - ∑ j ∈ univ.erase i, f j * g j := eq_sub_of_add_eq h
  exact mem_solve (hf i) hi (W.neg_mem (W.sub_mem hz (W.sum_mem fun j hj =>
    W.mul_mem (hf j) (hg j (mem_erase.mp hj).1)))) (by rw [hx,add_neg_cancel])

theorem close_pair [Fintype I] {f g x : I → L} {u v : L}
    (h : ∑ i, f i * x i = u) (h' : ∑ i, g i * x i = v)
    (hu : u ∈ W) (hv : v ∈ W) (hf : ∀ i, f i ∈ W) (hg : ∀ i, g i ∈ W)
    (a b : I) (hne : f a * g b - g a * f b ≠ 0)
    (hx : ∀ i, i ≠ a → i ≠ b → x i ∈ W) (j : I) : x j ∈ W := by
  have part (r s : I) (hrs : f r * g s - g r * f s ≠ 0)
      (hr : ∀ i, i ≠ r → i ≠ s → x i ∈ W) : x r ∈ W := by
    let y (i : I) := if i = s then (0:L) else x i
    let w (i : I) := f i * g s - g i * f s
    have he : ∑ i, w i * y i = u * g s - v * f s := by
      rw [← h,← h',sum_mul,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold w y
      split
      · subst i;ring
      ring
    have hne' : r ≠ s := by rintro rfl; exact hrs (by ring)
    have hy (i) (hi : i ≠ r) : y i ∈ W := by
      unfold y;split
      · exact W.zero_mem
      · exact hr _ hi (by assumption)
    have hh := solve_single r he (W.sub_mem (W.mul_mem hu (hg s)) (W.mul_mem hv (hf s)))
      (fun i => W.sub_mem (W.mul_mem (hf i) (hg s)) (W.mul_mem (hg i) (hf s))) hrs hy
    simpa [y,hne'] using hh
  by_cases hja : j = a
  · subst j;exact part _ _ hne hx
  by_cases hjb : j = b
  · subst j;apply part b a _ (fun i ib ia => hx i ia ib)
    intro he
    apply hne
    linear_combination -he
  exact hx _ hja hjb

end

/- Count parameters by solving independent linear constraints. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem pair_cost [Fintype I] {f g x : I → L} {u v : L}
    (h : ∑ i, f i * x i = u) (h' : ∑ i, g i * x i = v)
    (a b : I) (hne : f a * g b - g a * f b ≠ 0) :
    Cost (Fintype.card I - 2) (fun W : IntermediateField k L =>
      u ∈ W → v ∈ W → (∀ i, f i ∈ W) → (∀ i, g i ∈ W) → ∀ i, x i ∈ W) := by
  have hab : a ≠ b := by rintro rfl; exact hne (by ring)
  have h0 := Cost.subset (k:=k) ((univ.erase a).erase b) x
  rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Nat.sub_sub] at h0
  exact h0.use fun _ _ hx hu hv hf hg => close_pair h h' hu hv hf hg a b hne
    (fun i ia ib => hx i (mem_erase.mpr ⟨ib,mem_erase.mpr ⟨ia,mem_univ _⟩⟩))

theorem normalized_cost [Fintype I] {x : I → L} {i : I} (hi : x i ≠ 0) :
    Cost (Fintype.card I - 1) (fun W : IntermediateField k L => ∀ j, x j / x i ∈ W) := by
  have h0 := Cost.subset (k:=k) (univ.erase i) (fun j => x j / x i)
  rw [card_erase_of_mem (mem_univ _),card_univ] at h0
  refine h0.use fun W _ hx j => ?_
  by_cases he : j = i
  · rw [he,div_self hi];exact W.one_mem
  exact hx _ (mem_erase.mpr ⟨he,mem_univ _⟩)

theorem independent_matrix [Fintype I] [Fintype J] (f : J → I → L)
    (hf : AlgebraicIndependent k (fun e : J × I => f e.1 e.2))
    (hc : Fintype.card I ≤ Fintype.card J)
    {x : I → L} {i : I} (hi : x i ≠ 0) (h : ∀ j, (∑ a, f j a * x a) = 0) : False := by
  have h0 := Cost.many (Q:=fun j (W : IntermediateField k L) =>
    ∀ a ∈ univ.erase i, f j a ∈ W) (fun j => Cost.subset _ (f j))
  rw [card_erase_of_mem (mem_univ _),card_univ] at h0
  have ht := normalized_cost (k:=k) hi
  have hl := (ht.both h0).lower hf (by
    rintro W _ ⟨hx,hs⟩ ⟨j,a⟩
    have hy (u) (hu : u ≠ i) := hs j u (mem_erase.mpr ⟨hu,mem_univ _⟩)
    by_cases ha : a = i
    · subst a
      have he : (∑ b, x b / x i * f j b) = 0 := by
        simp only [div_mul_eq_mul_div,mul_comm (x _),← sum_div,h,zero_div]
      exact solve_single i he W.zero_mem hx (by rw [div_self hi]; exact one_ne_zero) hy
    exact hy a ha)
  rw [Fintype.card_prod] at hl
  have : Fintype.card I - 1 + 1 = Fintype.card I :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
  nlinarith

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

structure Line (α : J → L) (d : Option J → L) : Prop where
  zero : ∑ j, d (some j) = 0
  origin : d none = ∑ j, α j * d (some j)

def oneDir : Option J → L
  | none => 0
  | some _ => 1

def dir (α : J → L) : Option J → L
  | none => -1
  | some j => α j

omit [Fintype J] in
theorem transverse (hin : Function.Injective α) (a b : Option J) (h : a ≠ b) :
    oneDir a * dir α b - dir α a * oneDir b ≠ 0 := by
  rcases a with _|i <;> rcases b with _|j <;> simp_all [oneDir,dir,sub_ne_zero,hin.eq_iff]
  exact Ne.symm h

omit [Fintype J] in
theorem dir_in {W : IntermediateField k L} (h : ∀ j, α j ∈ W) (a : Option J) :
    dir α a ∈ W := by cases a <;> simp [dir,h]

omit [Fintype J] in
theorem oneDir_in (W : IntermediateField k L) (a : Option J) : oneDir a ∈ W := by
  cases a <;> simp [oneDir]

namespace Line
variable {d : Option J → L} (D : Line α d)

include D in
theorem orth_one : ∑ j, oneDir j * d j = 0 := by
  simp [Fintype.sum_option,oneDir,D.zero]

include D in
theorem orth_dir : ∑ j, dir α j * d j = 0 := by
  simp [Fintype.sum_option,dir,D.origin]

include D in
theorem complete (hin : Function.Injective α)
    {W : IntermediateField k L} (h : ∀ j, α j ∈ W) (s : Finset (Option J))
    (hs : s.card + 2 = Fintype.card (Option J)) (hd : ∀ j ∈ s, d j ∈ W) :
    ∀ j, d j ∈ W := by
  have hc : sᶜ.card = 2 := by rw [card_compl];omega
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hc
  refine close_pair D.orth_one D.orth_dir W.zero_mem W.zero_mem (oneDir_in W) (dir_in h)
    a b (transverse hin a b hab) ?_
  intro i hi hj
  apply hd
  by_contra hm
  have hx := mem_compl.mpr hm
  rw [he] at hx
  simp [hi,hj] at hx
end Line

theorem core_card (r : J) : Fintype.card (Core r) = Fintype.card J - 1 := by
  unfold Core
  rw [Fintype.card_subtype_compl (· = r),Fintype.card_subtype_eq]

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

theorem exchange_card [Fintype I] [Fintype M] {u : I → L} {v : M → L}
    (hu : AlgebraicIndependent k u) (he : Fintype.card I = Fintype.card M)
    (hv : ∀ W : IntermediateField k L, (∀ i, v i ∈ W) → ∀ i, u i ∈ W) :
    AlgebraicIndependent k v := by
  let e := Fintype.equivOfCardEq he
  have h := acl_exchange hu (v:=v ∘ e) (hv _ (fun i => by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact acl_self (v ∘ e) j))
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using h.comp e.symm e.symm.injective

def ordinary (r : J) (d : B → Option J → L) (e : B × Core r) := d e.1 (some e.2.val)

theorem rich_full (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k L).range)
    {d : B → Option J → L} (hd : ∀ b, Line α (d b))
    (hu : AlgebraicIndependent k (ordinary r d)) {s : Finset (Option J)}
    (hs : s.card = Fintype.card J - 1) :
    AlgebraicIndependent k (fun e : B × ↥s => d e.1 e.2.val) := by
  refine exchange_card hu ?_ ?_
  · rw [Fintype.card_prod,Fintype.card_prod,core_card,Fintype.card_coe,hs]
  intro W hw e
  have ha (j : J) : α j ∈ W := by obtain ⟨a,he⟩ := hα j; rw [← he];exact W.algebraMap_mem _
  have hj := Fintype.card_pos_iff.mpr ⟨r⟩
  exact (hd e.1).complete hin ha s (by rw [Fintype.card_option];omega)
    (fun j hj => hw (e.1,⟨j,hj⟩)) (some e.2.val)

def Rich (k : Type) [Field k] [Algebra k L] (d : B → Option J → L) :=
  ∀ s : Finset (Option J), s.card ≤ Fintype.card J - 1 →
    AlgebraicIndependent k (fun e : B × ↥s => d e.1 e.2.val)

theorem rich_of (hin : Function.Injective α) (hα : ∀ j, α j ∈ (algebraMap k L).range)
    {d : B → Option J → L} (hd : ∀ b, Line α (d b))
    (hu : AlgebraicIndependent k (ordinary r d)) : Rich k d := by
  intro s hs
  obtain ⟨t,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by
    rw [card_univ,Fintype.card_option];omega)
  let f : B × ↥s → B × ↥t := fun e => (e.1,⟨e.2.val,ht e.2.property⟩)
  have hi : Function.Injective f := fun u v e =>
    Prod.ext (congrArg (Prod.fst (β:=↥t)) e) (Subtype.ext (congrArg (fun z => z.2.val) e))
  exact (rich_full hin hα hd hu hc).comp f hi

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

variable {d : B → Option J → L}

omit [Fintype B] in
theorem Rich.nonzero (hd : Rich k d) (hm : 2 ≤ Fintype.card J) (b : B) (j : Option J) :
    d b j ≠ 0 := by
  have h := (hd {j} (by rw [card_singleton];omega)).transcendental (b,⟨j,by simp⟩)
  change Transcendental k (d b j) at h
  intro he
  rw [he] at h
  exact h (isIntegral_zero.isAlgebraic)

theorem Rich.good (hd : Rich k d) (hm : Fintype.card B ≤ Fintype.card J - 1) :
    RowGood d := by
  rintro X Y ⟨j,hj⟩ ⟨b,hb⟩ hrow hcol
  let s := univ.filter (fun j => X j ≠ 0)
  let t := univ.filter (fun b => Y b ≠ 0)
  have ht : t.card ≤ Fintype.card J - 1 := (card_le_univ _).trans hm
  by_cases h : s.card ≤ t.card
  · let f : ↥t → ↥s → L := fun a i => d a.val i.val
    have hi : AlgebraicIndependent k (fun e : ↥t × ↥s => f e.1 e.2) :=
      (hd s (h.trans ht)).comp (fun e : ↥t × ↥s => (e.1.val,e.2))
        (fun _ _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (Prod.snd (α:=B)) e))
    refine independent_matrix f hi (by simpa using h) (x:=fun i => X i.val)
      (i:=⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩) hj ?_
    intro a
    rw [← hrow a.val (mem_filter.mp a.property).2]
    change (∑ i : ↥s, d a.val i.val * X i.val) = _
    rw [sum_coe_sort s (fun i => d a.val i * X i)]
    exact Fintype.sum_subset fun i hi => mem_filter.mpr ⟨mem_univ _,(mul_ne_zero_iff.mp hi).2⟩
  obtain ⟨r,hr,hc⟩ := exists_subset_card_eq (le_of_not_ge h)
  let f : ↥r → ↥t → L := fun i a => d a.val i.val
  have hi : AlgebraicIndependent k (fun e : ↥r × ↥t => f e.1 e.2) :=
    (hd r (hc.le.trans ht)).comp (fun e : ↥r × ↥t => (e.2.val,e.1))
      (fun _ _ e => Prod.ext (congrArg (Prod.snd (α:=B)) e) (Subtype.ext (congrArg Prod.fst e)))
  refine independent_matrix f hi (by simp [hc]) (x:=fun a => Y a.val)
    (i:=⟨b,mem_filter.mpr ⟨mem_univ _,hb⟩⟩) hb ?_
  intro i
  rw [← hcol i.val (mem_filter.mp (hr i.property)).2]
  change (∑ a : ↥t, d a.val i.val * Y a.val) = _
  rw [sum_coe_sort t (fun a => d a i.val * Y a)]
  exact Fintype.sum_subset fun a ha => mem_filter.mpr ⟨mem_univ _,(mul_ne_zero_iff.mp ha).2⟩

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {v : J → L}

def minors (α : J → L) (j : J) := ∏ k ∈ univ.erase j, (α j - α k)

theorem minors_ne (hα : Function.Injective α) (j : J) : minors α j ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hk => sub_ne_zero.mpr (hα.ne (mem_erase.mp hk).1.symm)

theorem eval_minor (α v : J → L) (j : J) :
    (numerator α v).eval (α j) = v j * minors α j := by
  rw [eval_num,sum_eq_single j]
  · rfl
  · intro k _ hk
    rw [Finset.prod_eq_zero (mem_erase.mpr ⟨hk.symm,mem_univ j⟩) (sub_self (α j)),mul_zero]
  simp

theorem top_num (α v : J → L) :
    (numerator α v).coeff (Fintype.card J - 1) = ∑ j, v j := by
  let f : L[X] →+ L := ⟨⟨fun p => p.coeff (Fintype.card J - 1),Polynomial.coeff_zero _⟩,
    fun p q => coeff_add p q _⟩
  change f (numerator α v) = _
  rw [numerator,map_sum]
  refine sum_congr rfl fun j _ => ?_
  let p := ∏ k ∈ univ.erase j, (X - C (α k))
  have hm : p.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hd : p.natDegree = Fintype.card J - 1 := by
    rw [show p = ∏ k ∈ univ.erase j, (X - C (α k)) from rfl,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  change (C (v j) * p).coeff _ = _
  rw [coeff_C_mul,← hd,hm.coeff_natDegree,mul_one]

theorem top_ratio (α v : J → L) (W : IntermediateField k L) :
    ∑ j, v j / (numerator α v).leadingCoeff ∈ W := by
  rw [← sum_div,← top_num α v]
  rcases (num_degree α v).eq_or_lt with he|he
  · rw [← he,coeff_natDegree]
    by_cases h : (numerator α v).leadingCoeff = 0 <;> simp [h]
  rw [coeff_eq_zero_of_natDegree_lt he,zero_div]
  exact W.zero_mem

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {v : J → L}

def labels (P : L[X]) := P.roots.toList.get

abbrev RootIx (P : L[X]) := Fin P.roots.toList.length

theorem mem_label {P : L[X]} (hP : P ≠ 0) (z : L) :
    (∃ i : RootIx P, labels P i = z) ↔ P.eval z = 0 := by
  unfold labels RootIx
  rw [← List.mem_iff_get, Multiset.mem_toList,Polynomial.mem_roots hP]
  rfl

theorem label_prod (P : L[X]) (x : L) :
    (∏ i : RootIx P, (x - labels P i)) = (P.roots.map fun t => x - t).prod := by
  rw [← List.prod_ofFn]
  have he : (List.ofFn fun i : RootIx P => x - labels P i) =
      P.roots.toList.map (fun t => x - t) := by
    have h := List.map_ofFn (f:=P.roots.toList.get) (g:=fun t => x - t)
    rw [List.ofFn_get] at h
    exact h.symm
  rw [he,← Multiset.prod_coe]
  change (Multiset.map (fun t => x - t) (P.roots.toList : Multiset L)).prod = _
  rw [Multiset.coe_toList]

theorem labels_small [IsAlgClosed L] (α v : J → L) (r : J) :
    Fintype.card (RootIx (numerator α v)) ≤ Fintype.card (Core r) := by
  have h := num_degree α v
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots] at h
  rw [core_card,Fintype.card_fin]
  simpa only [Multiset.length_toList] using h

theorem labels_value [IsAlgClosed L] (hP : numerator α v ≠ 0) (j : J) :
    (∏ i : RootIx (numerator α v), (α j - labels (numerator α v) i)) =
      v j / (numerator α v).leadingCoeff * minors α j := by
  rw [label_prod,div_mul_eq_mul_div,eq_div_iff (leadingCoeff_ne_zero.mpr hP),
    mul_comm,← (IsAlgClosed.splits _).eval_eq_prod_roots,eval_minor]

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
include hb in
theorem t_ne (i : A) (j : J) : D.T i j ≠ 0 :=
  prod_ne_zero_iff.mp ((D.prod j).symm ▸ hb j) i (mem_univ i)

theorem exists_y (i : A) : ∃ b, D.Y i b ≠ 0 := by
  obtain ⟨j,hj⟩ := D.nz
  by_contra! h
  exact hj (by rw [← D.cols i j];simp [h])

include ha in
theorem lead_ne : (numerator α D.v).leadingCoeff ≠ 0 := by
  obtain ⟨j,hj⟩ := D.nz
  exact leadingCoeff_ne_zero.mpr fun he => hj (num_zero ha he j)

def normV (α : J → L) (j : J) := D.v j / (numerator α D.v).leadingCoeff
def normY (α : J → L) (i : A) (b : B) := D.Y i b / (numerator α D.v).leadingCoeff
def weight (α : J → L) (i : A) (j : J) := D.normV α j / D.T i j
def shift (α : J → L) (i : A) (j : J) := D.T i j + α j
def inside (α : J → L) (i : A) := ∃ x, ∀ j, D.shift α i j = x

include hb in
theorem w_col (i : A) (j : J) : D.weight α i j * D.T i j = D.normV α j :=
  div_mul_cancel₀ _ (D.t_ne hb i j)

include hb in
theorem w_sum (i : A) (j : J) :
    ∑ b, c i b (some j) * D.normY α i b = D.weight α i j := by
  rw [weight,normV,eq_div_iff (D.t_ne hb i j)]
  simp only [normY,← mul_div_assoc,← sum_div,div_mul_eq_mul_div]
  rw [mul_comm _ (D.T i j),D.cols]

include hc in
theorem line_zero (i : A) (b : B) (hy : D.Y i b ≠ 0) :
    ∑ j, D.shift α i j * c i b (some j) = 0 := by
  have h := D.lines i b hy
  rw [(hc i b).origin,add_comm] at h
  simp only [shift,add_mul,sum_add_distrib,mul_comm (D.T _ _)]
  exact h

include hb hc in
theorem w_zero (i : A) : ∑ j, D.weight α i j = 0 := by
  simp_rw [← D.w_sum hb]
  rw [sum_comm]
  exact sum_eq_zero fun b _ => by rw [← sum_mul,(hc i b).zero,zero_mul]

include hb hc in
theorem w_shift (i : A) : ∑ j, D.shift α i j * D.weight α i j = 0 := by
  simp_rw [← D.w_sum hb,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  rw [← sum_mul]
  by_cases h : D.Y i b ≠ 0
  · rw [D.line_zero hc i b h,zero_mul]
  simp [normY,not_ne_iff.mp h]

include hb hc in
theorem w_origin (i : A) :
    ∑ j, α j * D.weight α i j = -∑ j, D.normV α j := by
  have h := D.w_shift hb hc i
  simp only [shift,add_mul,mul_comm (D.T _ _),D.w_col hb,sum_add_distrib] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
def pack (α : J → L) (i : A) (j : J) :=
  if D.normV α j = 0 then D.T i j else D.weight α i j

include ha hb hc in
theorem two_values (i : A) :
    ∃ a b, a ≠ b ∧ D.normV α a ≠ 0 ∧ D.normV α b ≠ 0 := by
  obtain ⟨a,ha'⟩ := D.nz
  have hn : D.normV α a ≠ 0 := div_ne_zero ha' (D.lead_ne ha)
  have hm : D.weight α i a ≠ 0 := div_ne_zero hn (D.t_ne hb i a)
  by_contra hh
  apply hm
  have he := D.w_zero hb hc i
  rw [sum_eq_single_of_mem a (mem_univ _)] at he
  · exact he
  intro b _ hba
  have hb' : D.normV α b = 0 := by
    by_contra hne;exact hh ⟨a,b,hba.symm,hn,hne⟩
  simp [weight,hb']

include ha hb hc in
theorem pack_cost (hα : ∀ j, α j ∈ (algebraMap k L).range) (i : A) :
    Cost (Fintype.card J - 2) (fun W : IntermediateField k L =>
      (∀ j, D.weight α i j ∈ W) ∧ (∀ j, D.normV α j = 0 → D.T i j ∈ W)) := by
  obtain ⟨a,b,hab,h₁,h₂⟩ := D.two_values ha hb hc i
  let s := (univ.erase a).erase b
  have hs : s.card = Fintype.card J - 2 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Nat.sub_sub]
  rw [← hs]
  refine (Cost.subset s (D.pack α i)).use fun W _ hp => ?_
  have hw (j) : α j ∈ W := by
    obtain ⟨x,hx⟩ := hα j;rw [← hx];exact W.algebraMap_mem _
  have hmem (j) (ja : j ≠ a) (jb : j ≠ b) := hp j
    (mem_erase.mpr ⟨jb,mem_erase.mpr ⟨ja,mem_univ _⟩⟩)
  constructor
  · have h : (∑ j, (1:L) * D.weight α i j) = 0 := by simp [D.w_zero hb hc]
    refine close_pair h (D.w_origin hb hc i) W.zero_mem (W.neg_mem (top_ratio _ _ W))
      (fun _ => W.one_mem) hw a b (by simp [sub_ne_zero,ha.ne hab.symm]) ?_
    intro j ja jb
    by_cases he : D.normV α j = 0
    · simp [weight,he]
    simpa [pack,he] using hmem j ja jb
  intro j he
  have ja : j ≠ a := by rintro rfl;exact h₁ he
  have jb : j ≠ b := by rintro rfl;exact h₂ he
  simpa [pack,he] using hmem j ja jb
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
abbrev Inner (α : J → L) := {i // D.inside α i}
abbrev Outer (α : J → L) := {i // ¬ D.inside α i}
abbrev Idx (α : J → L) := RootIx (numerator α D.v)

def center (i : D.Inner α) : L := i.property.choose

theorem center_t (i : D.Inner α) (j : J) : D.T i.val j = D.center i - α j :=
  eq_sub_of_add_eq (i.property.choose_spec j)

include ha hb hc in
theorem center_zero (i : D.Inner α) : (numerator α D.v).eval (D.center i) = 0 := by
  let z := (numerator α D.v).leadingCoeff
  have hz : z ≠ 0 := D.lead_ne ha
  have he (j) : D.v j = z * D.weight α i.val j * (D.center i - α j) := by
    rw [mul_assoc,← D.center_t,D.w_col hb,normV]
    exact (mul_div_cancel₀ _ hz).symm
  have hr := congrArg (fun a : L => z * a * ∏ j, (D.center i - α j)) (D.w_zero hb hc i.val)
  rw [mul_zero,zero_mul,mul_sum,sum_mul] at hr
  rw [eval_num]
  refine Eq.trans ?_ hr
  refine sum_congr rfl fun j _ => ?_
  rw [he j,← mul_prod_erase _ _ (mem_univ j),mul_assoc]

include ha hb hc in
theorem center_label (i : D.Inner α) :
    ∃ t : D.Idx α, labels (numerator α D.v) t = D.center i :=
  (mem_label (leadingCoeff_ne_zero.mp (D.lead_ne ha)) _).mpr (D.center_zero ha hb hc i)

abbrev Union (α : J → L) := D.Inner α ⊕ (D.Outer α × D.Idx α)

def roots (α : J → L) : D.Union α → L := Sum.elim D.center
  (fun x => labels (numerator α D.v) x.2)

include ha hb hc in
theorem rooted (u : D.Union α) :
    ∃ t : D.Idx α, labels (numerator α D.v) t = D.roots α u := by
  rcases u with i|⟨_,a⟩
  · exact D.center_label ha hb hc i
  exact ⟨a,rfl⟩
end Defect

end Table

end

/- Include all roots with multiplicity in the product identity. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
def signed (α : J → L) (j : J) := (-1:L) ^ Fintype.card (D.Idx α) * minors α j

include ha in
theorem signed_ne (j : J) : D.signed α j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (minors_ne ha j)

include ha in
theorem signed_value [IsAlgClosed L] (j : J) :
    (∏ t : D.Idx α, (labels (numerator α D.v) t - α j)) =
      D.normV α j * D.signed α j := by
  let P := numerator α D.v
  have he : (∏ t : D.Idx α, (labels P t - α j)) =
      ∏ t : D.Idx α, (-1:L) * (α j - labels P t) :=
    prod_congr rfl fun t _ => by ring
  change (∏ t : D.Idx α, (labels P t - α j)) = _
  rw [he,prod_mul_distrib,prod_const,card_univ]
  unfold P
  rw [labels_value (leadingCoeff_ne_zero.mp (D.lead_ne ha)),normV,signed]
  ring

include ha hb in
theorem outer_value [IsAlgClosed L] (i : D.Outer α) (j : J) :
    (∏ t : D.Idx α, (labels (numerator α D.v) t - α j)) =
      D.T i.val j * (D.weight α i.val j * D.signed α j) := by
  rw [D.signed_value ha,← D.w_col hb i.val j]
  ring

include ha hb in
theorem roots_prod [IsAlgClosed L] (j : J) :
    (∏ u : D.Union α, (D.roots α u - α j)) =
      β j * ∏ i : D.Outer α, D.weight α i.val j * D.signed α j := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [roots,Sum.elim_inl,Sum.elim_inr,← D.center_t]
  have hv := prod_congr (rfl : (univ : Finset (D.Outer α)) = univ)
    (fun i _ => D.outer_value ha hb i j)
  rw [hv]
  rw [prod_mul_distrib (f:=fun i : D.Outer α => D.T i.val j),← mul_assoc,
    Fintype.prod_subtype_mul_prod_subtype (D.inside α) (fun i => D.T i j),D.prod]

theorem signed_mem {W : IntermediateField k L} (hα : ∀ j, α j ∈ W) (j : J) :
    D.signed α j ∈ W := W.mul_mem (pow_mem (W.neg_mem W.one_mem) _)
      (W.prod_mem fun _ _ => W.sub_mem (hα _) (hα _))
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
variable [IsAlgClosed L] {W : IntermediateField k L} (hW : completeIn W)
    (hα : ∀ j, α j ∈ W) (hβ : ∀ j, j ≠ r → β j ∈ W)
    (hp : ∀ i : D.Outer α, (∀ j, D.weight α i.val j ∈ W) ∧
      (∀ j, D.normV α j = 0 → D.T i.val j ∈ W))

include ha hb hc hW hα hβ hp in
theorem roots_mem (u : D.Union α) : D.roots α u ∈ W := by
  choose f hf using D.rooted ha hb hc
  have he := labels_small α D.v r
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le he
  have hi : Function.Injective (fun j : Core r => α j.val) := ha.comp Subtype.val_injective
  refine hW.cluster (z:=D.roots α) hi (fun j => hα j.val) ?_
    (fun v => g (f v)) (fun v w e => ?_) u
  · intro j
    rw [D.roots_prod ha hb]
    exact W.mul_mem (hβ j.val j.property) (W.prod_mem fun i _ =>
      W.mul_mem ((hp i).1 _) (D.signed_mem hα _))
  rw [← hf v,← hf w,g.injective e]

include ha hb hc hW hα hβ hp in
theorem every_t (i : A) (j : J) : D.T i j ∈ W := by
  have hr := D.roots_mem ha hb hc hW hα hβ hp
  by_cases hi : D.inside α i
  · rw [D.center_t (⟨i,hi⟩ : D.Inner α)]
    exact W.sub_mem (hr (.inl ⟨i,hi⟩)) (hα _)
  let e : D.Outer α := ⟨i,hi⟩
  by_cases h : D.normV α j = 0
  · exact (hp e).2 j h
  have h₁ : D.normV α j ∈ W := by
    have hw := D.signed_value ha j
    have hx : (∏ t : D.Idx α, (labels (numerator α D.v) t - α j)) ∈ W :=
      W.prod_mem fun t _ => W.sub_mem (hr (.inr (e,t))) (hα j)
    rw [hw] at hx
    simpa only [mul_div_cancel_right₀ _ (D.signed_ne ha j)] using
      W.div_mem hx (D.signed_mem hα j)
  have h₂ : D.weight α i j ≠ 0 := div_ne_zero h (D.t_ne hb i j)
  have he : D.T i j = D.normV α j / D.weight α i j :=
    (eq_div_iff h₂).mpr ((mul_comm _ _).trans (D.w_col hb i j))
  rw [he]
  exact W.div_mem h₁ ((hp e).1 j)
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
def accounts (α : J → L) (W : IntermediateField k L) :=
  (∀ i j, D.T i j ∈ W) ∧ (∀ i : D.Outer α, ∀ j, D.weight α i.val j ∈ W)

include ha hb hc in
theorem accounts_cost [IsAlgClosed L] (hα : ∀ j, α j ∈ (algebraMap k L).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k L).range) :
    Cost (Fintype.card (D.Outer α) * (Fintype.card J - 2))
      (D.accounts α (k:=k)) := by
  have h := Cost.many (Q:=fun (i : D.Outer α) (W : IntermediateField k L) =>
      (∀ j, D.weight α i.val j ∈ W) ∧ (∀ j, D.normV α j = 0 → D.T i.val j ∈ W))
    (fun i => D.pack_cost ha hb hc hα i.val)
  refine h.use fun W hW hp => ⟨D.every_t ha hb hc hW ?_ (r:=r) ?_ hp,fun i => (hp i).1⟩
  · intro j;obtain ⟨v,hv⟩ := hα j;rw [← hv];exact W.algebraMap_mem _
  intro j hj;obtain ⟨v,hv⟩ := hβ j hj;rw [← hv];exact W.algebraMap_mem _

theorem outside_diff {i : A} (hi : ¬ D.inside α i) :
    ∃ j l, D.shift α i j ≠ D.shift α i l := by
  obtain ⟨j,_⟩ := D.nz
  by_contra! he
  exact hi ⟨D.shift α i j,fun l => he l j⟩

include hc in
theorem outside_line {i : A} {b : B} (hi : ¬ D.inside α i) (hy : D.Y i b ≠ 0) :
    Cost (Fintype.card J - 2) (fun W : IntermediateField k L =>
      (∀ j, α j ∈ W) → (∀ j, D.T i j ∈ W) → ∀ j, c i b (some j) ∈ W) := by
  obtain ⟨j,l,he⟩ := D.outside_diff hi
  have h : (∑ a, (1:L) * c i b (some a)) = 0 := by simp [(hc i b).zero]
  have h' := pair_cost (k:=k) h (D.line_zero hc _ _ hy) j l
    (by simp [sub_ne_zero,Ne.symm he])
  exact h'.use fun W _ hh hα hT => hh W.zero_mem W.zero_mem (fun _ => W.one_mem)
    (fun a => W.add_mem (hT a) (hα a))
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
include D hc in
theorem line_cost (i : A) (b : B) :
    Cost (Fintype.card J - 1)
      (fun W : IntermediateField k L => ∀ j, c i b (some j) ∈ W) := by
  obtain ⟨a,_⟩ := D.nz
  have h := Cost.subset (k:=k) (univ.erase a) (fun j => c i b (some j))
  rw [card_erase_of_mem (mem_univ _),card_univ] at h
  refine h.use fun W _ h j => ?_
  have he : (∑ j, (1:L) * c i b (some j)) = 0 := by simp [(hc i b).zero]
  have h₁ (l) (hl : l ≠ a) := h l (mem_erase.mpr ⟨hl,mem_univ _⟩)
  by_cases hj : j = a
  · subst j;exact solve_single a he W.zero_mem (fun _ => W.one_mem) one_ne_zero h₁
  exact h₁ _ hj

include ha hb hc in
theorem component_cost (i : D.Outer α) (b : B) :
    Cost (Fintype.card J - 1) (fun W : IntermediateField k L =>
      (∀ j, α j ∈ W) → D.accounts α W →
        D.normY α i.val b ∈ W ∧ ∀ j, c i.val b (some j) ∈ W) := by
  by_cases h : D.Y i.val b ≠ 0
  · have ht := Cost.values (k:=k) (fun _ : Unit => D.normY α i.val b)
    have hh := (D.outside_line (k:=k) hc i.property h).both ht
    have hge : 2 ≤ Fintype.card J := by
      obtain ⟨a,b,hab,_⟩ := D.two_values ha hb hc i.val
      exact Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩
    refine (hh.changeCost (by rw [Fintype.card_unit];omega)).use ?_
    exact fun W _ h hα ht => ⟨h.2 (),h.1 hα (ht.1 _)⟩
  refine (D.line_cost hc _ _).use fun W _ hv _ _ => ⟨?_,hv⟩
  simp [normY,not_ne_iff.mp h]
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
include ha hb hc in
theorem outer_cost (i : D.Outer α) :
    Cost ((Fintype.card B - 1) * (Fintype.card J - 1) + 1)
      (fun W : IntermediateField k L =>
        (∀ j, α j ∈ W) → D.accounts α W → ∀ b j, c i.val b (some j) ∈ W) := by
  obtain ⟨a,ha'⟩ := D.exists_y i.val
  have h := Cost.family (univ.erase a) (n:=fun _ => Fintype.card J - 1)
    (Q:=fun b (W : IntermediateField k L) =>
      (∀ j, α j ∈ W) → D.accounts α W →
        D.normY α i.val b ∈ W ∧ ∀ j, c i.val b (some j) ∈ W)
    (fun b _ => D.component_cost ha hb hc i b)
  have hh := h.both (Cost.values (k:=k) (fun _ : Unit => D.normY α i.val a))
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_unit] at hh
  refine hh.use ?_
  rintro W _ ⟨ho,hs⟩ hα hw b j
  have hv (t) (ht : t ≠ a) := ho t (mem_erase.mpr ⟨ht,mem_univ _⟩) hα hw
  have hy (t) : D.normY α i.val t ∈ W := by
    by_cases ht : t = a
    · rw [ht];exact hs ()
    exact (hv t ht).1
  by_cases he : b = a
  · subst b
    have he : (∑ t, D.normY α i.val t * c i.val t (some j)) = D.weight α i.val j := by
      simp only [mul_comm (D.normY _ _ _),D.w_sum hb]
    exact solve_single a he (hw.2 i j) hy (div_ne_zero ha' (D.lead_ne ha))
      fun b hb => (hv b hb).2 _
  exact (hv b he).2 _

include D hc in
theorem inner_cost (i : D.Inner α) :
    Cost (Fintype.card B * (Fintype.card J - 1))
      (fun W : IntermediateField k L => ∀ b j, c i.val b (some j) ∈ W) :=
  Cost.many (Q:=fun b (W : IntermediateField k L) => ∀ j, c i.val b (some j) ∈ W)
    (fun b => D.line_cost hc _ b)
end Defect

end Table

end

/- Compare the number of parameters with the number of independent tests. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Polynomial ProductFiber

variable {c : A → B → Option J → L} {β : J → L}
namespace Defect
variable (D : Defect c β) (ha : Function.Injective α) (hb : ∀ j, β j ≠ 0)
    (hc : ∀ i b, Line α (c i b))
theorem cost_identity {m b n t u : ℕ} (hm : 2 ≤ m) (hb : 1 ≤ b) (ht : t+u=n) :
    (u * (m-2) + u * ((b-1)*(m-1)+1)) + t * (b*(m-1)) = n * (b*(m-1)) := by
  have he : (m-2) + ((b-1)*(m-1)+1) = b*(m-1) := by
    have hh : (m-2)+1=m-1 := by omega
    have hb' := Nat.sub_add_cancel hb
    conv_rhs => rw [← hb']
    rw [add_mul,one_mul];omega
  rw [← mul_add,he,← add_mul,add_comm u t,ht]

include D ha hb hc in
theorem all_cost [IsAlgClosed L] [Nonempty A] (hα : ∀ j, α j ∈ (algebraMap k L).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k L).range) :
    Cost (Fintype.card A * (Fintype.card B * (Fintype.card J - 1)))
      (fun W : IntermediateField k L => β r ∈ W ∧ ∀ i b j, c i b (some j) ∈ W) := by
  have h₁ := D.accounts_cost ha hb hc hα hβ
  have h₂ := Cost.many (Q:=fun (i : D.Outer α) (W : IntermediateField k L) =>
      (∀ j, α j ∈ W) → D.accounts α W → ∀ b j, c i.val b (some j) ∈ W)
    (fun i => D.outer_cost ha hb hc i)
  have h₃ := Cost.many (Q:=fun (i : D.Inner α) (W : IntermediateField k L) =>
      ∀ b j, c i.val b (some j) ∈ W) (fun i => D.inner_cost hc i)
  have h := (h₁.both h₂).both h₃
  let a := Classical.arbitrary A
  obtain ⟨x,y,hxy,_⟩ := D.two_values ha hb hc a
  obtain ⟨b,_⟩ := D.exists_y a
  have hh : Fintype.card (D.Inner α) + Fintype.card (D.Outer α) = Fintype.card A :=
    by
      unfold Inner Outer
      rw [Fintype.card_subtype_compl]
      have hl := Fintype.card_subtype_le (D.inside α)
      omega
  rw [cost_identity (Fintype.one_lt_card_iff.mpr ⟨x,y,hxy⟩)
    (Fintype.card_pos_iff.mpr ⟨b⟩) hh] at h
  refine h.use ?_
  rintro W _ ⟨⟨hw,ho⟩,hi⟩
  have hα' (j) : α j ∈ W := by
    obtain ⟨z,hz⟩ := hα j;rw [← hz];exact W.algebraMap_mem _
  constructor
  · rw [← D.prod];exact W.prod_mem fun i _ => hw.1 i r
  intro i
  by_cases hh : D.inside α i
  · exact hi ⟨i,hh⟩
  exact ho ⟨i,hh⟩ hα' hw
end Defect

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

abbrev Param (A B : Type) (r : J) := Option (A × B × Core r)

def tests (r : J) (c : A → B → Option J → L) (β : J → L) : Param A B r → L
  | none => β r
  | some x => ordinary r (c x.1) x.2

variable {c : A → B → Option J → L} {β : J → L}

theorem no_defect [Nonempty A] [IsAlgClosed L] (ha : Function.Injective α)
    (hb : ∀ j, β j ≠ 0) (hc : ∀ i b, Line α (c i b)) (hα : ∀ j, α j ∈ (algebraMap k L).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k L).range)
    (hu : AlgebraicIndependent k (tests r c β)) : IsEmpty (Defect c β) := by
  constructor
  intro D
  have h := D.all_cost ha hb hc hα hβ
  have hle := h.lower hu (by
    intro W _ hw x
    cases x with
    | none => exact hw.1
    | some e => exact hw.2 e.1 e.2.1 e.2.2.val)
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_prod,core_card] at hle
  omega

omit [Fintype A] in
theorem rich_row (ha : Function.Injective α) (hc : ∀ i b, Line α (c i b))
    (hα : ∀ j, α j ∈ (algebraMap k L).range)
    (hu : AlgebraicIndependent k (tests r c β)) (i : A) : Rich k (c i) := by
  have hf : Function.Injective (fun a : B × Core r => some (i,a)) :=
    fun _ _ e => congrArg Prod.snd (Option.some.inj e)
  have ho : AlgebraicIndependent k (ordinary r (c i)) := hu.comp (fun a => some (i,a)) hf
  exact rich_of (r:=r) ha hα (hc i) ho

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

structure Perfect (c : A → B → Option J → L) (β : J → L) : Prop where
  nz : ∀ i b l, c i b l ≠ 0
  good : ∀ i, RowGood (c i)
  empty : IsEmpty (Defect c β)

variable {c : A → B → Option J → L} {β : J → L}

theorem perfect [Nonempty A] [IsAlgClosed L] (hm : 2 ≤ Fintype.card J)
    (he : Fintype.card B ≤ Fintype.card J - 1) (ha : Function.Injective α)
    (hb : ∀ j, β j ≠ 0) (hc : ∀ i b, Line α (c i b)) (hα : ∀ j, α j ∈ (algebraMap k L).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k L).range)
    (hu : AlgebraicIndependent k (tests r c β)) : Perfect c β :=
  ⟨fun i => (rich_row ha hc hα hu i).nonzero hm,
    fun i => (rich_row ha hc hα hu i).good he,no_defect ha hb hc hα hβ hu⟩

def restricted (c : A → B → Option J → L) (s : Finset B) (i : A) (b : ↥s) := c i b.val

def fill (s : Finset B) (f : ↥s → L) (b : B) := if h : b ∈ s then f ⟨b,h⟩ else 0

omit [Fintype B] in
theorem fill_mem {s : Finset B} (f : ↥s → L) (b : ↥s) : fill s f b.val = f b := by
  simp [fill,b.property]

theorem fill_sum (s : Finset B) (f : ↥s → L) (g : B → L) :
    (∑ b, g b * fill s f b) = ∑ b : ↥s, g b.val * f b := by
  rw [← Fintype.sum_subset (s:=s) (f:=fun b => g b * fill s f b) (by
    intro i hi;by_contra h;exact hi (by simp [fill,h])),← sum_coe_sort]
  exact sum_congr rfl fun b _ => by rw [fill_mem]

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

variable {c : A → B → Option J → L} {β : J → L}

theorem Perfect.part (h : Perfect c β) (s : Finset B) : Perfect (restricted c s) β := by
  refine ⟨fun i b => h.nz i b.val,?_,?_⟩
  · intro i X Y hx hy hr ht
    obtain ⟨a,ha⟩ := hy
    have ha' : fill s Y a.val ≠ 0 := by rw [fill_mem];exact ha
    refine h.good i X (fill s Y) hx ⟨_,ha'⟩ ?_ ?_
    · intro b hb
      by_cases he : b ∈ s
      · rw [fill,dite_eq_left he] at hb;exact hr ⟨b,he⟩ hb
      exact (hb (by simp [fill,he])).elim
    · intro j hj
      rw [fill_sum s Y (fun b => c i b j)]
      exact ht j hj
  constructor
  intro D
  apply h.empty.false
  refine ⟨D.T,fun i => fill s (D.Y i),D.v,D.nz,D.prod,?_,?_⟩
  · intro i b hb
    by_cases he : b ∈ s
    · rw [fill,dite_eq_left he] at hb;exact D.lines i ⟨b,he⟩ hb
    exact (hb (by simp [fill,he])).elim
  intro i j
  rw [fill_sum s (D.Y i) (fun b => c i b (some j))]
  exact D.cols i j

theorem Perfect.apply [Nonempty B] (h : Perfect c β) (o : A)
    {t : A → J → L} (ht : ∀ j, (∏ i, t i j) = β j) (hn : ∀ j, β j ≠ 0) :
    (∀ e, coef c t e ≠ 0) ∧ (fan o).ND (coef c t) := by
  refine ⟨?_,criterion h.good h.empty ht hn⟩
  rintro ⟨⟨i,b⟩,l⟩
  apply mul_ne_zero (h.nz i b l)
  cases l with
  | none => exact one_ne_zero
  | some j => exact prod_ne_zero_iff.mp ((ht j).symm ▸ hn j) i (mem_univ _)

end Table

end

end Toric

end

end TgfqtShortProof
