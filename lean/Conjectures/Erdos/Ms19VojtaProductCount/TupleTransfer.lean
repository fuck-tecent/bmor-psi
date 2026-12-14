import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Operations
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_TheoryExtension
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaManySortedSearch.EffectiveVojta_ManySortedModel_Formulas

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Finite Tuples

section

section

namespace OAI.NumberTheory.EffectiveVojta

universe u
variable {C : Type u}

abbrev Fam.list (A : Fam C) : Fam C :=
  ⟨.join ((OAI.NumberTheory.EffectiveVojta.Tag.atom 1000120001131003769004403)) A.tag, fun c => List (A c), fun _ => ⟨[]⟩⟩

namespace ManySortedModel

variable (M : ManySortedModel C) {A B : Fam C}

section

def lnil : M.ty A.list :=
  M.fn A.list ((OAI.NumberTheory.EffectiveVojta.Tag.atom 549505719688912258187871387)) (fun _ => [])

def lcons (x : M.ty A) (xs : M.ty A.list) : M.ty A.list :=
  M.fn (Fam.arr A (Fam.arr A.list A.list)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 21077731802677085789396792)) (fun _ => List.cons) x xs

def lmem (x : M.ty A) (xs : M.ty A.list) : Prop :=
  M.fn (Fam.arr A (Fam.arr A.list .prop)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 549505719688879257985871079)) (fun c (x : A c) (xs : List (A c)) => x ∈ xs) x xs

def lappend (xs ys : M.ty A.list) : M.ty A.list :=
  M.fn (Fam.arr A.list (Fam.arr A.list A.list)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 373786579788995080907307903))
    (fun c (xs ys : List (A c)) => xs ++ ys) xs ys

def lmap (f : M.ty (Fam.arr A B)) (xs : M.ty A.list) : M.ty B.list :=
  M.fn (Fam.arr ((Fam.arr A B)) (Fam.arr A.list B.list)) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 549505719688911258173871358)) (fun _ => List.map) f xs

def llength (xs : M.ty A.list) : M.N :=
  M.fn (Fam.arr A.list .nat) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 192598345902232330520472979)) (fun _ => List.length) xs

def lgetD (xs : M.ty A.list) (i : M.N) (d : M.ty A) : M.ty A :=
  M.fn (Fam.arr A.list (Fam.arr .nat (Fam.arr A A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 21077735802703085843396781)) (fun _ => List.getD) xs i d

def lsum [∀ c, Add (A c)] [∀ c, Zero (A c)] (xs : M.ty A.list) : M.ty A :=
  M.fn (Fam.arr A.list A) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 549505719688917258229871469)) (fun c (l : List (A c)) => l.sum) xs

def lprod [∀ c, Mul (A c)] [∀ c, One (A c)] (xs : M.ty A.list) : M.ty A :=
  M.fn (Fam.arr A.list A) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 21077744802797086159397158)) (fun c (l : List (A c)) => l.prod) xs

def lrange (n : M.N) : M.ty Fam.nat.list :=
  M.fn (Fam.arr .nat Fam.nat.list) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 23957145967254085451625395)) (fun _ => List.range) n

def lsumRange [∀ c, Add (A c)] [∀ c, Zero (A c)] (n : M.N) (f : M.ty (Fam.arr .nat A)) : M.ty A :=
  M.lsum (M.lmap f (M.lrange n))

end

def list (l : List (M.ty A)) : M.ty A.list :=
  l.foldr M.lcons M.lnil

theorem list_nil : M.list (A := A) [] = M.lnil := by rfl

theorem list_cons (x : M.ty A) (xs : List (M.ty A)) :
    M.list (x :: xs) = M.lcons x (M.list xs) := by rfl

def pack (d : M.ty A) {n : ℕ} (f : Fin n → M.ty A) : M.ty (Fam.arr .nat A) :=
  M.fn (Fam.arr A.list (Fam.arr A (Fam.arr .nat A))) ((OAI.NumberTheory.EffectiveVojta.Tag.atom 141743180769358085119245808))
    (fun c (l : List (A c)) d i => l.getD i d) (M.list (List.ofFn f)) d

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta

end
end

-- Tuple Transfer

section

section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (A B : Fam C)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def length_list : Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
    M.llength (M.list l) = (l.length : M.N) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list Fam.nat) (Tag.atom 192598345902232330520472979) (fun x => List.length)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A.list) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := A) (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list Fam.nat) (Tag.atom 192598345902232330520472979) (fun x => List.length)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list Fam.nat) (Tag.atom 192598345902232330520472979) (fun x => List.length)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.var Shallow.V.zero.succ))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro l
    induction l with
    | nil => rw [list_nil]; exact @ht0
    | cons x xs ih =>
      rw [List.length_cons, list_cons]
      revert ih
      exact @ht1 (M.list xs) ((M.raw xs.length)) (x)
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ _ h => congrArg Nat.succ h
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro; rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def list_injective : Event fun M : ManySortedModel C => Function.Injective (M.list (A := A)) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.imp (Shallow.F.eq (A := A.list) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => [])) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) Shallow.F.false)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.imp (Shallow.F.eq (A := A.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) Shallow.F.false)))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.imp (Shallow.F.eq (A := A.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.F.and (Shallow.F.eq (A := A) (Shallow.T.var Shallow.V.zero.succ.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.F.eq (A := A.list) (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      (Shallow.transfer code2 ?std2))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2⟩ := allEvents
    intro l
    induction l with
    | nil =>
      rintro (_ | ⟨y, ys⟩)
      · exact fun _ => rfl
      · intro h
        exfalso
        rw [list_nil, list_cons] at h
        revert h
        exact @ht0 (y) (M.list ys)
    | cons x xs ih =>
      rintro (_ | ⟨y, ys⟩) h
      · rw [list_nil, list_cons] at h
        exfalso; revert h; exact @ht1 (x) (M.list xs)
      · rw [list_cons, list_cons] at h
        have hh : x = y ∧ M.list xs = M.list ys := by
          revert h; exact @ht2 (x) (M.list xs) (y) (M.list ys)
        obtain ⟨rfl, h'⟩ := hh
        rw [ih h']
  case std2 =>
    dsimp only [code2, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ _ _ => List.cons.inj
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def exists_list : Event fun M : ManySortedModel C => ∀ (n : ℕ) (l : M.ty A.list),
    M.llength l = (n : M.N) →
    ∃ xs : List (M.ty A), xs.length = n ∧ M.list xs = l := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A.list) (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list Fam.nat) (Tag.atom 192598345902232330520472979) (fun x => List.length)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))) (Shallow.F.eq (A := A.list) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => [])) (Shallow.T.var Shallow.V.zero))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A.list) (Shallow.F.all (A := Fam.nat) (Shallow.F.imp (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list Fam.nat) (Tag.atom 192598345902232330520472979) (fun x => List.length)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.ex (A := A) (Shallow.F.ex (A := A.list) (Shallow.F.and (Shallow.F.eq (A := A.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.F.eq (A := Fam.nat) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list Fam.nat) (Tag.atom 192598345902232330520472979) (fun x => List.length)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ.succ)))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro n
    induction n with
    | zero =>
      intro l h
      refine ⟨[], rfl, ?_⟩
      rw [list_nil]
      revert h; exact @ht0 (l)
    | succ n ih =>
      intro l h
      have hh : ∃ x l', M.lcons x l' = l ∧ M.llength l' = (n : M.N) := by
        revert h; exact @ht1 (l) ((M.raw n))
      obtain ⟨x, l', rfl, hl'⟩ := hh
      obtain ⟨xs, hn, rfl⟩ := ih l' hl'
      exact ⟨x :: xs, by rw [List.length_cons, hn], M.list_cons x xs⟩
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ => List.length_eq_succ_iff.mp
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ h => (List.length_eq_zero_iff.mp h).symm

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def mem_list : Event fun M : ManySortedModel C => ∀ (x : M.ty A) (l : List (M.ty A)),
    M.lmem x (M.list l) ↔ x ∈ l := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list Fam.prop)) (Tag.atom 549505719688879257985871079) (fun c x xs => x ∈ xs)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => [])))) Shallow.F.false))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.iff (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list Fam.prop)) (Tag.atom 549505719688879257985871079) (fun c x xs => x ∈ xs)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.F.or (Shallow.F.eq (A := A) (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.F.truth (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list Fam.prop)) (Tag.atom 549505719688879257985871079) (fun c x xs => x ∈ xs)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero))))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro x l
    induction l with
    | nil => rw [List.mem_nil_iff, list_nil]; exact @ht0 (x)
    | cons y ys ih =>
      rw [List.mem_cons, ← ih, list_cons]
      exact @ht1 (x) (y) (M.list ys)
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ _ => List.mem_cons
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def append_list : Event fun M : ManySortedModel C => ∀ xs ys : List (M.ty A),
    M.lappend (M.list xs) (M.list ys) = M.list (xs ++ ys) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A.list) (Shallow.F.eq (A := A.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr A.list A.list)) (Tag.atom 373786579788995080907307903) (fun c xs ys => xs ++ ys)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.all (A := A.list) (Shallow.F.eq (A := A.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr A.list A.list)) (Tag.atom 373786579788995080907307903) (fun c xs ys => xs ++ ys)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr A.list A.list)) (Tag.atom 373786579788995080907307903) (fun c xs ys => xs ++ ys)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro xs ys
    induction xs with
    | nil => rw [List.nil_append, list_nil]; exact @ht0 (M.list ys)
    | cons x xs ih =>
      rw [List.cons_append, list_cons, list_cons, ← ih]
      exact @ht1 (x) (M.list xs) (M.list ys)
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def map_list : Event fun M : ManySortedModel C => ∀ (f : M.ty (Fam.arr A B)) (l : List (M.ty A)),
    M.lmap f (M.list l) = M.list (l.map f) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (Fam.arr A B)) (Shallow.F.eq (A := B.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr ((Fam.arr A B)) (Fam.arr A.list B.list)) (Tag.atom 549505719688911258173871358) (fun x => List.map)) (Shallow.T.var Shallow.V.zero)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.fn B.list (Tag.atom 549505719688912258187871387) (fun x => []))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := (Fam.arr A B)) (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.eq (A := B.list) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr ((Fam.arr A B)) (Fam.arr A.list B.list)) (Tag.atom 549505719688911258173871358) (fun x => List.map)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr B (Fam.arr B.list B.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.app (Shallow.T.var Shallow.V.zero.succ.succ) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr ((Fam.arr A B)) (Fam.arr A.list B.list)) (Tag.atom 549505719688911258173871358) (fun x => List.map)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro f l
    induction l with
    | nil => rw [List.map_nil, list_nil, list_nil]; exact @ht0 (f)
    | cons x xs ih =>
      rw [List.map_cons, list_cons, list_cons, ← ih]
      exact @ht1 (f) (x) (M.list xs)
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def getD_list : Event fun M : ManySortedModel C => ∀ (l : List (M.ty A)) (i : ℕ) (d : M.ty A),
    M.lgetD (M.list l) (i : M.N) d = l.getD i d := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr Fam.nat (Fam.arr A A))) (Tag.atom 21077735802703085843396781) (fun x => List.getD)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero))))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr Fam.nat (Fam.arr A A))) (Tag.atom 21077735802703085843396781) (fun x => List.getD)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.var Shallow.V.zero.succ.succ)))))
  let code2 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.all (A := Fam.nat) (Shallow.F.all (A := A) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr Fam.nat (Fam.arr A A))) (Tag.atom 21077735802703085843396781) (fun x => List.getD)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ.succ.succ)) (Shallow.T.var Shallow.V.zero.succ.succ))) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.var Shallow.V.zero.succ)))) (Shallow.T.var Shallow.V.zero)) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr Fam.nat (Fam.arr A A))) (Tag.atom 21077735802703085843396781) (fun x => List.getD)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero.succ))) (Shallow.T.var Shallow.V.zero)))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      (Shallow.transfer code2 ?std2))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,ht2⟩ := allEvents
    intro l
    induction l with
    | nil => intro i d; rw [List.getD_nil, list_nil]; exact @ht0 ((M.raw i)) (d)
    | cons x xs ih =>
      intro i d
      cases i with
      | zero =>
        rw [List.getD_cons_zero, list_cons]
        exact @ht1 (x) (M.list xs) (d)
      | succ i =>
        rw [List.getD_cons_succ, ← ih, list_cons]
        exact @ht2 (x) (M.list xs) ((M.raw i)) (d)
  case std2 =>
    dsimp only [code2, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ _ _ => List.getD_cons_succ
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ _ => List.getD_cons_zero
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    simp

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def pack_apply : Event fun M : ManySortedModel C => ∀ (d : M.ty A) {n : ℕ} (f : Fin n → M.ty A) (i : Fin n),
    M.pack d f (i.val : M.N) = f i := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A.list) (Shallow.F.all (A := A) (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr A (Fam.arr Fam.nat A))) (Tag.atom 141743180769358085119245808) (fun c l d i => l.getD i d)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A.list (Fam.arr Fam.nat (Fam.arr A A))) (Tag.atom 21077735802703085843396781) (fun x => List.getD)) (Shallow.T.var Shallow.V.zero.succ.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.var Shallow.V.zero.succ))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      ((getD_list A))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,he0⟩ := allEvents
    intro d n f i
    have : M.lgetD (M.list (List.ofFn f)) (i.val : M.N) d = f i := by
      have hi : i.val < (List.ofFn f).length := by rw [List.length_ofFn]; exact i.isLt
      rw [he0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem_ofFn]
      rfl
    rw [← this]
    exact @ht0 (M.list (List.ofFn f)) (d) ((M.raw ↑i))
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intros; rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def sum_list [∀ c, Add (A c)] [∀ c, Zero (A c)] :
    Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
      M.lsum (M.list l) = l.sum := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list A) (Tag.atom 549505719688917258229871469) (fun c l => l.sum)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.fn A (Tag.atom 1000134001253004122004737) (fun c => 0)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list A) (Tag.atom 549505719688917258229871469) (fun c l => l.sum)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000106000709001300) (fun c a b => a + b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list A) (Tag.atom 549505719688917258229871469) (fun c l => l.sum)) (Shallow.T.var Shallow.V.zero))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro l
    induction l with
    | nil => rw [List.sum_nil, list_nil]; exact @ht0
    | cons x xs ih =>
      rw [List.sum_cons, ← ih, list_cons]
      exact @ht1 (x) (M.list xs)
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ => List.sum_cons
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro; rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def prod_list [∀ c, Mul (A c)] [∀ c, One (A c)] :
    Event fun M : ManySortedModel C => ∀ l : List (M.ty A),
      M.lprod (M.list l) = l.prod := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list A) (Tag.atom 21077744802797086159397158) (fun c l => l.prod)) (Shallow.T.fn A.list (Tag.atom 549505719688912258187871387) (fun x => []))) (Shallow.T.fn A (Tag.atom 1000120000803001457) (fun c => 1)))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := A) (Shallow.F.all (A := A.list) (Shallow.F.eq (A := A) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list A) (Tag.atom 21077744802797086159397158) (fun c l => l.prod)) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A.list A.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr A (Fam.arr A A)) (Tag.atom 1000118000798001467) (fun c a b => a * b)) (Shallow.T.var Shallow.V.zero.succ)) (Shallow.T.app (Shallow.T.fn (Fam.arr A.list A) (Tag.atom 21077744802797086159397158) (fun c l => l.prod)) (Shallow.T.var Shallow.V.zero))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Shallow.transfer code1 ?std1)) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1⟩ := allEvents
    intro l
    induction l with
    | nil => rw [List.prod_nil, list_nil]; exact @ht0
    | cons x xs ih =>
      rw [List.prod_cons, ← ih, list_cons]
      exact @ht1 (x) (M.list xs)
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ _ => List.prod_cons
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro; rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def list_range (C : Type u) : Event fun M : ManySortedModel C => ∀ n : ℕ,
    M.lrange (n : M.N) = M.list ((List.range n).map (fun i : ℕ => (i : M.N))) := by
  let code0 : Shallow.F (C := C) [] :=
    (Shallow.F.eq (A := Fam.nat.list) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat.list) (Tag.atom 23957145967254085451625395) (fun x => List.range)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.fn Fam.nat (Tag.atom 1000134001253004122004737) (fun c => 0)))) (Shallow.T.fn Fam.nat.list (Tag.atom 549505719688912258187871387) (fun x => [])))
  let code1 : Shallow.F (C := C) [] :=
    (Shallow.F.all (A := Fam.nat) (Shallow.F.eq (A := Fam.nat.list) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat.list) (Tag.atom 23957145967254085451625395) (fun x => List.range)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 1000127001206004014004635) (fun x => Nat.succ)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat.list (Fam.arr Fam.nat.list Fam.nat.list)) (Tag.atom 373786579788995080907307903) (fun c xs ys => xs ++ ys)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat.list) (Tag.atom 23957145967254085451625395) (fun x => List.range)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero)))) (Shallow.T.app (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat (Fam.arr Fam.nat.list Fam.nat.list)) (Tag.atom 21077731802677085789396792) (fun x => List.cons)) (Shallow.T.app (Shallow.T.fn (Fam.arr Fam.nat Fam.nat) (Tag.atom 489419801062688034669203832) (fun c n => ↑n)) (Shallow.T.var Shallow.V.zero))) (Shallow.T.fn Fam.nat.list (Tag.atom 549505719688912258187871387) (fun x => []))))))
  refine Event.mono (Event.and (Shallow.transfer code0 ?std0)
      (Event.and (Shallow.transfer code1 ?std1)
      ((append_list .nat)))) ?package
  case package =>
    intro M allEvents
    obtain ⟨ht0,ht1,he0⟩ := allEvents
    intro n
    induction n with
    | zero => rw [List.range_zero, List.map_nil, list_nil]; exact @ht0
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← he0, ← ih,
        List.map_cons, List.map_nil, list_cons, list_nil]
      exact @ht1 ((M.raw n))
  case std1 =>
    dsimp only [code1, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    exact fun _ _ => List.range_succ
  case std0 =>
    dsimp only [code0, Shallow.pred, Shallow.F.all, Shallow.F.ex, Shallow.F.eq, Shallow.F.truth, Shallow.F.like, Shallow.F.imp, Shallow.F.and, Shallow.F.or, Shallow.F.iff, Shallow.F.true, Shallow.F.false, Shallow.T.app, Shallow.T.var, Shallow.T.fn, Shallow.V.zero, Shallow.V.succ, std, Fam.arr, Fam.nat, Fam.int, Fam.rat, Fam.real, Fam.prop]
    intro; rfl

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 9000 in
def sum_range [∀ c, Add (A c)] [∀ c, Zero (A c)] :
    Event fun M : ManySortedModel C => ∀ (n : ℕ) (f : M.ty (Fam.arr .nat A)),
      M.lsumRange (n : M.N) f = ((List.range n).map fun i : ℕ => f (i : M.N)).sum := by
  refine Event.mono (Event.and ((list_range C))
      (Event.and ((map_list .nat A))
      ((sum_list A)))) ?package
  case package =>
    intro M allEvents
    obtain ⟨he0,he1,he2⟩ := allEvents
    intro n f
    unfold lsumRange
    rw [he0, he1, he2]
    rw [List.map_map]; rfl

end OAI.NumberTheory.EffectiveVojta.ManySortedModel

end
end
end
