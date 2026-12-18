import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Thinning

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS

 

theorem postLex {d : ℕ} {A B : List (Fin d)} (len : A.length = B.length)
    (lt : A < B) (U V : List ℕ) :
    A.map Fin.val ++ U < B.map Fin.val ++ V := by
  have lex := (List.lt_iff_lex_lt _ _).mp lt
  clear lt
  apply (List.lt_iff_lex_lt _ _).mpr
  induction lex with
  | nil => simp at len
  | rel ab =>
    simp only [List.map_cons,List.cons_append]
    exact List.Lex.rel ab
  | cons _ ih =>
    simp only [List.map_cons,List.cons_append]
    exact List.Lex.cons (ih (by simpa using len))

 

theorem postorder (d h : ℕ) :
    ∃ n, ∃ t : Addr d h → ℕ, (∀ x, t x < n) ∧
    (∀ x y, (∃ i, x.val = i :: y.val) → t x < t y) ∧
    (∀ x y, x.val.length = y.val.length → x.val.reverse < y.val.reverse → t x < t y) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, y.val = j :: v.val) →
      u.val.length = v.val.length → t x < t y → t y < t u → u = v) ∧
    (∀ x y u, (∃ i, x.val = i :: u.val) → y.val.length = u.val.length → t y < t u → t y < t x) ∧
    (∀ x y u v : Addr d h, (∃ i, x.val = i :: u.val) → (∃ j, u.val = j :: v.val) →
      y.val.length = v.val.length → t y < t v → t y < t x) ∧
    (∀ x y, t x = t y → x = y) := by
  classical
  let := Fintype.ofFinite (Addr d h)
  let code := fun x : Addr d h => x.val.reverse.map Fin.val ++ [d]
  let earlier := fun x => Finset.univ.filter (fun y => code y < code x)
  let t := fun x => (earlier x).card
  have mem (x y : Addr d h) : x ∈ earlier y ↔ code x < code y := by simp [earlier]
  have lt (x y : Addr d h) (hxy : code x < code y) : t x < t y := by
    apply Finset.card_lt_card
    exact ⟨fun z hz => (mem _ _).mpr (((mem _ _).mp hz).trans hxy),
      fun sub => (lt_irrefl (code x)) ((mem x x).mp (sub ((mem _ _).mpr hxy)))⟩
  have early (x y : Addr d h) (len : x.val.length = y.val.length) (xy : t x < t y)
      (V : List ℕ) : code x < y.val.reverse.map Fin.val ++ V := by
    have eqLen : x.val.reverse.length = y.val.reverse.length := by simpa using len
    rcases lt_trichotomy x.val.reverse y.val.reverse with cmp|cmp|cmp
    · exact postLex eqLen cmp _ _
    · have eq : x = y := Subtype.ext (List.reverse_injective cmp)
      subst y
      exact False.elim (xy.ne rfl)
    · exact False.elim (xy.not_gt (lt y x (postLex eqLen.symm cmp _ _)))
  refine ⟨Fintype.card (Addr d h) + 1,t,fun x =>
    Nat.lt_succ_of_le (Finset.card_le_univ (earlier x)),?_,?_,?_,?_,?_,?_⟩
  · rintro x y ⟨i,hi⟩
    apply lt
    simp only [code,hi,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel i.isLt) _)
  · intro x y len cmp
    exact lt x y (postLex (by simpa using len) cmp _ _)
  · rintro x y u v ⟨i,hi⟩ ⟨j,hj⟩ len xy yu
    have eqLen : u.val.reverse.length = v.val.reverse.length := by simpa using len
    rcases lt_trichotomy u.val.reverse v.val.reverse with uv|uv|uv
    · exfalso
      apply yu.not_gt
      apply lt
      simp only [code,hj,List.reverse_cons,List.map_append,List.append_assoc]
      exact postLex eqLen uv _ _
    · exact Subtype.ext (List.reverse_injective uv)
    · exfalso
      apply xy.not_gt
      apply lt
      simp only [code,hi,hj,List.reverse_cons,List.map_append,List.append_assoc]
      exact postLex eqLen.symm uv _ _

  · rintro x y u ⟨i,hi⟩ len yu
    apply lt
    simp only [code,hi,List.reverse_cons,List.map_append,List.append_assoc]
    exact early y u len yu _
  · rintro x y u v ⟨i,hi⟩ ⟨j,hj⟩ len yv
    apply lt
    simp only [code,hi,hj,List.reverse_cons,List.map_append,List.append_assoc]
    exact early y v len yv _
  · intro x y e
    rcases lt_trichotomy (code x) (code y) with cmp|cmp|cmp
    · exact False.elim ((lt _ _ cmp).ne e)
    · apply Subtype.ext
      apply List.reverse_injective
      exact (List.map_injective_iff.mpr Fin.val_injective) (List.append_cancel_right cmp)
    · exact False.elim ((lt _ _ cmp).ne e.symm)

end GS
