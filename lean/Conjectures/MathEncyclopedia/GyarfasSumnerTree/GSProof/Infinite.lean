import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.OrdinaryMore

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
namespace IndexRamsey
variable {C : Type} [Finite C]

def Fixed (c : List ℕ → C) (k : ℕ) (S : Set ℕ) (a : C) : Prop :=
  ∀ L : List ℕ, L.length = k → O18Inc L → (∀ x ∈ L, x ∈ S) → c L = a

abbrev Res := {S : Set ℕ // S.Infinite}

 

theorem one (k : ℕ) (S : Set ℕ) (hs : S.Infinite) (c : List ℕ → C) :
    ∃ T ⊆ S, T.Infinite ∧ ∃ a, Fixed c k T a := by
  classical
  induction k generalizing S c with
  | zero =>
    refine ⟨S,Set.Subset.rfl,hs,c [],?_⟩
    intro L len _ _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    have step (A : Res) : ∃ (i : ℕ) (B : Res) (a : C), i ∈ A.val ∧ B.val ⊆ A.val ∧
        (∀ j ∈ B.val, i < j) ∧ Fixed (fun L => c (i::L)) k B.val a := by
      obtain ⟨i,hi⟩ := A.property.nonempty
      obtain ⟨T,sub,inf,a,ha⟩ := ih _ (A.property.sdiff (Set.finite_le_nat i))
        (fun L => c (i::L))
      exact ⟨i,⟨T,inf⟩,a,hi,fun _ hj => (sub hj).1,
        fun j hj => lt_of_not_ge (sub hj).2,ha⟩
    choose first next col ok using step
    let seq : ℕ → Res := Nat.rec ⟨S,hs⟩ (fun _ A => next A)
    have nested : Antitone (fun n => (seq n).val) :=
      antitone_nat_of_succ_le fun n => (ok (seq n)).2.1
    let f := fun n => first (seq n)
    have mem (n) : f n ∈ (seq n).val := (ok (seq n)).1
    have later {i j : ℕ} (lt : i < j) : f j ∈ (next (seq i)).val :=
      nested (show i+1 ≤ j from lt) (mem j)
    have mono : StrictMono f := fun i j ij => (ok (seq i)).2.2.1 _ (later ij)
    obtain ⟨b,hb⟩ := Finite.exists_infinite_fiber (fun n : ℕ => col (seq n))
    let B := {n | col (seq n) = b}
    have inf : B.Infinite := Set.infinite_coe_iff.mp hb
    refine ⟨f '' B,?_,inf.image mono.injective.injOn,b,?_⟩
    · rintro _ ⟨n,_,rfl⟩
      exact nested (Nat.zero_le n) (mem n)
    · rintro (_|⟨x,L⟩) len inc inL
      · simp at len
      obtain ⟨n,hn,rfl⟩ := inL x List.mem_cons_self
      obtain ⟨gt,rest⟩ := List.pairwise_cons.mp inc
      refine ((ok (seq n)).2.2.2 L (by simpa using len) rest ?_).trans hn
      intro y hy
      obtain ⟨j,_,rfl⟩ := inL y (List.mem_cons_of_mem _ hy)
      exact later (mono.lt_iff_lt.mp (gt (f j) hy))

theorem upto (n : ℕ) (S : Set ℕ) (hs : S.Infinite) (c : List ℕ → C) :
    ∃ T ⊆ S, T.Infinite ∧ ∀ k ≤ n, ∃ a, Fixed c k T a := by
  induction n generalizing S with
  | zero =>
    obtain ⟨T,sub,inf,a,ha⟩ := one 0 S hs c
    refine ⟨T,sub,inf,fun k hk => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact ⟨a,ha⟩
  | succ n ih =>
    obtain ⟨A,sub,inf,a,ha⟩ := one (n+1) S hs c
    obtain ⟨T,ts,ht,ok⟩ := ih A inf
    refine ⟨T,ts.trans sub,ht,?_⟩
    intro k hk
    rcases hk.eq_or_lt with rfl|lt
    · exact ⟨a,fun L len inc h => ha L len inc (fun x hx => ts (h x hx))⟩
    · exact ok k (by omega)

end IndexRamsey

 
theorem infiniteAll {C : Type} [Finite C] (n : ℕ) (c : List ℕ → C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ (P Q : List ℕ), O18Inc P → O18Inc Q →
      P.length = Q.length → P.length ≤ n → c (P.map σ) = c (Q.map σ) := by
  obtain ⟨T,_,inf,ok⟩ := IndexRamsey.upto n Set.univ Set.infinite_univ c
  have large (m : ℕ) : ∃ j > m, j ∈ T := by
    obtain ⟨j,hj,lt⟩ := (inf.sdiff (Set.finite_le_nat m)).nonempty
    exact ⟨j,lt_of_not_ge lt,hj⟩
  obtain ⟨σ,mono,mem⟩ := Nat.exists_strictMono_subsequence large
  have inT (P : List ℕ) : ∀ x ∈ P.map σ, x ∈ T := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact mem y
  refine ⟨σ,mono,?_⟩
  intro P Q p q len le
  obtain ⟨a,ha⟩ := ok P.length le
  exact (ha _ (by simp) (o18IncMap p mono) (inT P)).trans
    (ha _ (by simp [len]) (o18IncMap q mono) (inT Q)).symm

end GS
