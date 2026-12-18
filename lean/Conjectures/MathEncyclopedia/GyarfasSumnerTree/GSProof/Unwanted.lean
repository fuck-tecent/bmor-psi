import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Ordered
import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Infinite
import Mathlib.Data.Finset.Sort

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS
open SimpleGraph

variable {k h : ℕ}

def O18Pair (a : O18Alphabet k h) : Prop :=
  ∃ (i : ℕ) (U Q : List ℕ), O18Inc (i::U) ∧ O18Inc (i::Q) ∧ U.Disjoint Q ∧
    (U = [] → ∃ q, Q = [q]) ∧ U.length ≤ h ∧ Q.length ≤ h ∧
    a.G.Adj (a.v Q) (a.v (i::U))

namespace Unwanted

variable (a : O18Alphabet k h) {σ : ℕ → ℕ}

 

noncomputable def restrict (mono : StrictMono σ) : O18Alphabet k h where
  V := a.V
  G := a.G
  clique := a.clique
  v := fun P => a.v (P.map σ)
  f := a.f ∘ σ
  ext := a.ext ∘ σ
  distinct := fun i j P Q hp hq e =>
    mono.injective (a.distinct _ _ _ _ (o18IncMap hp mono) (o18IncMap hq mono) e)
  arrow := fun i P hp => a.arrow _ _ (o18IncMap hp mono)
  cons := fun i P hp => a.cons _ _ (o18IncMap hp mono)
  append := fun P e hp => a.append _ _ (by simpa using o18IncMap hp mono) |>.trans
    (congrArg a.v (by simp))
  ord := a.ord
  ltNe := a.ltNe
  trans := a.trans
  compare := a.compare
  shiftOrd := fun P Q e hp hq => a.shiftOrd _ _ _
    (by simpa using o18IncMap hp mono) (by simpa using o18IncMap hq mono)
  shiftAdj := fun P Q e hp hq => a.shiftAdj _ _ _
    (by simpa using o18IncMap hp mono) (by simpa using o18IncMap hq mono)
  b := a.b ∘ σ
  cap := by
    intro i Q iq lo S layer adj
    refine a.cap (σ i) (Q.map σ) (o18IncMap iq mono) ?_ S ?_ adj
    · intro j hj
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
      exact mono (lo _ hr)
    · intro x hx
      obtain ⟨U,inc,eq⟩ := layer x hx
      exact ⟨U.map σ,o18IncMap inc mono,eq⟩
  forced := by
    classical
    intro i P W inc ip iw edges
    let D := fun l j => if hj : ∃ r, σ r = j then (W l hj.choose).map σ else []
    have onD (l j) : D l (σ j) = (W l j).map σ := by
      have ex : ∃ r, σ r = σ j := ⟨j,rfl⟩
      simp only [D,dite_eq_left ex,mono.injective ex.choose_spec]
    have id (l j) : O18Inc (j :: D l j) := by
      unfold D
      split
      next hj =>
        have hi := o18IncMap (iw l hj.choose) mono
        rw [List.map_cons,hj.choose_spec] at hi
        exact hi
      next => exact List.pairwise_singleton _ _
    obtain ⟨l,hl,force⟩ := a.forced (σ ∘ i) (fun l => (P l).map σ) D
      (fun l h => mono (inc l h)) (fun l => o18IncMap (ip l) mono) id edges
    refine ⟨l,hl,?_⟩
    intro j lo hi rel
    have res := force (σ j) (mono lo) (mono hi)
    rw [onD] at res
    obtain ⟨m,hm⟩ := res rel
    exact ⟨m,fun e he => hm (σ e) (he.trans (mono.id_le e))⟩


 


abbrev Palette (n : ℕ) := (Addr n n → Addr n n → Prop) × (Fin n → Prop)

def read {n : ℕ} (A : Addr n n) (P : List ℕ) : List ℕ :=
  A.val.map fun i => P[i.val]?.getD 0

def color (n : ℕ) (P : List ℕ) : Palette n :=
  (fun A B => a.G.Adj (a.v (read A P)) (a.v (read B P)),
   fun i => a.v (P.eraseIdx i.val) = a.v (P.eraseIdx (i.val+1)))

def Stable (σ : ℕ → ℕ) (n : ℕ) :=
  ∀ (P Q : List ℕ), O18Inc P → O18Inc Q → P.length = Q.length → P.length ≤ n →
    color a n (P.map σ) = color a n (Q.map σ)

variable {n : ℕ}

 
theorem indexMask (L P : List ℕ) (sub : ∀ x ∈ P, x ∈ L) (hl : L.length ≤ n)
    (hp : P.length ≤ n) :
    ∃ A : Addr n n, ∀ ρ : ℕ → ℕ, read A (L.map ρ) = P.map ρ := by
  let A := P.pmap (fun x (hx : x ∈ L) => (⟨L.idxOf x,
    (List.idxOf_lt_length_iff.mpr hx).trans_le hl⟩ : Fin n)) sub
  refine ⟨⟨A,by simpa [A]⟩,?_⟩
  intro ρ
  unfold read
  change A.map _ = P.map ρ
  unfold A
  rw [List.map_pmap]
  rw [← List.pmap_eq_map (f:=ρ) sub]
  apply List.pmap_congr_left
  intro x _ hx _
  simp only [List.getElem?_map,List.getElem?_idxOf hx]
  rfl

variable {a} {mono : StrictMono σ}

 
theorem orderedAdj (stable : Stable a σ n) (P Q : List ℕ) (len : P.length + Q.length ≤ n)
    (τ : ℕ → ℕ) (inc : StrictMono τ) :
    (a.G.Adj (a.v (P.map σ)) (a.v (Q.map σ)) ↔
      a.G.Adj (a.v ((P.map τ).map σ)) (a.v ((Q.map τ).map σ))) := by
  let L := (P ++ Q).toFinset.sort (· ≤ ·)
  have hl : L.length ≤ n := by
    rw [show L = _ from rfl,Finset.length_sort]
    exact (List.toFinset_card_le _).trans (by simpa using len)
  have il : O18Inc L := (P ++ Q).toFinset.sortedLT_sort.pairwise
  obtain ⟨A,ha⟩ := indexMask L P (by simp only [L,Finset.mem_sort,List.mem_toFinset]; exact fun _ h => List.mem_append_left _ h) hl (by omega)
  obtain ⟨B,hb⟩ := indexMask L Q (by simp only [L,Finset.mem_sort,List.mem_toFinset]; exact fun _ h => List.mem_append_right _ h) hl (by omega)
  have eq := stable L (L.map τ) il (o18IncMap il inc) (by simp) hl
  have test := congrFun (congrFun (congrArg Prod.fst eq) A) B
  simp only [color,List.map_map,ha,hb] at test
  simpa only [List.map_map] using (iff_of_eq test)

theorem doubleInc {D R : List ℕ} {x y : ℕ}
    (hx : O18Inc (D ++ x::R)) (hy : O18Inc (D ++ y::R)) (lt : x < y) :
    O18Inc (D ++ x::y::R) := by
  obtain ⟨a,_,b⟩ := List.pairwise_append.mp hx
  obtain ⟨_,c,d⟩ := List.pairwise_append.mp hy
  apply List.pairwise_append.mpr
  refine ⟨a,List.pairwise_cons.mpr ⟨?_,c⟩,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact lt
    · exact lt.trans ((List.pairwise_cons.mp c).1 z hz)
  · intro z hz w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact b z hz _ List.mem_cons_self
    · exact d z hz _ hw

theorem eraseZero (D R : List ℕ) (x y : ℕ) :
    (D ++ x::y::R).eraseIdx D.length = D ++ y::R := by
  rw [List.eraseIdx_append_of_length_le le_rfl,Nat.sub_self]
  rfl

theorem eraseOne (D R : List ℕ) (x y : ℕ) :
    (D ++ x::y::R).eraseIdx (D.length+1) = D ++ x::R := by
  rw [List.eraseIdx_append_of_length_le (Nat.le_succ _),show D.length.succ-D.length = 1 by omega]
  rfl

 

theorem slot (a : O18Alphabet k h) (σ : ℕ → ℕ) (D R : List ℕ) (x y : ℕ)
    (hx : O18Inc (D ++ x::R)) (hy : O18Inc (D ++ y::R)) (ne : x ≠ y)
    (len : D.length + (R.length + 2) ≤ n) :
    ∃ P : List ℕ, O18Inc P ∧ P.length = D.length + (R.length+2) ∧
      ((a.v ((D ++ x::R).map σ) = a.v ((D ++ y::R).map σ)) ↔
        (color a n (P.map σ)).2 ⟨D.length,by omega⟩) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · refine ⟨_,doubleInc hx hy lt,by simp,?_⟩
    simp only [color,List.eraseIdx_map,eraseZero,eraseOne]
    exact eq_comm
  · refine ⟨_,doubleInc hy hx gt,by simp,?_⟩
    simp only [color,List.eraseIdx_map,eraseZero,eraseOne]

theorem transfer (stable : Stable a σ n) {i j x y z t : ℕ} {L R M N : List ℕ}
    (len : L.length + R.length + 3 ≤ n) (hl : L.length = M.length)
    (hr : R.length = N.length) (xy : x ≠ y) (zt : z ≠ t)
    (hx : O18Inc (i :: (L ++ x :: R))) (hy : O18Inc (i :: (L ++ y :: R)))
    (hz : O18Inc (j :: (M ++ z :: N))) (ht : O18Inc (j :: (M ++ t :: N))) :
    a.v ((i :: (L ++ x :: R)).map σ) = a.v ((i :: (L ++ y :: R)).map σ) →
    a.v ((j :: (M ++ z :: N)).map σ) = a.v ((j :: (M ++ t :: N)).map σ) := by
  obtain ⟨P,ip,hp,ep⟩ := slot (n := n) a σ (i::L) R x y hx hy xy
    (by simp only [List.length_cons]; omega)
  obtain ⟨Q,iq,hq,eq⟩ := slot (n := n) a σ (j::M) N z t hz ht zt
    (by simp only [List.length_cons]; omega)
  have ht := stable P Q ip iq (by simp only [List.length_cons] at hp hq; omega)
    (by simp only [List.length_cons] at hp; omega)
  rw [ht] at ep
  simp only [List.length_cons,hl] at ep eq
  exact fun h => eq.mpr (ep.mp h)

theorem lower {i : ℕ} {U : List ℕ} (inc : O18Inc (i::U)) :
    O18Inc (0 :: U.map (· - i)) ∧ (U.map (· - i)).map (· + i) = U := by
  have lo := (List.pairwise_cons.mp inc).1
  constructor
  · have good : O18Inc ((i::U).map (· - i)) := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ inc
      intro x y hx _ xy
      have : i ≤ x := (List.mem_cons.mp hx).elim (fun e => e.ge) (fun h => (lo _ h).le)
      omega
    simpa using good
  · rw [List.map_map]
    exact List.map_congr_left (g := id) (fun x h => Nat.sub_add_cancel (lo x h).le)
      |>.trans (List.map_id _)

theorem edge (mono : StrictMono σ) (stable : Stable a σ (h+h+3))
    (pair : O18Pair (restrict a mono)) : Nonempty (O18Edge (restrict a mono)) := by
  obtain ⟨i,U,Q,iu,iq,dis,sib,lu,lq,adj⟩ := pair
  obtain ⟨u,eu⟩ := lower iu
  obtain ⟨q,eq⟩ := lower iq
  let P := U.map (· - i)
  let V := Q.map (· - i)
  have up : (0::P).map (· + i) = i::U := by simp [P,eu]
  have plen : P.length = U.length := List.length_map _
  have vlen : V.length = Q.length := List.length_map _
  refine ⟨⟨P,V,u,q,?_,?_,?_,?_⟩⟩
  · intro x hx hy
    exact dis (a:=x+i) (eu ▸ List.mem_map_of_mem (f:=(·+i)) hx)
      (eq ▸ List.mem_map_of_mem (f:=(·+i)) hy)
  · intro e
    obtain ⟨j,ej⟩ := sib (List.length_eq_zero_iff.mp (by rw [← plen,e]; rfl))
    exact ⟨j-i,by simp [V,ej]⟩
  · intro τ inc
    have len : V.length + (0::P).length ≤ h+h+3 := by rw [List.length_cons]; omega
    apply (orderedAdj stable V (0::P) len τ inc).mp
    apply (orderedAdj stable V (0::P) len (·+i) (fun x y lt => Nat.add_lt_add_right lt _)).mpr
    rw [up,show V.map (· + i) = Q from eq]
    exact adj
  · intro i j x y z t L R M N sz l r xy zt hx hy hz ht
    exact transfer stable (by omega) l r xy zt hx hy hz ht

theorem ramsey (a : O18Alphabet k h)
    (tree : ∀ (σ : ℕ → ℕ) (mono : StrictMono σ), O18Pair (restrict a mono)) :
    ∃ b : O18Alphabet k h, Nonempty (O18Edge b) := by
  obtain ⟨σ,mono,stable⟩ := infiniteAll (h+h+3) (color a (h+h+3))
  exact ⟨_,edge mono stable (tree σ mono)⟩

end Unwanted
end GS
