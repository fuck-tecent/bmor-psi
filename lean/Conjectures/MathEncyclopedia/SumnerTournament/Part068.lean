import Conjectures.MathEncyclopedia.SumnerTournament.Part067

section
open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

namespace SumnerSinkMore
open Finset SumnerSinkPairs
variable {β : Type*} [DecidableEq β]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem low_empty (R : Finset β) (F : β → Finset β)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x)
    (s D : ℤ) (many : 3*s+1 < (R.card:ℤ)) (large : 2*s < D)
    (avoid : ∀ x ∈ R, ∀ y ∈ R, y ∈ F x →
      2*s < ((F x).card:ℤ) → D ≤ ((F y).card:ℤ))
    (few : ((R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)).card:ℤ) ≤ 2*s+1) :
    ∀ x ∈ R, 2*s < ((F x).card:ℤ) := by
  let L := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  change (L.card:ℤ) ≤ 2*s+1 at few
  have sub : L ⊆ R := filter_subset _ _
  have row (x : β) (hx : x ∈ L) :
      ((F x ∩ L).card:ℤ) ≤ 2*s-R.card+L.card := by
    have hlt := (mem_filter.mp hx).2
    have covers : R \ L ⊆ F x \ L := by
      intro y hy
      obtain ⟨yr, yl⟩ := mem_sdiff.mp hy
      have ne : x ≠ y := by intro e; exact yl (e ▸ hx)
      have high : 2*s < ((F y).card:ℤ) := by
        by_contra! h
        exact yl (mem_filter.mpr ⟨yr,h⟩)
      refine mem_sdiff.mpr ⟨?_, yl⟩
      rcases orient x (sub hx) y yr ne with edge | edge
      · exact edge.1
      have := avoid y yr x (sub hx) edge.1 high
      omega
    have le := card_le_card covers
    rw [card_sdiff_of_subset sub] at le
    have count := card_sdiff_add_card_inter (F x) L
    omega
  have tot := sum_le_sum row
  rw [sum_const,nsmul_eq_mul] at tot
  have inL := internal L F
    (fun x hx y hy n => orient x (sub hx) y (sub hy) n) (fun x hx => free x (sub hx))
  intro x hx
  by_contra! low
  have n : 0 < (L.card:ℤ) := by
    have p : 0 < L.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,low⟩⟩
    omega
  have delta : 0 < 2*(R.card:ℤ)-4*s-L.card-1 := by omega
  nlinarith only [inL,tot,mul_pos n delta]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sink_cut
    (R U : Finset β) (F : β → Finset β)
    (m k s d N h P q A J L Q : ℤ)
    (klo : 3 ≤ k) (nn : 0 ≤ s)
    (kgt : 3*s ≤ 2*k)
    (branch : (k ≤ m ∧ m ≤ k+s+1 ∧ Q = k-s+1 ∧ 0 < P))
    (hd : d = m+s) (hN : N = m+k+s) (hh : h = 2*d+k)
    (cardR : (R.card:ℤ) ≥ d+1+Q) (cardU : (U.card:ℤ) = h)
    (basic : P ≤ m-2) (last : q ≤ P) (first : q ≤ max 0 (max (P-s) (s-2)))
    (child : A ≤ m-3) (charge : P ≤ J) (joint : 0 < A → 0 < P → P+A ≤ 2*J+2)
    (nleaves : J ≤ L) (leaves : A ≤ L)
    (sub : ∀ x ∈ R, F x ⊆ U)
    (orient : DirectedOn R F) (free : ∀ x ∈ R, x ∉ F x) :
    (∃ x ∈ R, d+q ≤ ((F x).card:ℤ)) ∨
    (A ≤ k-q ∧ ∀ x ∈ R, d+A ≤ h-1-(F x).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*s+2 ≤ (W.card:ℤ) ∧ ∀ y ∈ W, d+A ≤ h-1-(F y).card) ∨
    (∃ W ⊆ R, 2*(d-L) ≤ (W.card:ℤ) ∧ 0 < W.card ∧ ∀ y ∈ W,
      d-J ≤ ((F y).card:ℤ) ∧ d ≤ h-1-(F y).card) ∨
    (∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
      1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ)) := by
  have cap : m ≤ k+s+1 := by omega
  have rev : k ≤ m+s+1 := by omega
  have nq : 0 ≤ Q := by omega
  have budget : q ≤ k-1 := by omega
  by_cases direct : ∃ x ∈ R, d+q ≤ ((F x).card:ℤ)
  · exact Or.inl direct
  right
  have low (x : β) (hx : x ∈ R) : d+k-q ≤ h-1-(F x).card := by
    have : ((F x).card:ℤ) < d+q :=
      lt_of_not_ge (fun ge => direct ⟨x,hx,ge⟩)
    omega
  by_cases enough : A ≤ k-q
  · exact Or.inl ⟨enough,fun x hx => by have := low x hx; omega⟩
  right
  by_cases adj : ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
      d+A ≤ h-1-(F y).card
  · exact Or.inl adj
  right
  have avoid (x : β) (hx : x ∈ R) (y : β) (hy : y ∈ R)
      (edge : y ∈ F x) (score : 2*s < ((F x).card:ℤ)) :
      N-A ≤ ((F y).card:ℤ) := by
    by_contra! bad
    exact adj ⟨x,hx,y,hy,edge,by omega,by omega⟩
  let B := R.filter (fun x => ((F x).card:ℤ) ≤ 2*s)
  by_cases many : 2*s+2 ≤ (B.card:ℤ)
  · left
    refine ⟨B, filter_subset _ _, many, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    omega
  right
  have score := low_empty R F orient free s (N-A) (by omega) (by omega)
    avoid (show (B.card:ℤ) ≤ 2*s+1 by omega)
  let G := R.filter (fun x => N-A ≤ ((F x).card:ℤ))
  have gsub : G ⊆ R := filter_subset _ _
  have ones : (R \ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xr,xg⟩ := mem_sdiff.mp hx
    obtain ⟨yr,yg⟩ := mem_sdiff.mp hy
    by_contra ne
    rcases orient x xr y yr ne with edge | edge
    · exact yg (mem_filter.mpr ⟨yr,avoid x xr y yr edge.1 (score x xr)⟩)
    · exact xg (mem_filter.mpr ⟨xr,avoid y yr x xr edge.1 (score y yr)⟩)
  rw [card_sdiff_of_subset gsub] at ones
  have gc : d+Q ≤ (G.card:ℤ) := by omega
  have positive : 0 < P := by omega
  have chg := joint (by omega) positive
  have chg' : k+1 ≤ J+L := by omega
  by_cases small : 2*(d-L) ≤ d+Q
  · left
    refine ⟨G, gsub, by omega, by omega, fun y hy => ?_⟩
    have := (mem_filter.mp hy).2
    have := low y (gsub hy)
    omega
  right
  let δ := A+q-k
  have pos : 0 < δ := by dsimp [δ]; omega
  have upper (x) (hx : x ∈ G) :
      N-A ≤ ((F x).card:ℤ) ∧ ((F x).card:ℤ) ≤ N-A+(δ-1) := by
    have lo := (mem_filter.mp hx).2
    have hi := low x (gsub hx)
    dsimp [δ]
    omega
  let a := (δ-1)/2
  let B₁ := G.filter (fun x => ((F x).card:ℤ) ≤ N-A+a)
  have b1 : B₁ ⊆ G := filter_subset _ _
  obtain ⟨C,subC,r,l,width⟩ :
      ∃ C ⊆ G, G.card ≤ 2*C.card ∧ ∃ l : ℤ, ∀ x ∈ C,
        l ≤ ((F x).card:ℤ) ∧ ((F x).card:ℤ) ≤ l+a := by
    by_cases many : G.card ≤ 2*B₁.card
    · exact ⟨B₁,b1,many,N-A,fun x i => ⟨(upper x (b1 i)).1, (mem_filter.mp i).2⟩⟩
    refine ⟨G \ B₁,sdiff_subset,by rw [card_sdiff_of_subset b1];omega,N-A+a+1,?_⟩
    intro x i
    obtain ⟨j,no⟩ := mem_sdiff.mp i
    have high : N-A+a < ((F x).card:ℤ) := lt_of_not_ge fun k => no (mem_filter.mpr ⟨j,k⟩)
    have up := upper x j
    unfold a at *
    omega
  have fmt : δ ≤ s ∧ h+6 ≤ 4*(N-A-s)-2*a := by
    dsimp [a,δ]
    omega
  have bounds : h < 6*((C.card:ℤ)-1) ∧ 2 ≤ (C.card:ℤ) := by omega
  have avg : (U.card:ℤ)*C.card < (4*(N-A-s)-2*a)*((C.card:ℤ)-1) := by
    have p := mul_le_mul_of_nonneg_right fmt.2 (show 0 ≤ (C.card:ℤ)-1 by omega)
    rw [cardU]
    nlinarith only [p,bounds.1]
  obtain ⟨x,hx,y,hy,ne,xy,yx⟩ := SumnerNeighbour.close C U F
    (fun z hz => sub z (gsub (subC hz))) (by omega) l a (N-A-s) width avg
  have finish (i j : β) (ci : i ∈ C) (cj : j ∈ C)
      (arc : j ∈ F i ∧ i ∉ F j) (small : ((F j \ F i).card:ℤ) < N-A-s) :
      ∃ x ∈ R, ∃ y ∈ R, y ∈ F x ∧ x ∉ F y ∧ ∃ δ : ℤ,
        1 ≤ δ ∧ δ ≤ s ∧ 2*s+1 ≤ ((F x).card:ℤ) ∧
        s+δ ≤ ((F x ∩ F y).card:ℤ) ∧ m-1+A ≤ h-2-(F y).card-(s-δ) := by
    have si := score i (gsub (subC ci))
    have yb := upper j (subC cj)
    have inter := card_sdiff_add_card_inter (F j) (F i)
    rw [inter_comm] at inter
    refine ⟨i,gsub (subC ci),j,gsub (subC cj),arc.1,arc.2,((F j).card:ℤ)-(N-A)+1,?_⟩
    omega
  rcases orient x (gsub (subC hx)) y (gsub (subC hy)) ne with edge|edge
  · exact finish x y hx hy edge yx
  · exact finish y x hy hx edge xy

end SumnerSinkMore
end
