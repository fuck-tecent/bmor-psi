import Conjectures.MathEncyclopedia.SumnerTournament.Part080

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


open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical

open Finset SimpleGraph
open scoped Classical
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h
omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowCount {r d : ℕ} (mx : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (small : 2*d ≤ N) :
    (H.filter fun y => (wins R H y).card < d).card ≤ 4*r+2 := by
  let Z := H.filter fun y => (wins R H y).card < d
  have sub : Z ⊆ H := filter_subset _ _
  have each (y) (j : y ∈ H) : 2*((wins R H y).card:ℤ) ≤
      2*((N:ℤ)+r)-(if y ∈ Z then (N:ℤ) else 0) := by
    split
    · rename_i i
      have := (mem_filter.mp i).2
      omega
    have := mx y j
    omega
  have a := sum_le_sum each
  rw [←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_on_subset sub] at a
  change 2*arcs R H H ≤ (H.card:ℤ)*(2*((N:ℤ)+r)) - (Z.card:ℤ)*N at a
  rw [h.tour.internal] at a
  have host : (H.card:ℤ) = 2*(N:ℤ) := by have := h.host;omega
  rw [host] at a
  change Z.card ≤ _
  by_contra! large
  have b := mul_pos (show 0 < (N:ℤ) by have := h.positive;omega)
    (show 0 < (Z.card:ℤ)-4*r-2 by omega)
  linarith only [a,b]

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem predSites {x : V} (xh : x ∈ H) {r t b f j : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (ft : f < t) (small : 2*f < b) (p : t+r+2 ≤ b)
    (jj : t+r ≤ j) (jb : j+2 ≤ b)
    (room : 2*b+t+r+2 ≤ N ∨ (5*b ≤ 2*N ∧ 2*(t+r)+r+1 ≤ 2*j)) :
    ∃ G ⊆ wins R H x, 2*(b-j) ≤ G.card ∧ ∀ y ∈ G,
      2*f ≤ (wins R H y).card ∧ t ≤ (wins (flip R) (wins (flip R) H x) y).card := by
  by_cases low : 2*(b-j)+4*f+1 ≤ N+r
  · obtain ⟨G,ga,num,valid⟩ := goodPredOut h xh dx du t (2*f)
    exact ⟨G,ga,by omega,valid⟩
  obtain ⟨G,ga,num,valid⟩ := goodPred h xh dx du t
  let Z := H.filter fun y => (wins R H y).card < 2*f
  have c : Z.card ≤ 4*r+2 := lowCount h du (by omega)
  have l := le_card_sdiff Z G
  refine ⟨G \ Z,sdiff_subset.trans ga,by omega,?_⟩
  intro y i
  obtain ⟨j,no⟩ := mem_sdiff.mp i
  exact ⟨le_of_not_gt (fun d => no (mem_filter.mpr ⟨(mem_filter.mp (ga j)).1,d⟩)), valid y j⟩
end SumnerCut.Mixed
end
