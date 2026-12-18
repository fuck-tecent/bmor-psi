import Conjectures.MathEncyclopedia.SumnerTournament.Part069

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
namespace SumnerCut.Mixed
variable {W V : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
  {T : SimpleGraph W} {B : W → W → Finset W} {N : ℕ}
  {D : W → W → Prop} {R : V → V → Prop} {U A H : Finset V}
  {o u v w : W} {I F E C S X Z : Finset W} {p q e k s m : ℕ} {f : W → V}
variable [DecidableRel R] (h : Bad T B D R H N)
include h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sinkSourceWide (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (upper : (B o u).card ≤ 2*(group B o (rest D o v u)).card)
    (mid : 3*(group B o (rest D o v u)).card ≤ 2*(B o u).card)
    (sv : ∀ z, ¬D v z) : False := by
  by_cases mix : ∃ y, D u y
  · let s := (group B o (rest D o v u)).card
    let k := (B o u).card
    have n : N=(B o v).card+k+s := one_drop h src av a ne
    have h2 : 2*(B o u).card ≤ N+1 := by omega
    have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
    change 3*s ≤ 2*k at mid
    change k ≤ 2*s at upper
    change 3 ≤ k at lo
    change k ≤ _ at major
    have qi := largeSinkQuota h src a av ne.symm sv (by omega) lo
      (by rw [eqr]; exact mid) half h2 major (p:=k+1-s) (by rw [eqr];change k+1-s+s=k+1;omega)
    have l := opposite_card h.tree h.cut (h.ori.edge a)
    rw [h.order] at l
    change k+_=_ at l
    apply mixedCap h a h2 mix _ qi (by omega)
    intro x hx
    change _ ≤ N+k
    by_cases d : N ≤ (wins R H x).card
    · have c : (wins R H x).card+2 < N+max (k-s) s := sourceScore h src av a ne major half hx d
      omega
    omega
  push Not at mix
  exact twoSinks h src av a ne mix sv lo major half upper (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem band (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (lo : 3 ≤ (B o u).card) (major : (B o u).card ≤ (B o v).card)
    (half : 2*(B o v).card ≤ N+1)
    (high : 2*(group B o (rest D o v u)).card ≤ (B o v).card)
    (mid : 3*(group B o (rest D o v u)).card ≤ 2*(B o u).card) : False := by
  by_cases large : 2*(group B o (rest D o v u)).card < (B o u).card
  · exact excludeConcentrated h src av a ne lo major half large
  by_cases mix : ∃ z, D v z
  · exact mixedSourceWide h src av a ne lo major half high (by omega) mix
  push Not at mix
  exact sinkSourceWide h src av a ne lo major half (by omega) mid mix
end SumnerCut.Mixed
end
