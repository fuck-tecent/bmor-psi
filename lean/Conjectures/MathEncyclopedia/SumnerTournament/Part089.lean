import Conjectures.MathEncyclopedia.SumnerTournament.Part088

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

set_option maxHeartbeats 4000000 in
theorem twoFifths (src : ∀ z, ¬D z o) (av : D o v) (a : D o u) (ne : u ≠ v)
    (major : (B o u).card ≤ (B o v).card) (half : 2*(B o v).card ≤ N+1)
    {x : V} (xh : x ∈ H) {r : ℕ} (dx : (wins R H x).card=N+r)
    (du : ∀ y ∈ H, (wins R H y).card ≤ N+r)
    (qi : Quota (N+1) D R (group B o (rest D o v u)) (rest D o v u) q)
    (st : q+2 ≤ (group B o (rest D o v u)).card)
    (cx : q < reachQuota D (B o v) v) (cy : q ≤ reachQuota D (B o u) u)
    (bal : fanMax D B o u+r < q) :
    2*N < 5*(B o v).card := by
  by_contra! size
  let M := (B o v).card
  let b := (B o u).card
  let s := (group B o (rest D o v u)).card
  let DX := fanMax D B o v
  let DY := fanMax D B o u
  have n : N=M+b+s := one_drop h src av a ne
  have d : M ≤ 2*DX+1 := by have c : M=_ := dims h av;unfold DX fanMax;omega
  have e : b ≤ 2*DY+1 := by have c : b=_ := dims h a;unfold DY fanMax;omega
  have bound : reachQuota D (B o u) u ≤ b-2 :=
    (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge a)).inside).trans (Nat.sub_le _ _)
  change 5*M ≤ _ at size
  change q+2 ≤ s at st
  change b ≤ M at major
  change DY+r < q at bal
  have ks : q+2 ≤ b := by omega
  have bs : q+2 ≤ M := by omega
  by_cases order : DY ≤ DX
  · let t := min DX (q-r-r/2)
    have high : t ≤ fanMax D B o v := min_le_left _ _
    have c : 0 < t := by unfold t;omega
    have pay : 2*(t+r)+r+1 ≤ 2*reachQuota D (B o v) v := by unfold t;omega
    obtain ⟨f,cf,fu,rf,paid⟩ := payAt h av xh dx du (t:=t) rfl c (by omega) high size
      (Or.inr ⟨by change 2*M+_+_ ≤ _;omega,pay⟩)
    apply secondPay h src av a ne xh dx du qi (by omega) bs ks st bal cf fu rf half
    change (DX ≤ _ ∧ DY ≤ DX) ∨ _
    unfold t at paid
    omega
  have eqr : rest D o u v = rest D o v u := by unfold rest;rw [erase_right_comm]
  have hi : 2*(B o u).card ≤ N+1 := by change 2*b ≤ _;omega
  obtain ⟨f,cf,fu,rf,paid⟩ := smallPayment h a xh dx du (t:=DY) rfl (by omega) (by omega)
    le_rfl (by change 5*b ≤ _;omega) (by change 2*b+_+_ ≤ _;omega)
  exact secondPay h src a av ne.symm xh dx du (p:=q) (by rw [eqr];exact qi) (by omega)
    ks bs (by rw [eqr];exact st) (by change DX+_ < _;omega) cf fu rf hi
    (Or.inl ⟨paid,le_of_not_ge order⟩)
end SumnerCut.Mixed
end
