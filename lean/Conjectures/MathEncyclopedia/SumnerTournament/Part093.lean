import Conjectures.MathEncyclopedia.SumnerTournament.Part092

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
theorem extraPressure (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    {k : W} {x : V} {r : ℕ} (L : Narrow B D R H N o v k u w x r) :
    N-(B o v).card+2*r ≤ 2*reachQuota D (B o v) v ∨
      N-(B o v).card-(B o w).card+r < reachQuota D (B o v) v := by
  let M := (B o v).card
  let b := (B o u).card
  let c := (B o w).card
  let Y := reachQuota D (B o u) u
  let q := reachQuota D (B o w) w
  let P := reachQuota D (B o v) v
  let p := r + min ((b+c-1)/2) b
  let E := rest D o u w
  obtain ⟨wu,wm⟩ := mem_erase.mp L.zw
  obtain ⟨wv,wk⟩ := mem_erase.mp wm
  have aw := kid.mp wk
  have sub : E ⊆ kids D o := (erase_subset _ _).trans (erase_subset _ _)
  have ve : v ∈ E := mem_erase.mpr ⟨wv.symm,mem_erase.mpr ⟨L.ne.symm,kid.mpr L.av⟩⟩
  have eq : E.erase v = (rest D o v u).erase w := by
    unfold E rest
    ext z; simp only [mem_erase]; tauto
  have half := cent (h.ori.edge L.av)
  rw [h.order] at half
  have n : N=b+c+(group B o E).card := one_drop h src L.au aw wu
  have sz : (group B o E).card = M+(group B o (E.erase v)).card := trimSize h L.av ve sub
  have vu : b ≤ M := L.mv u (kid.mpr L.au)
  have vw : c ≤ M := L.mv w wk
  have cu : q ≤ Y := L.great w wm
  have bu : Y ≤ b-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge L.au)).inside).trans (Nat.sub_le _ _)
  have bw : q ≤ c-2 := (quota_bound h.tree h.ori h.cut (h.cut (h.ori.edge aw)).inside).trans (Nat.sub_le _ _)
  have ub : b ≤ (B o k).card := L.runner u (mem_erase.mpr ⟨L.ne,kid.mpr L.au⟩)
  have wb : c ≤ (B o k).card := L.runner w wm
  have nk : N=M+(B o k).card+(group B o (rest D o v k)).card := one_drop h src L.av L.ak L.nk
  have tight : M < 2*(group B o (rest D o v k)).card := L.tight
  have fifth : 2*N < 5*M := L.fifth
  have bal : fanMax D B o u + r < q := L.bal
  have ks : q+2 ≤ b := by omega
  have bs : q+2 ≤ c := by omega
  have qp : q ≤ p := by unfold p;omega
  have cap : 2*p+1 ≤ b+c+2*r := by unfold p;omega
  have pc : p ≤ b+r := by unfold p;omega
  change N-M+2*r ≤ 2*P ∨ N-M-c+r < P
  by_contra! bad
  have cheap : P ≤ (group B o (E.erase v)).card+p := by unfold p;omega
  have qt : Quota (N+1) D R (group B o (E.erase v)) (E.erase v) p := by
    rw [eq]
    exact quotaGroup h cent ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
      (fun y j => (L.nextq y (mem_erase.mp j).2).trans qp)
  have qi := leading h L.av ve sub half qt cheap
  have eqr : rest D o w u = E := by unfold E rest;rw [erase_right_comm]
  by_cases good : p+1+fanMax D B o u ≤ min (fanMax D B o w) (q-r)+b+r
  · exact extraPair h src aw L.au wu.symm L.xh L.dx L.du (p:=p) (by rw [eqr];exact qi)
      (q:=q) le_rfl bs ks (by rw [eqr];exact vu.trans (by omega))
      (by change 5*c ≤ _;omega) (by change 2*c+_+_ ≤ _;omega) bal (by change _ ≤ c+b+_;omega) good
  have bal' : fanMax D B o w + r < q := by omega
  exact extraPair h src L.au aw wu L.xh L.dx L.du qi cu ks bs (vw.trans (by change M ≤ (group B o E).card;omega))
    (by change 5*b ≤ _;omega) (by change 2*b+_+_ ≤ _;omega) bal' cap
    (by change _ ≤ _+c+r;omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem heavyQuota (src : ∀ z, ¬D z o) (cent : Centroid T B o)
    {k : W} {x : V} {r : ℕ} (L : Narrow B D R H N o v k u w x r) :
    (B o v).card + 2*r ≤ 2*reachQuota D (B o v) v := by
  have g := extraPressure h src cent L
  have m := L.runner w (mem_erase.mp L.zw).2
  have tot := one_drop h src L.av L.ak L.nk
  have s := L.tight
  have d := L.half
  omega
end SumnerCut.Mixed
end
