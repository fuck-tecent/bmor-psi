import Conjectures.MathEncyclopedia.SumnerTournament.Part013

section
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
namespace SumnerCut
variable {W V : Type} [DecidableEq W] [DecidableEq V] [Fintype W]
  {T : SimpleGraph W} {B : W → W → Finset W}
  {D : W → W → Prop} {R : V → V → Prop} {n : ℕ}
  {S C : Finset W} {top : W} {U A : Finset V}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Peak (D : W → W → Prop) (B : W → W → Finset W) (S : Finset W) (v : W) (p : ℕ) :=
  ∀ y u, Gate D S v y u → reachQuota D (S ∩ B y u) u ≤ p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem peak_exists (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (S : Finset W) (v : W) :
    ∃ p ≤ S.card, Peak D B S v p ∧
      (p=0 ∨ ∃ y u, Gate D S v y u ∧ p=reachQuota D (S ∩ B y u) u) := by
  classical
  let F := (univ : Finset (W × W)).filter fun t => Gate D S v t.1 t.2
  let f := fun t : W × W => reachQuota D (S ∩ B t.1 t.2) t.2
  by_cases n : F.Nonempty
  · obtain ⟨⟨y,u⟩,m,maxi⟩ := exists_max_image F f n
    have g : Gate D S v y u := (mem_filter.mp m).2
    refine ⟨f (y,u),?_,fun i j h => maxi (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩),Or.inr ⟨y,u,g,rfl⟩⟩
    exact (span_bound tree ori cut (mem_inter.mpr ⟨g.mem,(cut (ori.edge g.edge)).inside⟩)).trans
      (card_le_card (span_sub.trans inter_subset_left))
  exact ⟨0,Nat.zero_le _,fun i j h => (n ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩).elim,Or.inl rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Prior (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) (S : Finset W) :=
  ∀ X : Finset W, X.card < S.card → ∀ x ∈ X, Quota n D R X {x} (reachQuota D X x)

omit [DecidableEq W] [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Prior.rev (h : Prior n D R S) : Prior n (flip D) (flip R) S := by
  intro X lt x hx
  rw [reachQuota_reverse]
  exact (h X lt x hx).reverse

omit [Fintype W] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Peak.cap {p : ℕ} (h : Peak D B S top p) (ori : Arcs T D) (cut : Branches T B)
    (base : top ∈ S) (prior : Prior n D R S) : Cap n (flip D) (flip R) B S top p := by
  intro y hy u hu nu uy
  have g : Gate D S top y u := ⟨hy,hu,nu,uy⟩
  have lt : (S ∩ B y u).card < S.card := by
    apply card_lt_card
    exact ⟨inter_subset_left,fun sub => disjoint_left.mp (g.avoid ori cut)
      (reach_root base) (mem_inter.mp (sub base)).2⟩
  have q := prior _ lt u (mem_inter.mpr ⟨hu,(cut (ori.edge g.edge)).inside⟩)
  have le := h y u g
  intro U A tour sub big many
  exact q.reverse U A tour sub big (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
structure Hard (n : ℕ) (D : W → W → Prop) (B : W → W → Finset W)
    (S : Finset W) (v u w : W) (p q : ℕ) : Prop where
  first : Gate D S v v u
  second : Gate (flip D) S v u w
  left : Peak D B S v p
  right : Peak (flip D) B S v q
  eqp : p = reachQuota D (S ∩ B v u) u
  eqq : q = reachQuota (flip D) (S ∩ B u w) w
  excessBound : n < S.card+p+q
  beyond : n+8 < 3*S.card
  missedMany : n+5 < 2*S.card+(missed D S v).card
  scarce : 2*(neg D S v).card + 4 + reachQuota D S v <
    S.card + (reach (flip D) S v).card + (outLeaves (flip D) (reach (flip D) S v)).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def Finish (n : ℕ) (D : W → W → Prop) (R : V → V → Prop) (B : W → W → Finset W) :=
  ∀ (S : Finset W) (v u w : W) (p q : ℕ), v ∈ S → 2*S.card ≤ n → Prior n D R S →
    Hard n D B S v u w p q → Quota n D R S {v} (reachQuota D S v)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem close_side (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (base : top ∈ S) (half : 2*S.card ≤ n)
    (prior : Prior n D R S) (fin : Finish n D R B) {u w : W} {p q : ℕ}
    (g : Gate D S top top u) (h : Gate (flip D) S top u w)
    (a : Peak D B S top p) (b : Peak (flip D) B S top q)
    (x : p = reachQuota D (S ∩ B top u) u) (y : q = reachQuota (flip D) (S ∩ B u w) w)
    (excessBound : n < S.card+p+q) :
    Quota n D R S {top} (reachQuota D S top) := by
  by_cases r : 3*S.card ≤ n+8
  · exact quota_range tree ori cut ih base half r
  by_cases m : 2*S.card+(missed D S top).card ≤ n+5
  · exact quota_of_missed tree ori cut ih base half m
  by_cases l : S.card + (reach (flip D) S top).card +
       (outLeaves (flip D) (reach (flip D) S top)).card ≤
       2*(neg D S top).card + 4 + reachQuota D S top
  · exact quota_of_neg tree ori cut ih base half l
  exact fin S top u w p q base half prior ⟨g,h,a,b,x,y,excessBound,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem reduce_quota (tree : T.IsTree) (ori : Arcs T D) (cut : Branches T B)
    (ih : Smaller n D R) (fin : Finish n D R B) (rev : Finish n (flip D) (flip R) B)
    (base : top ∈ S) (half : 2*S.card ≤ n) :
    Quota n D R S {top} (reachQuota D S top) := by
  classical
  suffices aux : ∀ k : ℕ, ∀ X : Finset W, X.card = k → 2*k ≤ n → ∀ v ∈ X,
      Quota n D R X {v} (reachQuota D X v) from aux _ S rfl half top base
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ind =>
    intro X sz bound v hv
    have prior : Prior n D R X := fun Z lt => ind Z.card (by omega) Z rfl (by omega)
    obtain ⟨p,lp,a,ma⟩ := peak_exists tree ori cut X v
    obtain ⟨q,lq,b,mb⟩ := peak_exists tree ori.reverse cut X v
    have pos := card_pos.mpr (show X.Nonempty from ⟨_,hv⟩)
    by_cases budget : X.card+p+q ≤ n
    · exact quota_of_caps tree ori cut ih (by omega) hv (b.cap ori.reverse cut hv prior.rev)
        (a.cap ori cut hv prior) (by omega)
    obtain h|⟨y,u,g,x⟩ := ma
    · omega
    obtain h|⟨z,w,h,l⟩ := mb
    · omega
    rcases fork_at_root g h tree ori cut hv (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact close_side tree ori cut ih hv (by omega) prior fin g h a b x l (by omega)
    · have t := close_side tree ori.reverse cut ih.reverse hv (by omega) prior.rev rev h g b a l x (by omega)
      rw [reachQuota_reverse] at t
      exact t.reverse

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.light {u w z r : W} {p q : ℕ}
    (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n)
    (g : Gate (flip D) S top z r) (ne : z ≠ u) :
    S.card + p + reachQuota (flip D) (S ∩ B z r) r ≤ n := by
  by_contra hi
  rw [a.eqp] at hi
  rcases fork_at_root a.first g tree ori cut base (by omega) with ⟨_,e⟩|⟨_,e⟩
  · exact ne e
  · exact g.outside (e ▸ reach_root base)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Hard.restore_off {u w : W} {p q : ℕ}
    (a : Hard n D B S top u w p q) (tree : T.IsTree) (ori : Arcs T D)
    (cut : Branches T B) (base : top ∈ S) (half : 2*S.card ≤ n) (prior : Prior n D R S)
    [DecidableRel R] (ih : Smaller n D R) (tour : Tournament R U) (big : n+S.card ≤ U.card+2)
    {f : W → V} (cg : CopyOn D R (reach D S top) f) (inside : (reach D S top).image f ⊆ U)
    (deg : ∀ z ∈ reach D S top, z ≠ u → n ≤ (wins (flip R) U (f z)).card+1+p)
    (atU : S.card+q ≤ (wins (flip R) U (f u)).card+1) :
    ∃ l, CopyOn D R S l ∧ S.image l ⊆ U ∧ ∀ y ∈ reach D S top, l y = f y := by
  have sp := card_pos.mpr (show S.Nonempty from ⟨_,base⟩)
  apply restore ori cut ih (by omega) tour big cg inside reach_subset (fun _ h _ j => reach_step h j)
  intro z hz r hr nr d
  have g : Gate (flip D) S top z r := ⟨hz,hr,nr,d⟩
  have av := reach_away cut ori d hz nr
  have lt : (S ∩ B z r).card < S.card :=
    card_lt_card ⟨inter_subset_left,fun sub => disjoint_left.mp av (reach_root base) (mem_inter.mp (sub base)).2⟩
  refine ⟨av,_,prior _ lt r (mem_inter.mpr ⟨hr,(cut (ori.edge d).symm).inside⟩),?_⟩
  by_cases e : z=u
  · subst z
    have le := a.right _ _ g
    rw [reachQuota_reverse] at le
    omega
  have le := a.light tree ori cut base half g e
  rw [reachQuota_reverse] at le
  have l := deg z hz e
  omega
end SumnerCut
end
