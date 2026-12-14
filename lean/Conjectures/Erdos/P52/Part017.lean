import Mathlib
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part016

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {I : Type} {V B : I → Type} (G : ∀ i, Map (V i))
  (stub : ∀ i, B i → Dart (V i)) (inj : ∀ i, Injective (stub i))
  (fixed : ∀ i s, (G i).flip (stub i s) = stub i s) (φ : Sigma B → Sigma B)
  (inv : Involutive φ)

set_option maxHeartbeats 4000000 in
lemma join_inner (i) {v w} (h : (G i).Reach v w) : ((join G stub inj fixed φ inv)).Reach ⟨i,v⟩ ⟨i,w⟩ := by
  refine h.map (Sigma.mk i) ?_
  intro d
  by_cases a : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := a
    rw [fixed i s]; exact Relation.ReflTransGen.refl
  have e := ((join G stub inj fixed φ inv)).reach_flip (embedDart i d)
  rw [join_flip_other _ _ _ _ _ _ i d a] at e
  exact e

def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ x, (φ ⟨i,x⟩).1 = j

set_option maxHeartbeats 4000000 in
lemma wire_step (d : Dart (Sigma V)) : WiringReach φ d.1.1 (((join G stub inj fixed φ inv)).flip d).1.1 := by
  revert d
  refine stub_cases stub ?_ ?_
  · intro s
    rw [join_flip_stub]
    exact .tail .refl ⟨s.2,rfl⟩
  · intro i d e
    rw [join_flip_other _ _ _ _ _ _ _ _ e]
    exact .refl

set_option maxHeartbeats 4000000 in
lemma join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub inj fixed φ inv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · intro h
    exact h.induct (P:=fun z => WiringReach φ x.1 z.1) .refl fun z p ih =>
      Relation.ReflTransGen.trans ih (wire_step _ _ _ _ _ _ (z,p))
  obtain ⟨i,y⟩ := y
  change WiringReach φ x.1 i → _
  intro h
  induction h with
  | refl => exact join_inner _ _ _ _ _ _ x.1 (conn _ _ y)
  | @tail i j g e ih =>
    obtain ⟨s,rfl⟩ := e
    have a := ((join G stub inj fixed φ inv)).reach_flip (embedStub stub ⟨i,s⟩)
    rw [join_flip_stub] at a
    exact ((ih _).trans a).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))

set_option maxHeartbeats 4000000 in
lemma join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub inj fixed φ inv)).Preconn ↔ ∀ i j, WiringReach φ i j := by
  constructor
  · intro hg i j
    exact (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (hg ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩)
  exact fun g x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (g _ _)

set_option maxHeartbeats 4000000 in
lemma totalArea_sigma [Fintype I] [∀ i, Finite (V i)] (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let _ : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s) {x : s.Input}

open Map
structure Pages (t : B.Job x) where
  V : s.pid → Type
  [fin : ∀ p, Finite (V p)]
  face : ∀ p, V p → B.L.R
  G : ∀ p, Map (V p)
  tab : ∀ p, Multiset.tab (face p) = (t.2 p).rows
  matched : ∀ p, (G p).Match (onPorts B.L.sock (face p))
instance instP52Pagesfin : (fun {α : Sort _} (_ : α) => α) (@Pages.fin) := @Pages.fin

set_option maxHeartbeats 4000000 in
lemma pages (t : B.Job x) : Nonempty (B.Pages t) := by
  choose V fin f eq using fun p => Multiset.exists_tab (t.2 p).rows
  let _ := fin
  choose G m using fun p => (t.2 p).valid.exists_match (eq p)
  exact ⟨V,f,G,eq,m⟩

abbrev ChannelEnd (s : Scale) := Fin s.L × Fin s.n
abbrev BandEnd (s : Scale) := Σ _ : s.pid, ChannelEnd s
def mate (d : BandEnd s) : BandEnd s :=
  ⟨s.neighbor d.1 d.2.1,d.2.1,d.2.2.rev⟩

set_option maxHeartbeats 4000000 in
lemma mate_involutive : Function.Involutive (mate (s:=s)) := by
  rintro ⟨p,a,j⟩
  simp [mate,s.neighbor_neighbor]

namespace Pages
variable {B} {t : B.Job x} (P : B.Pages t)

set_option maxHeartbeats 4000000 in
lemma faithful (p) : Function.Injective (onPorts B.L.sock (P.face p)) :=
  (t.2 p).valid.sock_inj (P.tab p)
set_option maxHeartbeats 4000000 in
lemma disk (p) : (P.G p).Panel (B.L.terminal ∘ P.face p) :=
  ((t.2 p).valid.sound (P.tab p) (P.matched p)).2
def plug (p) (c : ChannelEnd s) : Dart (P.V p) := ((P.disk p).root (s.socket c.1 c.2),0)

set_option maxHeartbeats 4000000 in
lemma plug_inj (p) : Function.Injective (P.plug p) := by
  intro a b h
  exact Prod.ext_iff.mpr (socket_inj ((P.disk p).root_injective (congrArg Prod.fst h)))

set_option maxHeartbeats 4000000 in
lemma plug_free (p d) : (P.G p).flip (P.plug p d) = P.plug p d := (P.disk p).flip_root _

def graph := Map.join P.G P.plug P.plug_inj P.plug_free mate mate_involutive

set_option maxHeartbeats 4000000 in
lemma flip (p a j) :
    P.graph.flip (embedDart p (P.plug p (a,j))) =
      embedDart (s.neighbor p a) (P.plug (s.neighbor p a) (a,j.rev)) :=
  join_flip_stub P.G P.plug P.plug_inj P.plug_free mate mate_involutive ⟨p,a,j⟩

set_option maxHeartbeats 4000000 in
lemma stay (p d) (h : d ∉ Set.range (P.plug p)) :
    P.graph.flip (embedDart p d) = embedDart p ((P.G p).flip d) :=
  join_flip_other P.G P.plug _ _ mate _ p d h

set_option maxHeartbeats 4000000 in
lemma connected : P.graph.Preconn := by
  intro u v
  apply (join_reach_iff P.G P.plug P.plug_inj P.plug_free mate mate_involutive
    (fun p => (P.disk p).preconn) u v).mpr
  exact s.neighbor_induct (P:=WiringReach mate u.1) u.1 .refl
    (fun _ i e => .tail e ⟨(i,⟨0,s.B_pos peak⟩),rfl⟩) v.1

end Pages

end SumProductProof.First.Library

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

def row (u : Sigma P.V) : B.Row := (head x t.1 u.1,P.face u.1 u.2)

set_option maxHeartbeats 4000000 in
lemma row_tab : Multiset.tab P.row = B.rows t := by
  rw [Multiset.tab_sigma,Multiset.sum_tab,rows]
  exact Finset.sum_congr rfl fun p _ => by rw [← P.tab,Multiset.map_tab]; rfl

set_option maxHeartbeats 4000000 in
lemma inject : Function.Injective P.row := by
  rintro ⟨p,u⟩ ⟨q,v⟩ e
  have hp : p = q := congrArg (fun r => r.1.1) e
  subst q
  have ht : u = v := (t.2 p).valid.inj (P.tab p) (congrArg Prod.snd e)
  rw [ht]

set_option maxHeartbeats 4000000 in
lemma shows (p u i) (h : B.L.terminal (P.face p u) = some i) :
    B.L.bit (P.face p u) = s.words x t.1 p i := by
  have val := (t.2 p).valid.exposes
  rw [← P.tab,Knit.exposes_tab] at val
  exact val u i h

set_option maxHeartbeats 4000000 in
lemma read (u) : B.Reads (P.row u) := by
  intro i h
  rw [row]
  exact (P.shows u.1 u.2 _ h).trans (s.at_head _ i)

set_option maxHeartbeats 4000000 in
lemma at_wire (p d a j) :
    B.wire (onDart (P.face p) d) a j ↔ d = P.plug p (a,j) := by
  constructor
  · rintro ⟨z,h⟩
    exact Prod.ext ((P.disk p).eq_root h) z
  rintro rfl
  exact ⟨rfl,(P.disk p).terminal_root _⟩

set_option maxHeartbeats 4000000 in
lemma bit (p a j) :
    B.L.bit (P.face p (P.plug p (a,j)).1) = t.1.2.val p a j :=
  (P.shows _ _ _ ((P.disk p).terminal_root _)).trans (s.at_socket _ _ _)

end SumProductProof.First.Library.Pages

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

set_option maxHeartbeats 4000000 in
lemma inside (p d) (h : d ∉ Set.range (P.plug p)) :
    B.Link (onDart P.row (embedDart p d)) (onDart P.row (P.graph.flip (embedDart p d))) := by
  rw [P.stay p d h]
  refine .inl ⟨⟨P.matched p d,?_⟩,rfl⟩
  rintro ⟨a,j,k⟩
  exact h ⟨(a,j),((P.at_wire p d a j).mp k).symm⟩

set_option maxHeartbeats 4000000 in
lemma outside (p a j) :
    let d := embedDart (V:=P.V) p (P.plug p (a,j))
    B.Link (onDart P.row d) (onDart P.row (P.graph.flip d)) := by
  dsimp only
  rw [P.flip]
  have pair := P.matched p (P.plug p (a,j))
  rw [P.plug_free] at pair
  refine .inr ⟨a,⟨pair,?_,j,(P.at_wire _ _ _ _).mpr rfl,(P.at_wire _ _ _ _).mpr rfl⟩,rfl,rfl⟩
  exact (P.bit p a j).trans ((t.1.2.property p a j).trans (P.bit _ _ _).symm)

set_option maxHeartbeats 4000000 in
lemma lays : B.Layout P.graph P.row := by
  have edges : ∀ d, B.Link (onDart P.row d) (onDart P.row (P.graph.flip d)) := by
    refine stub_cases P.plug ?_ P.inside
    rintro ⟨p,a,j⟩
    exact P.outside p a j
  exact fun v => ⟨P.read v,fun i => edges (v,i)⟩

set_option maxHeartbeats 4000000 in
lemma fixed (p : s.pid) (d : Dart (P.V p)) (q : s.pid) (e : Dart (P.V q))
    (h : B.Link (onDart P.row (embedDart p d)) (onDart P.row (embedDart q e))) :
    P.graph.flip (embedDart p d) = embedDart q e := by
  rcases h with ⟨⟨eq,off⟩,same⟩|⟨a,⟨_,_,j,u,v⟩,source,_⟩
  · have hq : q = p := congrArg Prod.fst same
    subst q
    have hd : d ∉ Set.range (P.plug p) := by
      rintro ⟨⟨a,j⟩,rfl⟩
      exact off ⟨a,j,(P.at_wire _ _ _ _).mpr rfl⟩
    rw [P.stay p d hd]
    exact congrArg (embedDart p) (P.faithful p ((P.matched p d).trans eq.symm))
  · change q = s.neighbor p a at source
    subst q
    rw [(P.at_wire p d a j).mp u,(P.at_wire _ e a j.rev).mp v]
    exact P.flip p a j

set_option maxHeartbeats 4000000 in
lemma unique (H : Map (Sigma P.V)) (g : B.Layout H P.row) : H = P.graph := by
  apply Map.ext
  funext d
  have link : B.Link (onDart P.row d) (onDart P.row (H.flip d)) := (g d.1).2 d.2
  exact (P.fixed d.1.1 (d.1.2,d.2) (H.flip d).1.1 ((H.flip d).1.2,(H.flip d).2) link).symm

end SumProductProof.First.Library.Pages

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

abbrev terminalEnd (p) (i : Fin s.ports) : Dart (P.V p) := ((P.disk p).root i,0)
def evalAt (u : Dart (Sigma P.V) → Plane) (p : s.pid) (i : Fin s.ports) : Plane := u (embedDart p (P.terminalEnd p i))

variable {P} {u : Dart (Sigma P.V) → Plane} (hu : P.graph.Flow [] u)
include hu

set_option maxHeartbeats 4000000 in
lemma restricted (p) :
    (P.G p).Flow (List.ofFn (P.terminalEnd p)) (u ∘ embedDart p) := by
  refine ⟨fun v => hu.sum ⟨p,v⟩,?_⟩
  intro d hd
  have free : d ∉ Set.range (P.plug p) := by
    rintro ⟨⟨a,j⟩,rfl⟩
    exact hd (List.mem_ofFn.mpr ⟨s.socket a j,rfl⟩)
  exact (congrArg u (P.stay p d free)).symm.trans (hu.neg _ (by simp))

set_option maxHeartbeats 4000000 in
lemma zero_head (p k) : P.evalAt u p (s.slotH k) = 0 := by
  have free : P.terminalEnd p (s.slotH k) ∉ Set.range (P.plug p) := by
    rintro ⟨⟨a,j⟩,eq⟩
    have e : s.socket a j = s.slotH k := (P.disk p).root_injective (congrArg Prod.fst eq)
    have v := congrArg Fin.val e
    simp only [Scale.socket,Scale.slotH,Fin.val_natAdd,Fin.val_castAdd] at v
    omega
  refine hu.closed (d:=embedDart p (P.terminalEnd p (s.slotH k))) ?_
  rw [P.stay _ _ free,(P.disk p).flip_root]

set_option maxHeartbeats 4000000 in
lemma band_end (p a j) :
    P.evalAt u (s.neighbor p a) (s.socket a j.rev) = -P.evalAt u p (s.socket a j) := by
  exact (congrArg u (P.flip p a j)).symm.trans (hu.neg _ (by simp))

end SumProductProof.First.Library.Pages

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open Map

set_option maxHeartbeats 4000000 in
lemma vertical_append (L : List (List Plane)) (h : ∀ b ∈ L, b.sum.1 = 0) :
    L.flatten.sum.1 = 0 ∧ area L.flatten = (L.map area).sum := by
  induction L with
  | nil => constructor <;> rfl
  | cons b L ih =>
    have hb := h b List.mem_cons_self
    obtain ⟨ht,ha⟩ := ih fun a e => h a (List.mem_cons_of_mem _ e)
    rw [List.flatten_cons,List.sum_append,Prod.fst_add,hb,ht,zero_add,area_append,ha]
    simp [-List.sum_flatten,wedge,hb,ht]

set_option maxHeartbeats 4000000 in
lemma units_zero (n : ℕ) : area (List.replicate n (0 : Plane)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,area_cons,ih]; simp [wedge]

set_option maxHeartbeats 4000000 in
lemma reverse_neg (l : List Plane) : area l.reverse = -area l := by
  induction l with
  | nil => simp [area]
  | cons a l ih =>
    rw [List.reverse_cons,area_append,ih,List.sum_reverse,List.sum_singleton,
      wedge_flip _ a,area_cons]
    simp [area,wedge]
    ring

set_option maxHeartbeats 4000000 in
lemma switch {n : ℕ} (f g : Fin n → Plane) (h : ∀ j, g j.rev = -f j) :
    lineArea g = -lineArea f := by
  have e : (List.ofFn g).reverse = List.ofFn (fun j => -f j) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn,← h]
    apply congrArg g
    apply Fin.ext
    simp [Fin.rev]
    omega
  have a := reverse_neg (List.ofFn g)
  rw [e] at a
  have z : lineArea f = -lineArea g := (opposite f).symm.trans a
  rw [z,neg_neg]

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {s : Scale}

set_option maxHeartbeats 4000000 in
lemma grouped (u : Fin s.ports → Plane) (head : ∀ k, u (s.slotH k) = 0)
    (band : ∀ a, ∑ j, (u (s.socket a j)).1 = 0) :
    lineArea u = ∑ a, lineArea (fun j => u (s.socket a j)) := by
  have z (h : s.headLen ≤ s.headLen + s.L*s.n) :
      (fun k => u (Fin.castLE h k)) = fun _ => 0 := funext head
  have ind (a : Fin s.L) (j : Fin s.n) (h : a.val*s.n+j.val < s.L*s.n) :
      (⟨_,h⟩ : Fin (s.L*s.n)) = finProdFinEquiv (a,j) :=
    Fin.ext (by simp [Nat.add_comm,Nat.mul_comm])
  unfold lineArea
  rw [List.ofFn_add,List.ofFn_mul]
  simp only [z,List.ofFn_const,ind,area_append,units_zero,List.sum_replicate,smul_zero,
    zero_add]
  have left (p : Plane) : wedge 0 p = 0 := by simp [wedge]
  rw [left,add_zero,(vertical_append _ ?_).2,List.map_ofFn,List.sum_ofFn]
  · rfl
  intro b hb
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hb
  rw [List.sum_ofFn,Prod.fst_sum]
  exact band a

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

abbrev track (p : s.pid) (a : Fin s.L) (j : Fin s.n) : Dart (Sigma P.V) := embedDart p (P.plug p (a,j))
def current (u : Dart (Sigma P.V) → Plane) (p a) := lineArea fun j => u (P.track p a j)

set_option maxHeartbeats 4000000 in
lemma split_area {u : Dart (Sigma P.V) → Plane} (g : P.graph.Flow [] u)
    (p) (e : ∀ a, ∑ j, (u (P.track p a j)).1 = 0) :
    totalArea (u ∘ embedDart p) = ∑ a, P.current u p a := by
  rw [(P.disk p).disk _ (restricted g p),List.map_ofFn]
  exact grouped (P.evalAt u p) (zero_head g p) e

set_option maxHeartbeats 4000000 in
lemma cancel {u : Dart (Sigma P.V) → Plane} (g : P.graph.Flow [] u) (a) :
    ∑ p, P.current u p a = 0 := by
  let e : Equiv.Perm s.pid := (show Function.Involutive (s.neighbor · a) from
    fun p => s.neighbor_neighbor p a).toPerm
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  apply Fintype.sum_equiv e
  intro p
  exact (switch (fun j => u (P.track p a j)) (fun j => u (P.track (s.neighbor p a) a j))
    (band_end g p a)).symm

set_option maxHeartbeats 4000000 in
lemma limited : P.graph.Limited (s.N*s.L) := by
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,s.pid_card,Fintype.card_fin])
  let test : (Dart (Sigma P.V) → ℚ) →ₗ[ℚ] (Fin (s.N*s.L) → ℚ) :=
    { toFun f k := ∑ j, f (P.track (e.symm k).1 (e.symm k).2 j)
      map_add' := by intros; funext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; funext; simp [Finset.mul_sum] }
  refine ⟨test,fun u g v => ?_⟩
  have eq (p a) : ∑ j, (u (P.track p a j)).1 = 0 := by
    have w := congrFun v (e (p,a))
    simpa [test] using w
  rw [totalArea_sigma]
  simp_rw [fun p => P.split_area g p (eq p)]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => P.cancel g a

set_option maxHeartbeats 4000000 in
lemma sparse : P.graph.Sparse (s.N*s.L) := P.limited.sparse

end SumProductProof.First.Library.Pages

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {K K' X : Type*} {V W : Type}

set_option maxHeartbeats 4000000 in
lemma Map.Match.unique {s : Dart V → Socket K} {G H : Map V} (h : G.Match s) (k : H.Match s)
    (inj : Function.Injective s) : G = H := Map.ext (funext fun d => inj ((h d).trans (k d).symm))
set_option maxHeartbeats 4000000 in
lemma Map.Match.rename {s : Dart V → Socket K} {G : Map V} (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match (s ∘ onDart e.symm) := by
  intro d
  simpa [Map.rename_flip,onDart] using h (onDart e.symm d)

variable {A : Type}
def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i),e.nbr i)
set_option maxHeartbeats 4000000 in
lemma Map.match_env_of (G : Map V) (f : V → A) :
    G.Match (onPorts Env.sock (G.env f)) := by
  intro d
  simp [onPorts,Env.sock]
set_option maxHeartbeats 4000000 in
lemma Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun x => (e x).self) v := by
  constructor
  · intro h v
    exact Env.ext rfl (funext fun i => congrArg Prod.fst (h (v,i)).symm)
  intro h
  let f v := (e v).self
  have eq : e = G.env f := funext h
  rw [eq]
  exact G.match_env_of f

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Function

structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K*k

structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v,c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v,c v)) v)) :
    Cut G n (key ∘ c) a K

instance instP52SepSchemefinite : (fun {α : Sort _} (_ : α) => α) (@SepScheme.finite) := @SepScheme.finite

namespace Separator

structure Led {V I : Type} (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

set_option maxHeartbeats 4000000 in
lemma Led.base {V I : Type} (G : Map V) (n : V → I) (hn : Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_,fun _ => ⟨_,rfl,rfl⟩⟩
  have a : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  rw [a]; exact Relation.ReflTransGen.refl

end Separator

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} {M R K : ℕ}

structure LabelData (B : Library s) (M R K : ℕ) where
  scheme : SepScheme M R K
  name : B.Row ↪ Fin M

namespace LabelData
variable {B : Library s} (P : LabelData B M R K)

abbrev Color := B.Row × P.scheme.alphabet
def label (z : P.Color) := (P.name z.1,z.2)
def legal (e : Env P.Color) :=
  B.check (e.map Prod.fst) ∧ P.scheme.test (e.map P.label)

abbrev Row := {e // P.legal e}
def plain (r : P.Row) : B.Row := r.val.self.1
def key (r : P.Row) : Fin M := P.scheme.key r.val.self.2
abbrev wire (r : P.Row) := r.val.sock
def erase (m : Multiset P.Row) := m.map P.plain
def Sound (x : s.Input) (m : Multiset P.Row) := Bal P.wire m ∧ B.Checks x (P.erase m)

variable {V : Type} {P} {G : Map V} {f : V → P.Row}
set_option maxHeartbeats 4000000 in
lemma env_eq (m : G.Match (onPorts P.wire f)) (v) :
    (f v).val = G.env (fun u => (f u).val.self) v :=
  (Map.match_env (e:=fun w => (f w).val)).mp m v

set_option maxHeartbeats 4000000 in
lemma layout (m : G.Match (onPorts P.wire f)) : B.Layout G (P.plain ∘ f) := by
  intro v
  have h := (f v).property.1
  rw [env_eq m v,Map.env_map] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma valid_labels (m : G.Match (onPorts P.wire f)) (v) :
    P.scheme.test (G.env (fun z => (P.name (P.plain (f z)),(f z).val.self.2)) v) := by
  have h := (f v).property.2
  rw [env_eq m v,Map.env_map] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma extract {x : s.Input} {m : Multiset P.Row} (h : P.Sound x m) :
    ∃ t : B.Job x, B.rows t = P.erase m ∧ B.accepted t := by
  obtain ⟨V,fin,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨g,mg⟩ := bal_tab.mp h.1
  have c := h.2
  rw [erase,Multiset.map_tab] at c
  let T : B.Trace x V := ⟨g,P.plain ∘ f,layout mg,c.marks⟩
  have eq : B.rows T.job = P.erase (Multiset.tab f) := by
    rw [T.recovered,erase,Multiset.map_tab]
    rfl
  refine ⟨T.job,eq,(B.gate _).mp ?_⟩
  rw [eq]
  exact h.2.gate
end LabelData

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

variable {t : B.Job x} (Q : B.Pages t)

set_option maxHeartbeats 4000000 in
lemma labels : ∃! c : Sigma Q.V → P.scheme.alphabet, ∀ v, P.scheme.test
    (Q.graph.env (fun w => ((P.name ∘ Q.row) w,c w)) v) :=
  P.scheme.valid Q.graph (P.name ∘ Q.row) (P.name.injective.comp Q.inject)
def tags := (P.labels Q).exists.choose

set_option maxHeartbeats 4000000 in
lemma good (v) :
    P.scheme.test (Q.graph.env (fun w => (P.name (Q.row w), P.tags Q w)) v) :=
  (P.labels Q).exists.choose_spec v

def colored (v : Sigma Q.V) : P.Color := (Q.row v,P.tags Q v)
def fill (v : Sigma Q.V) : P.Row :=
  ⟨Q.graph.env (P.colored Q) v, Q.lays v, P.good Q v⟩

set_option maxHeartbeats 4000000 in
lemma filled : Q.graph.Match (onPorts P.wire (P.fill Q)) :=
  Q.graph.match_env_of (P.colored Q)

def bag := Multiset.tab (P.fill Q)

set_option maxHeartbeats 4000000 in
lemma balanced : Bal P.wire (P.bag Q) := bal_tab.mpr ⟨_,P.filled Q⟩
set_option maxHeartbeats 4000000 in
lemma erases : P.erase (P.bag Q) = B.rows t := by
  rw [erase,bag,Multiset.map_tab,← Q.row_tab]
  rfl

set_option maxHeartbeats 4000000 in
lemma cut : Cut Q.graph (P.name ∘ Q.row) (P.key ∘ P.fill Q) R K :=
  P.scheme.cut _ _ (P.name.injective.comp Q.inject) _ (P.good Q)

set_option maxHeartbeats 4000000 in
lemma filled_unique (g : Sigma Q.V → P.Row) (h : P.plain ∘ g = Q.row)
    (m : Q.graph.Match (onPorts P.wire g)) : g = P.fill Q := by
  have gt : (fun w => (g w).val.self.2) = P.tags Q := by
    apply (P.labels Q).unique _ (P.good Q)
    rw [← h]
    exact valid_labels m
  have eq : (fun w => (g w).val.self) = P.colored Q :=
    funext fun v => Prod.ext (congrFun h v) (congrFun gt v)
  funext v
  apply Subtype.ext
  rw [env_eq m v,eq]
  rfl

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

variable {t : B.Job x} (Q : B.Pages t)

set_option maxHeartbeats 4000000 in
lemma reindex (m : Multiset P.Row) (e : P.erase m = B.rows t) :
    ∃ g : Sigma Q.V → P.Row, Multiset.tab g = m ∧ P.plain ∘ g = Q.row := by
  obtain ⟨V,fin,f,rfl⟩ := Multiset.exists_tab m
  rw [erase,Multiset.map_tab,← Q.row_tab] at e
  obtain ⟨a,k⟩ := Multiset.tab_eq_iff.mp e.symm
  exact ⟨f ∘ a, Multiset.tab_reindex a f, funext fun v => (k v).symm⟩

set_option maxHeartbeats 4000000 in
lemma forces (m : Multiset P.Row) (bal : Bal P.wire m) (e : P.erase m = B.rows t) :
    m = P.bag Q := by
  obtain ⟨g,rfl,h⟩ := P.reindex Q m e
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  have la := layout hH
  rw [h] at la
  have eq := Q.unique H la
  subst H
  exact congrArg Multiset.tab (P.filled_unique Q g h hH)

set_option maxHeartbeats 4000000 in
lemma bag_sound (h : B.Feasible) (a : B.accepted t) : P.Sound x (P.bag Q) :=
  ⟨P.balanced Q,by rw [P.erases]; exact (B.check_rows h t).mpr a⟩

set_option maxHeartbeats 4000000 in
lemma covered (m : Multiset P.Row) (h : P.Sound x m) :
    ∃ (j : B.Job x) (A : B.Pages j), B.accepted j ∧ m = P.bag A := by
  obtain ⟨j,e,a⟩ := extract h
  obtain ⟨A⟩ := B.pages j
  exact ⟨j,A,a,P.forces A m h.1 e.symm⟩

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {A X : Type}

def pairCharge (u v : A) : A → ℤ := postAt u 1 + postAt v (-1)
def portCharge (F : X → Port → Socket A) (x : X) :=
  ∑ i, pairCharge (F x i) (F x i).swap

set_option maxHeartbeats 4000000 in
lemma units_count [DecidableEq A] (m : Multiset A) (a : A) :
    (m.map (postAt · 1)).sum a = m.count a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons v m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,Multiset.count_cons,ih]
    by_cases e : a = v <;> simp [postAt,e,add_comm]

set_option maxHeartbeats 4000000 in
lemma pairs_count [DecidableEq A] (m : Multiset (Socket A)) (a : Socket A) :
    (m.map (fun u => pairCharge u u.swap)).sum a =
      (m.count a : ℤ) - m.count a.swap := by
  have neg : (fun u : Socket A => postAt u.swap (-1)) = (fun u => -(postAt u.swap 1)) := by
    funext u r
    by_cases e : r = u.swap <;> simp [postAt,e]
  unfold pairCharge
  rw [Multiset.sum_map_add,neg,Pi.add_apply,units_count,Multiset.sum_map_neg,Pi.neg_apply]
  have h : ((m.map Prod.swap).map (postAt · 1)).sum a = (m.count a.swap : ℤ) := by
    rw [units_count]
    have k : (m.map Prod.swap).count a = m.count a.swap := by
      simpa using Multiset.count_map_eq_count' Prod.swap m Prod.swap_injective a.swap
    exact congrArg Nat.cast k
  rw [Multiset.map_map] at h
  exact congrArg (fun z : ℤ => m.count a + -z) h

set_option maxHeartbeats 4000000 in
lemma ports_total (F : X → Port → Socket A) (m : Multiset X) :
    (m.map (portCharge F)).sum = ((sockets F m).map (fun u => pairCharge u u.swap)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [sockets]
  | cons v m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    unfold sockets
    rw [Multiset.cons_bind,Multiset.map_add,Multiset.sum_add,Multiset.map_tab,Multiset.sum_tab]
    rfl

set_option maxHeartbeats 4000000 in
lemma ports_iff (F : X → Port → Socket A) (m : Multiset X) :
    (∀ a, (m.map (portCharge F)).sum a ≤ 0) ↔ Bal F m := by
  rw [ports_total,Bal,inBal_count]
  simp_rw [pairs_count,sub_nonpos,Int.ofNat_le]
  exact ⟨fun h a => le_antisymm (by simpa using h a.swap) (h a),
    fun h a => (h a).symm.le⟩

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} {X : Type}
abbrev InputMark (s : Scale) := Bool × (s.pid × Bool)
def ticket (a : s.pid × Bool) : InputMark s → ℤ := pairCharge (true,a) (false,a)

set_option maxHeartbeats 4000000 in
lemma ticket_total (m : Multiset (s.pid × Bool)) (a : s.pid × Bool) (b : Bool) :
    (m.map ticket).sum (b,a) = if b then (m.count a : ℤ) else -(m.count a : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,ih,Multiset.count_cons]
    cases b <;> by_cases e : a = u <;> simp [ticket,pairCharge,postAt,e,add_comm]

set_option maxHeartbeats 4000000 in
lemma compare_tickets (m n : Multiset (s.pid × Bool)) :
    (∀ a, (m.map ticket).sum a - (n.map ticket).sum a ≤ 0) ↔ m = n := by
  constructor
  · intro h
    apply Multiset.ext.mpr
    intro a
    have u := h (true,a)
    have v := h (false,a)
    rw [ticket_total,ticket_total] at u v
    simp only [↓reduceIte,Bool.false_eq_true] at u v
    omega
  rintro rfl a
  exact sub_nonpos.mpr le_rfl

namespace Library
variable (B : Library s)

def markCharge (r : B.Row) : InputMark s → ℤ := if B.first r.2 then ticket (B.identity r) else 0

set_option maxHeartbeats 4000000 in
lemma sum_marks (m : Multiset B.Row) :
    (m.map B.markCharge).sum = ((B.marked m).map ticket).sum := by
  unfold markCharge marked roots
  rw [sum_pick,Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma outerPart (x : s.Input) (a : InputMark s) :
    ∑ p, (-ticket (s:=s) (p,x p)) a = -((markAll x).map ticket).sum a := by
  rw [markAll,Multiset.map_tab,Multiset.sum_tab,Finset.sum_apply]
  simp [Finset.sum_neg_distrib]
end Library

end SumProductProof.First

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

abbrev ColorPair := Socket (Dart P.Color)
abbrev Coord := InputMark s ⊕ (B.D ⊕ P.ColorPair)

def charge (r : P.Row) : P.Coord → ℤ := Sum.elim (B.markCharge (P.plain r))
    (Sum.elim (B.delta (P.plain r)) (portCharge P.wire r))

def outside (p : s.pid) (b : Bool) : P.Coord → ℤ := Sum.elim (-ticket (p,b)) 0

abbrev soup : Soup s where
  Row := P.Row
  Coord := P.Coord
  Key := Fin M
  charge := P.charge
  extCharge := P.outside
  threshold _ := false
  exp := B.power ∘ P.plain
  weight r := B.L.wt (P.plain r).2
  weight_bound _ := B.L.cheap _
  cap := capacity s
  key := P.key

set_option maxHeartbeats 4000000 in
lemma sum_input (m : Multiset P.Row) (a : InputMark s) :
    P.soup.charges m (.inl a) = ((B.marked (P.erase m)).map ticket).sum a := by
  rw [← B.sum_marks,erase,Multiset.map_map,Soup.charges,Pi.multiset_sum_apply,
    Pi.multiset_sum_apply,Multiset.map_map,Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma sum_delta (m : Multiset P.Row) (d : B.D) :
    P.soup.charges m (.inr (.inl d)) = B.aggregate (P.erase m) d := by
  rw [Library.aggregate,erase,Multiset.map_map,Soup.charges,Pi.multiset_sum_apply,
    Pi.multiset_sum_apply,Multiset.map_map,Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma sum_port (m : Multiset P.Row) (a : P.ColorPair) :
    P.soup.charges m (.inr (.inr a)) = (m.map (portCharge P.wire)).sum a := by
  rw [Soup.charges,Pi.multiset_sum_apply,Pi.multiset_sum_apply,Multiset.map_map,Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma exp_eq (m : Multiset P.Row) :
    P.soup.exponent m = B.exponent (P.erase m) := by
  rw [Library.exponent,erase,Multiset.map_map]
  rfl

set_option maxHeartbeats 4000000 in
lemma term_eq (m : Multiset P.Row) : P.soup.term m = B.term (P.erase m) := by
  rw [Soup.term,Library.term,P.exp_eq,Soup.weights,erase,Multiset.map_map]
  rfl

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof.First.LabelData

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : LabelData B M R K) 

abbrev Entries (B : Library s) := Bool ⊕ (B.D ⊕ (Port × Bool))

def unitSign (b : Bool) : ℤ := if b then 1 else -1

def whereTo (r : P.Row) : Entries B → P.Coord :=
  Sum.elim (fun b => .inl (b,B.identity (P.plain r)))
    (Sum.elim (fun d => .inr (.inl d)) (fun i => .inr (.inr
      (if i.2 then P.wire r i.1 else (P.wire r i.1).swap))))

def howMuch (r : P.Row) : Entries B → ℤ :=
  Sum.elim (fun b => if B.first (P.plain r).2 then unitSign b else 0)
    (Sum.elim (B.delta (P.plain r)) (fun i => unitSign i.2))

def outerPart (a : s.pid × Bool) (b : Bool) : P.Coord := .inl (b,a)

set_option maxHeartbeats 4000000 in
lemma outside_list (a : s.pid × Bool) :
    P.outside a.1 a.2 = ∑ b, postAt (P.outerPart a b) (-unitSign b) := by
  funext j
  rw [Fintype.sum_bool]
  cases j with
  | inl j =>
    simp [outside,ticket,pairCharge,outerPart,unitSign,postAt]
    split_ifs <;> norm_num
  | inr j =>
    simp [outside,outerPart,postAt]

set_option maxHeartbeats 4000000 in
lemma inside_list [Fintype B.D] (r : P.Row) :
    P.charge r = ∑ i, postAt (P.whereTo r i) (P.howMuch r i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sum_type,Fintype.sum_prod_type]
  funext j
  rcases j with j | (j | j)
  · by_cases e : B.first (P.plain r).2 <;>
      simp [charge,Library.markCharge,e,ticket,pairCharge,whereTo,howMuch,unitSign,
        Finset.sum_apply,postAt]
    split_ifs <;> rfl
  · simp [charge,whereTo,howMuch,Finset.sum_apply,postAt]
  · simp [charge,whereTo,howMuch,portCharge,pairCharge,unitSign,
      Finset.sum_apply,postAt]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> rfl

end SumProductProof.First.LabelData

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable (c : Codec α) (d : Codec β)

def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val a := Sum.elim (fun _ => a.isSome) (a.elim (fun _ => false) c.val)
  inj a b h := by
    have e : a.isSome = b.isSome := congrFun h (.inl ())
    cases a <;> cases b <;> try cases e
    · rfl
    exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))

def sum : Codec (α ⊕ β) := (c.option.prod d.option).restrict
  (fun a => (a.getLeft?,a.getRight?)) (by rintro (a|a) (b|b) <;> simp)

@[simp] lemma len_option : c.option.len = 1+c.len := by simp [len,option,Nat.card_sum]
@[simp] lemma len_sum : (c.sum d).len = (1+c.len)+(1+d.len) := by
  change (c.option.prod d.option).len = _
  rw [len_prod,len_option,len_option]

variable {c d} {x : σ → α} {z : σ → Option α}

set_option maxHeartbeats 4000000 in
lemma Easy.some (a : c.Easy w S k x) : c.option.Easy w S k (fun t => some (x t)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact a i
set_option maxHeartbeats 4000000 in
lemma Easy.of_some (a : c.option.Easy w S k (fun t => Option.some (x t))) :
    c.Easy w S k x := fun i => a (.inr i)
set_option maxHeartbeats 4000000 in
lemma Easy.isSome (a : c.option.Easy w S k z) :
    Bit w S k (fun t => (z t).isSome) := a (.inl ())
set_option maxHeartbeats 4000000 in
lemma Easy.get (a : c.option.Easy w S k z) (g : ∀ t, (z t).isSome) :
    c.Easy w S k (fun t => (z t).get (g t)) := of_some (a.congr (by simp))

set_option maxHeartbeats 4000000 in
lemma Fast.option (a : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by rw [len_option]; have := a.len_le; omega
  test := by
    let data (v : c.option.idx → Bool) (i : c.idx) := v (.inr i)
    have r : (word _).Easy w (coords c.option.idx) 0 data := fun _ => .coord _
    let bit := (Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())).test
    refine ((bit.ite (a.check_input data r) (r.eq_const (fun _ => false))).congr ?_).mono ?_
    · intro v
      constructor
      · intro h
        split at h
        · rename_i t
          obtain ⟨b,hb⟩ := h
          refine ⟨some b,funext ?_⟩
          rintro (_|j)
          · exact t.symm
          · exact congrFun hb j
        · rename_i t
          refine ⟨none,funext ?_⟩
          rintro (_|j)
          · exact (Bool.eq_false_iff.mpr t).symm
          · exact (congrFun h j).symm
      · rintro ⟨_|b,rfl⟩
        · exact rfl
        · exact ⟨b,rfl⟩
    · have h : (word c.idx).len ≤ k := a.len_le
      omega

set_option maxHeartbeats 4000000 in
lemma Fast.restrict (a : c.Fast w k) {g : β → α} {inj : Function.Injective g}
    (h : Test w c.src l (fun x => x ∈ Set.range g)) :
    (c.restrict g inj).Fast w (k+l+1) := by
  obtain ⟨p,t,e⟩ := h.extend_src
  refine ⟨a.len_le.trans (by omega),(a.test.and t).congr ?_⟩
  intro u
  constructor
  · rintro ⟨⟨v,rfl⟩,hv⟩
    obtain ⟨b,rfl⟩ := (e v).mp hv
    exact ⟨b,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨g b,rfl⟩,(e _).mpr ⟨b,rfl⟩⟩

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable {c : Codec α} {d : Codec β} {z : σ → α ⊕ β}

set_option maxHeartbeats 4000000 in
lemma Easy.inl {x : σ → α} (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun t => Sum.inl (x t)) :=
  h.some.prod (Easy.const (c:=d.option) none)
set_option maxHeartbeats 4000000 in
lemma Easy.inr {x : σ → β} (h : d.Easy w S k x) :
    (c.sum d).Easy w S k (fun t => Sum.inr (x t)) :=
  (Easy.const (c:=c.option) none).prod h.some

set_option maxHeartbeats 4000000 in
lemma Easy.getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun t => (z t).getLeft?) := (easy_restrict_iff.mp h).fst
set_option maxHeartbeats 4000000 in
lemma Easy.getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun t => (z t).getRight?) := (easy_restrict_iff.mp h).snd
set_option maxHeartbeats 4000000 in
lemma Easy.isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun t => (z t).isLeft) :=
  h.getLeft?.isSome.congr (fun t => by cases z t <;> rfl)
set_option maxHeartbeats 4000000 in
lemma Easy.isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun t => (z t).isRight) :=
  h.getRight?.isSome.congr (fun t => by cases z t <;> rfl)

set_option maxHeartbeats 4000000 in
lemma Fast.sum (a : c.Fast w k) (b : d.Fast w l) : (c.sum d).Fast w (3*(k+l)+5) := by
  have z := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((a.option.prod b.option).restrict (l:=1) ?_).mono (by omega)
  refine (z.fst.isSome.map₂ z.snd.isSome (· != ·)).test.congr ?_
  rintro ⟨_|x,_|y⟩
  · exact iff_of_false (by intro h; cases h) (by rintro ⟨_|_,e⟩ <;> cases e)
  · exact iff_of_true rfl ⟨Sum.inr y,rfl⟩
  · exact iff_of_true rfl ⟨Sum.inl x,rfl⟩
  · exact iff_of_false (by intro h; cases h) (by rintro ⟨_|_,e⟩ <;> cases e)

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Codec

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

variable (c : Codec α)

def pos := Finite.equivFin c.idx

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)),Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    have g : Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    refine c.inj (funext fun i => ?_)
    simpa only [testBit_ofBits_fin,Equiv.symm_apply_apply] using
      congrArg (fun n => Nat.testBit n (c.pos i)) g

abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

variable {c} {x y : σ → α}
set_option maxHeartbeats 4000000 in
lemma Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) :=
  easy_fin_iff.mpr ((NDigits.ofBits_iff (a:=fun (s : σ) i => c.val (x s) (c.pos.symm i))).mpr
    (fun i => h (c.pos.symm i)))

set_option maxHeartbeats 4000000 in
lemma Easy.order_le (a : c.Easy w S k x) (b : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun t => c.order.le (x t) (y t)) :=
  a.encNat.fin_val.le b.encNat.fin_val _ (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
set_option maxHeartbeats 4000000 in
lemma Easy.order_lt (a : c.Easy w S k x) (b : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun t => c.order.lt (x t) (y t)) :=
  a.encNat.fin_val.lt b.encNat.fin_val _ (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)

end SumProductProof.Codec

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

namespace Codec
def tiny (α : Type) [Finite α] : Codec α := (fin _).equiv (Finite.equivFin α)
set_option maxHeartbeats 4000000 in
lemma fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) := (fast_fin _).equiv _
@[simp] lemma len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
@[simp] lemma len_word (α : Type) [Finite α] : (word α).len = Nat.card α := rfl
set_option maxHeartbeats 4000000 in
lemma test_all_fin {n : ℕ} {P : Fin n → σ → Prop} (h : ∀ i, Test w S k (P i)) :
    Test w S (n*(k+1)) (fun t => ∀ i, P i t) := by
  simpa only [Nat.card_fin] using Test.all h
set_option maxHeartbeats 4000000 in
lemma fast_pi_fin {n : ℕ} {A : Fin n → Type} {c : ∀ i, Codec (A i)} (h : ∀ i, (c i).Fast w k) :
    (pi c).Fast w (n*(k+1)) := by simpa only [Nat.card_fin] using Fast.pi h
set_option maxHeartbeats 4000000 in
lemma fast_word_fin (n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (w:=w) (Fin n)
end Codec

variable [Finite I] {c : Codec I} {i : σ → I}
set_option maxHeartbeats 4000000 in
lemma Bit.lookup {a : I → σ → Bool} (e : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I*(c.len*(k+2)+l+2)) (fun t => a (i t) t) := by
  apply test_bit_iff.mp
  refine (Test.ex (fun j => (e.eq_const j).and (h j).test)).congr ?_
  intro t
  simp

set_option maxHeartbeats 4000000 in
lemma Test.lookup {a : I → σ → Prop} (e : c.Easy w S k i) (h : ∀ j, Test w S l (a j)) :
    Test w S (Nat.card I*(c.len*(k+2)+l+2)) (fun t => a (i t) t) :=
  Bit.lookup e (a:=fun j t => decide (a j t)) h

set_option maxHeartbeats 4000000 in
lemma Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (e : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I*(c.len*(k+2)+l+2)) (fun t => a (i t) t) :=
  fun u => Bit.lookup e (a:=fun j t => d.val (a j t) u) (fun j => h j u)

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

variable {σ α : Type} {S : Signals σ} {w k : ℕ} {c : Codec α} {x : σ → α}

set_option maxHeartbeats 4000000 in
lemma Codec.Easy.tableBit (u : c.Easy w S k x) (short : c.len ≤ w) (p : α → Bool) :
    Bit w S (c.len*k+1) (fun t => p (x t)) := by
  let read (a : α) (i : Fin c.len) := c.val a (c.pos.symm i)
  have inj : Function.Injective read := by
    intro a b e
    exact c.inj (funext fun j => by simpa [read] using congrFun e (c.pos j))
  let f := Function.extend read p (fun _ => false)
  have r := u.make.gateFin (short.trans (le_max_right _ _))
    (fun i t => read (x t) i) (fun i => ⟨c.pos.symm i,rfl⟩) f
  change Bit _ _ _ (fun t => f (read (x t))) at r
  simpa only [f,inj.extend_apply] using r

set_option maxHeartbeats 4000000 in
lemma Codec.Easy.tableTest (u : c.Easy w S k x) (short : c.len ≤ w) (p : α → Prop) :
    Test w S (c.len*k+1) (fun t => p (x t)) := u.tableBit short (fun a => decide (p a))

set_option maxHeartbeats 4000000 in
lemma Codec.Easy.renumber {n m : ℕ} {a : σ → Fin n} (u : (fin n).Easy w S k a)
    (h : n ≤ m) : (fin m).Easy w S k (fun t => Fin.castLE h (a t)) :=
  easy_fin_iff.mpr u.fin_val

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Graded

structure Budget where
  w : ℕ
  fuel : ℕ → ℕ
  big : ∀ n, 4096 ≤ fuel n
  span : ℕ → ℕ
  same : span 0 = fuel 0
  thin : ∀ n, span n ≤ fuel n
  step : ∀ n, 2*span n ≤ span (n+1)
  grow : ∀ n, 64*span n * (64*fuel n) < fuel (n+1)

structure Source (σ : Type) where
  b : Budget
  inputs : Signals σ

variable {σ α : Type}

structure Recognize (b : Budget) (n : ℕ) (c : Codec α) : Prop where
  fast : c.Fast b.w (b.fuel n)

structure Access (S : Source σ) (n : ℕ) (c : Codec α) (x : σ → α) : Prop where
  len : c.len ≤ S.b.span n
  easy : c.Easy S.b.w S.inputs (S.b.fuel n) x

structure Query (S : Source σ) (n : ℕ) (P : σ → Prop) : Prop where
  test : Test S.b.w S.inputs (S.b.fuel n) P

namespace Budget
variable (b : Budget)

def poly (w B : ℕ) (h : 4096 ≤ B) : Budget where
  w := w
  fuel n := B^(4^n)
  big n := h.trans (Nat.le_self_pow (by positivity) B)
  span n := B^(4^n)
  same := rfl
  thin _ := le_rfl
  step n := by
    let x := B^(4^n)
    have hx : 4096 ≤ x := h.trans (Nat.le_self_pow (by positivity) B)
    rw [pow_succ 4 n,pow_mul]
    exact (Nat.mul_le_mul_right x (show 2 ≤ x by omega)).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  grow n := by
    let x := B^(4^n)
    have hx : 4096 ≤ x := h.trans (Nat.le_self_pow (by positivity) B)
    have hi : 64*x < x^2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [pow_succ 4 n,pow_mul,show 4 = 2+2 by decide,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hi hi

set_option maxHeartbeats 4000000 in
lemma span_mono : Monotone b.span := monotone_nat_of_le_succ fun n => by
  have := b.step n
  omega
set_option maxHeartbeats 4000000 in
lemma floor (n) : b.fuel 0 ≤ b.span n := b.same ▸ b.span_mono (Nat.zero_le n)
set_option maxHeartbeats 4000000 in
lemma wide (n) : 4096 ≤ b.span n := (b.big 0).trans (b.floor n)
set_option maxHeartbeats 4000000 in
lemma jump (n : ℕ) : 4096 * b.fuel n ≤ b.fuel (n+1) := by
  have h : 64 ≤ 64*b.span n := Nat.le_mul_of_pos_right _ (by have := b.wide n; omega)
  have e := (Nat.mul_le_mul_right (64*b.fuel n) h).trans (b.grow n).le
  rw [← mul_assoc] at e
  exact e

set_option maxHeartbeats 4000000 in
lemma mono : Monotone b.fuel := monotone_nat_of_le_succ fun n => by
  have := b.jump n
  omega
set_option maxHeartbeats 4000000 in
lemma base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)

set_option maxHeartbeats 4000000 in
lemma cost {n x y} (hx : 4096 ≤ b.span n → x ≤ 64*b.span n)
    (hy : 4096 ≤ b.fuel n → y ≤ 64*b.fuel n) : x*y < b.fuel (n+1) :=
  (Nat.mul_le_mul (hx (b.wide n)) (hy (b.big n))).trans_lt (b.grow n)

set_option maxHeartbeats 4000000 in
lemma widths (n m) : b.span n + b.span m ≤ b.span (max n m + 1) := by
  have := b.span_mono (le_max_left n m)
  have := b.span_mono (le_max_right n m)
  have := b.step (max n m)
  omega

set_option maxHeartbeats 4000000 in
lemma add_two (n m) : b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m+1) := by
  have := b.mono (le_max_left n m)
  have := b.mono (le_max_right n m)
  have := b.big n
  have := b.jump (max n m)
  omega

set_option maxHeartbeats 4000000 in
lemma add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l)+1) := by
  have := b.mono (le_max_left n (max m l))
  have := b.mono (le_max_right n (max m l))
  have := b.mono (le_max_left m l)
  have := b.mono (le_max_right m l)
  have := b.big n
  have := b.jump (max n (max m l))
  omega
set_option maxHeartbeats 4000000 in
lemma repeats (n) {k} (hk : k ≤ b.fuel 0) : k*(b.fuel n+1) ≤ b.fuel (n+1) :=
  (b.cost (by have := b.floor n; omega) (by omega)).le
end Budget

end SumProductProof.Graded

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Graded

variable {σ α β I : Type} {b : Budget} {S : Source σ} {n m l k : ℕ}
variable {c : Codec α} {d : Codec β} {P Q : σ → Prop}

namespace Query
set_option maxHeartbeats 4000000 in
lemma const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩
set_option maxHeartbeats 4000000 in
lemma mono (h : Query S n P) (e : n ≤ m) : Query S m P := ⟨h.test.mono (S.b.mono e)⟩
set_option maxHeartbeats 4000000 in
lemma congr (h : Query S n P) (e : ∀ s, P s ↔ Q s) : Query S n Q := ⟨h.test.congr e⟩
set_option maxHeartbeats 4000000 in
lemma not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩

set_option maxHeartbeats 4000000 in
lemma and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩
set_option maxHeartbeats 4000000 in
lemma or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩
set_option maxHeartbeats 4000000 in
lemma imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp g.test).mono (S.b.add_two ..)⟩
set_option maxHeartbeats 4000000 in
lemma iff (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ↔ Q s) :=
  ⟨(h.test.iff g.test).mono (S.b.add_two ..)⟩
variable [Finite I] {f : I → σ → Prop}
set_option maxHeartbeats 4000000 in
lemma all (a : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (f i)) :
    Query S (n+1) (fun s => ∀ i, f i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats n a)⟩
set_option maxHeartbeats 4000000 in
lemma ex (a : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (f i)) :
    Query S (n+1) (fun s => ∃ i, f i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats n a)⟩
end Query

namespace Recognize
set_option maxHeartbeats 4000000 in
lemma mono (h : Recognize b n c) (e : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono e)⟩
set_option maxHeartbeats 4000000 in
lemma prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) := ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩
set_option maxHeartbeats 4000000 in
lemma array [Finite I] (h : Recognize b n c) (a : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats n a)⟩
end Recognize

end SumProductProof.Graded

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Graded

variable {σ α β I : Type} {b : Budget} {S : Source σ} {n m l k : ℕ}
variable {c : Codec α} {d : Codec β} {P Q : σ → Prop}

structure Amount (S : Source σ) (n : ℕ) (x : σ → ℕ) : Prop where
  bound : ∀ s, x s ≤ 2 ^ S.b.span n
  digits : NDigits S.b.w S.inputs (S.b.fuel n) x

set_option maxHeartbeats 4000000 in
lemma Recognize.fin (b : Budget) (k : ℕ) (e : k ≤ 2^b.fuel 0) : Recognize b 1 (Codec.fin k) := by
  have := (Nat.clog_le_iff_le_pow (by decide)).mpr e
  have := b.big 0
  have : 4096*b.fuel 0 ≤ b.fuel 1 := b.jump 0
  exact ⟨(Codec.fast_fin k).mono (by omega)⟩
set_option maxHeartbeats 4000000 in
lemma Access.val {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) := by
  have e := h.len
  rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at e
  exact ⟨fun s => (x s).isLt.le.trans e, h.easy.fin_val⟩

namespace Amount
variable {x y : σ → ℕ}
set_option maxHeartbeats 4000000 in
lemma mono (h : Amount S n x) (e : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.span_mono e)),
    h.digits.mono (S.b.mono e)⟩
set_option maxHeartbeats 4000000 in
lemma const (a : ℕ) (e : a ≤ 2^S.b.fuel 0) : Amount S 0 (fun _ => a) := ⟨fun _ => by rwa [S.b.same],.const a⟩
set_option maxHeartbeats 4000000 in
lemma tiny (a : ℕ) (e : a ≤ 4096 := by decide) : Amount S 0 (fun _ => a) :=
  const a ((e.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)
set_option maxHeartbeats 4000000 in
lemma ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (a : Amount S l y) :
    Amount S (max n (max m l)+1) (fun s => if P s then x s else y s) := by
  constructor
  · intro s
    split
    · exact (g.mono (by omega)).bound s
    · exact (a.mono (by omega)).bound s
  · exact ((Digits.ite h.test g.digits.cast a.digits.cast).mono
      (S.b.add_three ..)).congr (fun s => by by_cases e : P s <;> simp [e])

set_option maxHeartbeats 4000000 in
private lemma add_same (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s + y s) := by
  have bd (s) : x s + y s ≤ 2^(S.b.span n + 1) := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add (h.bound s) (g.bound s)
  have := S.b.wide n
  have := S.b.step n
  have := S.b.thin n
  exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (h.digits.add g.digits _ bd).mono (S.b.cost (by omega) (by omega)).le⟩

set_option maxHeartbeats 4000000 in
lemma add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) := add_same (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
set_option maxHeartbeats 4000000 in
private lemma mul_same (h : Amount S n x) (g : Amount S n y) :
    Amount S (n+1) (fun s => x s * y s) := by
  have bd (s) : x s * y s ≤ 2^(S.b.span n + S.b.span n) := by
    rw [pow_add]
    exact Nat.mul_le_mul (h.bound s) (g.bound s)
  have := S.b.wide n
  have := S.b.step n
  have := S.b.thin n
  exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (h.digits.mul g.digits _ bd).mono (S.b.cost (by omega) (by omega)).le⟩

set_option maxHeartbeats 4000000 in
lemma mul (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s * y s) :=
  mul_same (h.mono (le_max_left ..)) (g.mono (le_max_right ..))
set_option maxHeartbeats 4000000 in
lemma scale (h : Amount S n x) {k : ℕ} (e : k ≤ 2^S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) := mul_same ((const k e).mono (Nat.zero_le _)) h
set_option maxHeartbeats 4000000 in
lemma lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) := by
  have a := h.mono (le_max_left n m)
  have d := g.mono (le_max_right n m)
  exact ⟨(a.digits.lt d.digits _ a.bound d.bound).mono (S.b.cost (by omega) (by omega)).le⟩
set_option maxHeartbeats 4000000 in
lemma le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) := by
  have a := h.mono (le_max_left n m)
  have d := g.mono (le_max_right n m)
  exact ⟨(a.digits.le d.digits _ a.bound d.bound).mono (S.b.cost (by omega) (by omega))⟩
set_option maxHeartbeats 4000000 in
lemma eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 2) (fun s => x s = y s) := by
  have r := (h.le g).and (g.le h)
  rw [max_comm m n,max_self] at r
  exact r.congr fun _ => le_antisymm_iff.symm
end Amount

end SumProductProof.Graded

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Graded

variable {σ α β I : Type} {b : Budget} {S : Source σ} {n m l k : ℕ}
variable {c : Codec α} {d : Codec β} {P Q : σ → Prop}

namespace Access
variable {x y : σ → α}

set_option maxHeartbeats 4000000 in
lemma mono (h : Access S n c x) (e : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.span_mono e),h.easy.mono (S.b.mono e)⟩
set_option maxHeartbeats 4000000 in
lemma prod {u : σ → β} (h : Access S n c x) (g : Access S m d u) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s,u s)) := by
  have h' := S.b.add_two n m
  refine ⟨?_,(h.easy.mono (by omega)).prod (g.easy.mono (by omega))⟩
  rw [Codec.len_prod]
  exact (Nat.add_le_add h.len g.len).trans (S.b.widths n m)

set_option maxHeartbeats 4000000 in
lemma fst {p : σ → α × β} (h : Access S n (c.prod d) p) : Access S n c (fun s => (p s).1) :=
  ⟨le_trans (by rw [Codec.len_prod]; omega) h.len,h.easy.fst⟩
set_option maxHeartbeats 4000000 in
lemma snd {p : σ → α × β} (h : Access S n (c.prod d) p) : Access S n d (fun s => (p s).2) :=
  ⟨le_trans (by rw [Codec.len_prod]; omega) h.len,h.easy.snd⟩

set_option maxHeartbeats 4000000 in
lemma get [Finite I] {p : σ → I → α} (h : Access S n (Codec.pi fun _ : I => c) p) (i : I) :
    Access S n c (fun s => p s i) := by
  refine ⟨le_trans ?_ h.len,h.easy.apply i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i,j⟩) (fun _ _ e => congrArg (fun z => z.2) e)
set_option maxHeartbeats 4000000 in
lemma eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  have e := S.b.mono (le_max_left n m)
  have f := S.b.mono (le_max_right n m)
  have u := h.len.trans (S.b.span_mono (le_max_left n m))
  exact ⟨(h.easy.eq g.easy).mono (S.b.cost (by omega) (by omega)).le⟩
set_option maxHeartbeats 4000000 in
lemma eq_const (h : Access S n c x) (a : α) : Query S (n+1) (fun s => x s = a) := by
  have u := h.len
  exact ⟨(h.easy.eq_const a).mono (S.b.cost (by omega) (by omega)).le⟩
set_option maxHeartbeats 4000000 in
lemma ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (a : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.span_mono (by omega)),(Codec.Easy.ite h.test g.easy a.easy).mono (S.b.add_three ..)⟩

end Access

end SumProductProof.Graded

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Function

structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (name ∘ c) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true

structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (w v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (w : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (w v)) (v : V) :
    total (c v) = ∑ u, w u

instance instP52NameSchemefinite : (fun {α : Sort _} (_ : α) => α) (@NameScheme.finite) := @NameScheme.finite
instance instP52SumSchemefinite : (fun {α : Sort _} (_ : α) => α) (@SumScheme.finite) := @SumScheme.finite

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Separator.Block

open Function Finset
variable {M B : ℕ} {V A : Type} {G : Map V} {n p : V → Fin M}

def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2,fun t => if (e.nbr t).1.1 = e.self.1 then ((e.nbr t).1.2,(e.nbr t).2)
    else (e.self.2,t)⟩

set_option maxHeartbeats 4000000 in
lemma masked (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v,a v)) x) =
      (G.induce (p · = i)).env (fun v => a v.val) x := by
  refine Env.ext rfl ?_
  funext j
  simp only [mask,Map.env_self,Map.env_nbr,x.property]
  split
  next h => rw [G.induce_flip_of_pos _ (x,j) h]
  next h => rw [G.induce_flip_of_neg _ (x,j) h]

set_option maxHeartbeats 4000000 in
lemma fiberRoot (hn : Injective n) (hp : Led G n p) (i) (x : {v // p v = i}) :
    ∃! v : {v // p v = i}, decide (n v = p v) = true := by
  obtain ⟨w,hw,ew⟩ := hp.leader x
  have root : n w = i := ew.trans x.property
  simp only [decide_eq_true_eq,show ∀ v : {v // p v = i}, p v = i from Subtype.property]
  exact ⟨⟨w,hw.trans x.property⟩,root,fun _ e => Subtype.ext (hn (e.trans root.symm))⟩

variable (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a : V → S.alphabet) :=
  ∀ v, S.test (mask (G.env (fun v => (p v,a v)) v)) (decide (n v = p v)) (w v)

def Within (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (a : {v // p v = i} → S.alphabet) :=
  ∀ v, S.test ((G.induce (p · = i)).env a v) (decide (n v = p v)) (w v)

set_option maxHeartbeats 4000000 in
lemma checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, Within S G n p w i (fun v => a v.val) := by
  simp_rw [Within,← masked]
  exact ⟨fun h _ v => h v,fun h v => h (p v) ⟨v,rfl⟩⟩

end SumProductProof.Separator.Block

end
end
