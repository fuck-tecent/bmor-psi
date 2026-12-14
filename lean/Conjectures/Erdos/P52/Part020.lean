import Mathlib
import Conjectures.Erdos.P52.Part013
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part019

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof

variable {X Y K K' V : Type} [Finite X] [Finite Y]

set_option maxHeartbeats 4000000 in
lemma code_one (f : X → K) :
    ∃ a : K → ℕ, Set.InjOn a (Set.range f) ∧ ∀ x, a (f x) < Nat.card X := by
  let e := Finite.equivFin (Set.range f)
  let a (k) := if h : k ∈ Set.range f then (e ⟨k,h⟩).val else 0
  have key (k) (h : k ∈ Set.range f) : a k = (e ⟨k,h⟩).val := dite_eq_left h
  refine ⟨a,?_,?_⟩
  · intro k hk l hl eq
    rw [key _ hk,key _ hl] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  intro x
  rw [key _ (Set.mem_range_self x)]
  exact (Fin.isLt _).trans_le (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

set_option maxHeartbeats 4000000 in
lemma code_two (f : X → K) (g : Y → K) :
    ∃ a : K → ℕ, Set.InjOn a (Set.range f) ∧
      (∀ x, a (f x) < Nat.card X + Nat.card Y) ∧ (∀ y, a (g y) < Nat.card Y) := by
  obtain ⟨a,inj,ha⟩ := code_one f
  obtain ⟨u,i,hu⟩ := code_one g
  have bound (k) (e : k ∈ Set.range g) : u k < Nat.card Y := by
    obtain ⟨y,rfl⟩ := e
    exact hu y
  let enc k := if k ∈ Set.range g then u k else a k + Nat.card Y
  refine ⟨enc,?_,?_,fun y => by simp [enc,hu]⟩
  · intro v hv w hw
    unfold enc
    split_ifs with e d d
    · exact i e d
    · have := bound v e; omega
    · have := bound w d; omega
    · exact fun h => inj hv hw (Nat.add_right_cancel h)
  intro x
  unfold enc
  split
  next e => exact (bound _ e).trans_le (Nat.le_add_left ..)
  exact Nat.add_lt_add_right (ha x) _

def SameMatches (s : X → Port → Socket K) (t : X → Port → Socket K') :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma SameMatches.match_iff {s : X → Port → Socket K} {t : X → Port → Socket K'}
    (h : SameMatches s t) {G : Map V} {f : V → X} :
    G.Match (onPorts s f) ↔ G.Match (onPorts t f) :=
  ⟨fun g d => h.mp (g d), fun g d => h.mpr (g d)⟩

def Socket.ends (s : X → Port → Socket K) (z : X × Port × Bool) :=
  if z.2.2 then (s z.1 z.2.1).1 else (s z.1 z.2.1).2

set_option maxHeartbeats 4000000 in
lemma Socket.recode (s : X → Port → Socket K) (P : X → Prop) :
    ∃ t : X → Port → Socket ℕ, SameMatches s t ∧
      (∀ x i, max (t x i).1 (t x i).2 < Nat.card X * 16) ∧
      (∀ x, P x → ∀ i, max (t x i).1 (t x i).2 < Nat.card {x // P x} * 8) := by
  obtain ⟨a,h,b,c⟩ := code_two (ends s) (fun z : Subtype P × Port × Bool => ends s (z.1,z.2))
  simp only [Port,Nat.card_prod,Nat.card_fin,show Nat.card Bool = 2 by simp] at b c
  refine ⟨fun x i => (a (s x i).1,a (s x i).2),?_,?_,?_⟩
  · intro x i y j
    constructor
    · intro e; dsimp only; rw [e]; rfl
    exact fun e => Prod.ext
      (h ⟨(x,i,true),rfl⟩ ⟨(y,j,false),rfl⟩ (congrArg Prod.fst e))
      (h ⟨(x,i,false),rfl⟩ ⟨(y,j,true),rfl⟩ (congrArg Prod.snd e))
  · intro x i
    have : Nat.card (Subtype P) ≤ Nat.card X :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    exact (max_lt (b (x,i,true)) (b (x,i,false))).trans_le (by omega)
  exact fun x hx i => max_lt (c (⟨x,hx⟩,i,true)) (c (⟨x,hx⟩,i,false))

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

def overhead (K e n Z d : ℕ) :=
  let p := (n+1)*(2*((K+1)*(2*Z+1)^d))
  let l := p*((n+n+2)^1000*(n+2)^e)
  (l*(l*4)^4+2)^K

set_option maxHeartbeats 4000000 in
lemma overhead_mono {e n' Z' d d' : ℕ}
    (i : n ≤ n') (j : Z ≤ Z') (k : d ≤ d') : overhead K e n Z d ≤ overhead K e n' Z' d' := by
  unfold overhead
  dsimp only
  gcongr <;> omega

variable [NeZero b] {U : Kit b D}
structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send : ∀ r i, max (send r i).1 (send r i).2 < 2^((K+1)*(2*w))
  max_clean : ∀ r, U.heat r = 0 → ∀ i, max (send r i).1 (send r i).2 < 2^(2*w)

namespace Reset
variable (p : Reset U rate K w Z n)
abbrev Profile (b : ℕ) (D : Type) (K Z : ℕ) :=
  Option (Fin b) × Bool × Fin (K+1) × (D → (Finset.Icc (-(Z:ℤ)) (Z:ℤ)))

def profile (s : U.R) : Profile b D K Z :=
  (U.terminal s,U.bit s,⟨_,Nat.lt_succ_of_le (p.well.heat s)⟩,
    fun d => ⟨_,Finset.mem_Icc.mpr (abs_le.mp (p.well.charge s d))⟩)

abbrev Label := Profile b D K Z × p.cert.alphabet × p.sep.alphabet
def test (e : Env p.Label) : Prop :=
  p.cert.test (e.map fun y => (y.1.1,y.2.1)) ∧
  p.sep.test (e.map fun y => (p.cert.name y.2.1,y.2.2))
abbrev Tile := {e // p.test e}
abbrev data (r : p.Tile) := r.1.self.1
def terminal (r : p.Tile) := (p.data r).1
def name (r : p.Tile) := p.cert.name r.1.self.2.1
def part (r : p.Tile) := p.sep.key r.1.self.2.2
abbrev sock (r : p.Tile) := r.1.sock

def rule (r : p.Tile) : LocalRule where
  state := {s : U.R // p.profile s = p.data r}
  msg s := p.send s.1
  wt s := U.wt s.1
end Reset

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)

structure Plan (e : ℕ) : Prop where
  shrink : p.a = 2^(m+20000)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels : overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch : ∀ w, s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1)*width t s s.T+3 ≤ s.B (t+22)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

namespace Plan
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

set_option maxHeartbeats 4000000 in
lemma quota_drop {r : ℕ} (hr : r < s.T) : p.quota z s (r+1) < p.quota z s r := by
  rw [quota_step p z s hr]
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  exact lt_mul_of_one_lt_left (p.quota_pos z s _) ha

set_option maxHeartbeats 4000000 in
lemma quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota,Nat.sub_zero,π.shrink,← pow_mul,← s.B_eq,mul_left_comm,← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by omega))

set_option maxHeartbeats 4000000 in
lemma terminals_le_quota (r) : 4*p.a*p.K*terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))
set_option maxHeartbeats 4000000 in
lemma basic_width (r) : 12*p.K ≤ width t s r := π.basic.trans (start_width t s r)
set_option maxHeartbeats 4000000 in
lemma buffer_le_cap {r} (h : r ≤ s.T) : p.buffer (width t s r) ≤ p.cap t s r := by
  have a : s.B (t+50) ≤ p.cap t s r := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  apply le_trans _ (π.buffer.trans a)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ h

set_option maxHeartbeats 4000000 in
lemma labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width t s r)))

set_option maxHeartbeats 4000000 in
lemma depth_ok {r} (h : r ≤ s.T) : p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  apply le_trans _ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ h
  · exact p.quota_anti _ _ (Nat.zero_le r)
end Plan

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V W : Type} {G : Map V} {l : List (Dart V)}

set_option maxHeartbeats 4000000 in
theorem totalArea_comp [Finite V] [Finite W] (e : V ≃ W) (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [totalArea_eq,totalArea_eq]
  exact e.sum_comp (vertexArea u)

set_option maxHeartbeats 4000000 in
theorem flow_rename_iff {B : Type} [AddCommGroup B] (e : V ≃ W) (u : Dart W → B) :
    (G.rename e).Flow (l.map (onDart e)) u ↔ G.Flow l (u ∘ onDart e) := by
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl _)
  have k (d : Dart V) : (G.rename e).flip (f d) = f (G.flip d) := G.rename_flip_apply e d
  change (G.rename e).Flow (l.map f) u ↔ G.Flow l (u ∘ f)
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v),fun d hd => ?_⟩
    rw [Function.comp_apply,← k]
    exact h.neg _ (by simpa using hd)
  intro h
  constructor
  · intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    exact h.sum v
  intro d hd
  obtain ⟨x,rfl⟩ := f.surjective d
  rw [k]
  exact h.neg x (fun a => hd (List.mem_map_of_mem a))

set_option maxHeartbeats 4000000 in
theorem Disk.rename [Finite V] [Finite W] (h : G.Disk l) (e : V ≃ W) :
    (G.rename e).Disk (l.map (onDart e)) := by
  intro u k
  rw [List.map_map,← totalArea_comp e u]
  exact h _ ((flow_rename_iff e u).mp k)

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {V W : Type} {G : Map V} {b k : ℕ} {terminal : V → Option (Fin b)}

variable [Finite V] [Finite W] {l : List (Dart V)}

set_option maxHeartbeats 4000000 in
lemma OpenLift.rename (h : G.OpenLift l) (e : V ≃ W) :
    (G.rename e).OpenLift (l.map (onDart e)) := by
  intro x hx hs
  obtain ⟨u,hu,eq,area⟩ := h x (by simpa using hx) hs
  let v := u ∘ onDart e.symm
  have cancel : v ∘ onDart e = u := by funext d; simp [v,onDart]
  refine ⟨v,?_,?_,(totalArea_comp e.symm u).trans area⟩
  · rwa [flow_rename_iff,cancel]
  rwa [List.map_map,cancel]

set_option maxHeartbeats 4000000 in
lemma Panel.rename (h : G.Panel terminal) (e : V ≃ W) :
    (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e,?_,?_,?_⟩
  · intro i
    refine ⟨e (h.root i),by simp [h.terminal_root],?_⟩
    intro w hw
    exact (e.apply_symm_apply w).symm.trans (congrArg e (h.eq_root (v:=e.symm w) hw))
  · intro w hw
    have a := h.stub (e.symm w) hw
    simp [rename_flip,onDart,a]
  intro r hr
  have t := (h.disk_of (e.symm ∘ r) hr).rename e
  simpa [List.map_ofFn,comp_def,onDart] using t

end SumProductProof.Map

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Function
variable {K X V W I : Type} {b : ℕ}

set_option maxHeartbeats 4000000 in
lemma Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (h : G.Match (onPorts sock f)) (a : H.Match (onPorts sock g))
    (e : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (inj : Injective (onPorts sock f)) (p : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨q,hq⟩ := Multiset.tab_eq_iff.mp e.symm
  have eq : g = f ∘ q := funext hq
  subst g
  have i : Injective (onPorts sock f ∘ onDart q) := inj.comp (q.prodCongr (Equiv.refl Port)).injective
  have he := a.unique (h.rename q.symm) i
  exact ⟨i,he.symm ▸ p.rename q.symm⟩

set_option maxHeartbeats 4000000 in
lemma sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {i : Port}
    (h : ∀ y j, sock y j = sock x i → y = x ∧ j = i) :
    (sockets sock m).count (sock x i) = m.count x := by
  obtain ⟨J,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab,Multiset.count_tab,Multiset.count_tab]
  let g (d : {d // onPorts sock f d = sock x i}) : {a // f a = x} := ⟨d.1.1,(h _ _ d.2).1⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro d e a
    exact Subtype.ext (Prod.ext (congrArg Subtype.val a) ((h _ _ d.2).2.trans (h _ _ e.2).2.symm))
  rintro ⟨v,hv⟩
  exact ⟨⟨(v,i),by simp [onPorts,hv]⟩,rfl⟩

set_option maxHeartbeats 4000000 in
lemma Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K} {m : Multiset X}
    (h : Bal sock m) {x y : X} {i j : Port}
    (a : ∀ z p, sock z p = sock x i → z = x ∧ p = i)
    (g : ∀ z p, sock z p = sock y j → z = y ∧ p = j)
    (e : sock y j = (sock x i).swap) : m.count x = m.count y := by
  rw [← sockets_count m a,← sockets_count m g,e,inBal_count.mp h]

def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1,t.1),(s.2,t.2))
set_option maxHeartbeats 4000000 in
lemma Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp only [pair,Prod.swap,Prod.ext_iff]
  tauto

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Init

open Function
variable {b n w u K Z : ℕ} (S : Slab b)

def socket (v : S.V) (i : Port) : Socket (Dart S.V) := ((v,i),S.G.flip (v,i))
set_option maxHeartbeats 4000000 in
lemma socket_match : S.G.Match (onPorts (socket S) id) := by intro d; simp [socket,onPorts]
set_option maxHeartbeats 4000000 in
lemma socket_inj : Injective (onPorts (socket S) id) := fun _ _ e => congrArg Prod.fst e

set_option maxHeartbeats 4000000 in
lemma uniform [DecidableEq S.V] {m : Multiset S.V} (h : Bal (socket S) m) (v w : S.V) :
    m.count v = m.count w := by
  have unique {a : S.V} {p : Port} (b q) (e : socket S b q = socket S a p) :
      b = a ∧ q = p := Prod.mk.inj (congrArg Prod.fst e)
  exact (S.panel.preconn v w).const (m.count ·)
    fun d => h.count_eq unique unique (socket_match S d)

set_option maxHeartbeats 4000000 in
lemma canonical (r : Fin b) {m : Multiset S.V} (ne : m ≠ 0) (h : Bal (socket S) m)
    (hr : (m.map S.terminal).count (some r) ≤ 1) : m = Multiset.tab id := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero ne
  let v := S.panel.root r
  have e : S.terminal v = some r := S.panel.terminal_root r
  have upper : m.count v ≤ 1 := by
    rw [Multiset.count_map] at hr
    simpa [Multiset.count_filter,e] using (Multiset.count_le_card v _).trans hr
  apply Multiset.ext.mpr
  intro u
  have force : m.count u = 1 := le_antisymm
    ((uniform S h u v).le.trans upper) ((Multiset.count_pos.mpr ha).trans_eq (uniform S h a u))
  rw [force,Multiset.count_tab]
  simp

abbrev R := (v : S.V) × (S.rule v).state
def sock (r : R S) (i : Port) := Socket.pair (socket S r.1 i) ((S.rule r.1).msg r.2 i)

set_option maxHeartbeats 4000000 in
lemma canonical_of {V : Type} [Finite V] (ne : Nonempty V) (r : Fin b) {G : Map V} {f : V → R S}
    (h : G.Match (onPorts (sock S) f))
    (hr : ((Multiset.tab f).map (fun a => S.terminal a.1)).count (some r) ≤ 1) :
    (Multiset.tab f).map Sigma.fst = Multiset.tab id := by
  rw [Multiset.map_tab]
  apply canonical S r
  · rw [Ne,← Multiset.card_eq_zero,Multiset.card_tab]
    exact Nat.card_pos.ne'
  · exact bal_tab.mpr ⟨G,fun d => (Socket.pair_swap.mp (h d)).1⟩
  · simpa using hr

variable (hb : 0 < b) (hs : S.Small n u)
def kit : Kit b Unit where
  R := R S
  terminal r := S.terminal r.1
  bit r := S.bit r.1 r.2
  K := Dart S.V × ℕ
  sock := sock S
  pos := hb
  charge _ := 0
  heat _ := 0
  wt r := (S.rule r.1).wt r.2
  cheap r := (hs.small r.1).wt r.2
  sound {V} _ ne G f h hr := by
    have perm := canonical_of S ne ⟨0,hb⟩ h hr
    rw [Multiset.map_tab] at perm
    have a : G.Match (onPorts (socket S) fun v => (f v).1) :=
      fun d => (Socket.pair_swap.mp (h d)).1
    obtain ⟨i,p⟩ := (socket_match S).transfer a perm.symm (terminal:=S.terminal) (socket_inj S) S.panel
    exact ⟨fun _ _ z => i (congrArg (fun q : Socket (Dart S.V × ℕ) => (q.1.1,q.2.1)) z),p⟩

end SumProductProof.Grammar.Init

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Init

open Function
variable {b n w u K Z : ℕ} (S : Slab b)
variable (hb : 0 < b) (hs : S.Small n u)

set_option maxHeartbeats 4000000 in
lemma rows_map {x} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  rcases c with ⟨m,h⟩
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,g⟩ := h.exists_match rfl
  exact canonical_of S (h.nonempty rfl) ⟨0,hb⟩ g h.roots.le

abbrev Assignment := (v : S.V) → (S.rule v).state
abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
def Good (x : Fin b → Bool) (a : Assignment S) :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i

set_option maxHeartbeats 4000000 in
lemma good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,h d⟩⟩,
      Knit.roots_eq_of_panel (G:=S.G) S.panel,Knit.exposes_tab.mpr e⟩
  intro h
  obtain ⟨G,hg⟩ := h.exists_match rfl
  have g : G.Match (onPorts (socket S) id) := fun d => (Socket.pair_swap.mp (hg d)).1
  have eq := g.unique (socket_match S) (socket_inj S)
  subst G
  exact ⟨fun d => (Socket.pair_swap.mp (hg d)).2,Knit.exposes_tab.mp h.exposes⟩

set_option maxHeartbeats 4000000 in
lemma states_of_rows {m : Multiset (R S)} (e : m.map Sigma.fst = Multiset.tab id) :
    ∃ a, Multiset.tab (tile S a) = m := by
  obtain ⟨f,hf,proj⟩ := Multiset.exists_tab_of_map_eq e
  have lift (v) : ∃ z, (⟨v,z⟩ : R S) = f v := by
    have h : (f v).1 = v := proj v
    generalize f v = a at h ⊢
    rcases a with ⟨j,u⟩
    change j = v at h
    subst j
    exact ⟨u,rfl⟩
  choose a ha using lift
  exact ⟨a, (congrArg Multiset.tab (funext ha)).trans hf⟩

def equiv (x : Fin b → Bool) : {a // Good S x a} ≃ (kit S hb hs).Cfg x := by
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x := ⟨_,(good_iff S hb hs ..).mp a.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    have g : tile S a = tile S b := Multiset.tab_ext injective_id (p:=Sigma.fst)
      (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows e)
    exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun g v)).2)
  intro c
  obtain ⟨a,h⟩ := states_of_rows S (rows_map S hb hs c)
  have valid : (kit S hb hs).Valid x (Multiset.tab (tile S a)) := h.symm ▸ c.valid
  exact ⟨⟨a,(good_iff S hb hs ..).mpr valid⟩,Knit.Cfg.ext h⟩

end SumProductProof.Grammar.Init

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

set_option maxHeartbeats 4000000 in
lemma card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (a : Nat.card X ≤ m) (g : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m*n := by
  let _ := Fintype.ofFinite X
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)).trans
    (by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n a)

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {L : ∀ i, Knit (b i) D}

def volume (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) := ∑ i, (L i).mass q (c i).rows
def bill (c : ∀ i, (L i).Cfg (x i)) := ∑ i, (L i).cost (c i).rows

set_option maxHeartbeats 4000000 in
lemma size_le_volume {q : ℕ} (hq : 0 < q) (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c := Finset.sum_le_sum fun i _ =>
  Knit.card_le_mass (L:=L i) hq _

def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D) (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))

set_option maxHeartbeats 4000000 in
lemma card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => show 1 ≤ b i from hb i

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Init

open Function
variable {b n w u K Z : ℕ} (S : Slab b)
variable (hb : 0 < b) (hs : S.Small n u)

set_option maxHeartbeats 4000000 in
lemma value (x : Fin b → Bool) :
    S.value x = ∑ c : (kit S hb hs).Cfg x, (kit S hb hs).weight c.rows := by
  let _ := Fintype.ofFinite S.V
  let _ := Fintype.ofFinite (Assignment S)
  rw [Slab.value,finsum_eq_sum_of_fintype]
  trans ∑ a : Assignment S, if Good S x a then ∏ᶠ v, (S.rule v).wt (a v) else 0
  · exact Finset.sum_congr rfl fun _ _ => by congr!
  rw [← Finset.sum_filter, Finset.sum_subtype (p:=Good S x) _ (by simp)]
  refine Fintype.sum_equiv (equiv S hb hs x) _ _ (fun a => ?_)
  change _ = (kit S hb hs).weight (Multiset.tab (tile S a.val))
  erw [Kit.weight,Multiset.map_tab,Multiset.prod_tab,finprod_eq_prod_of_fintype]
  rfl

set_option maxHeartbeats 4000000 in
lemma size {x} (c : (kit S hb hs).Cfg x) : c.rows.card ≤ n := by
  erw [← Multiset.card_map Sigma.fst,rows_map S hb hs,Multiset.card_tab]
  exact hs.size
set_option maxHeartbeats 4000000 in
lemma mass {x} (q : ℕ) (c : (kit S hb hs).Cfg x) :
    (kit S hb hs).mass q c.rows ≤ n := by
  apply le_trans _ (size S hb hs c)
  simp [Knit.mass,kit]
set_option maxHeartbeats 4000000 in
lemma cost (m : Multiset (kit S hb hs).R) : (kit S hb hs).cost m = 0 := by
  change Multiset (R S) at m
  simp only [Knit.cost,kit]
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a m ih => rw [Multiset.map_cons,Multiset.sum_cons,zero_add,ih]

set_option maxHeartbeats 4000000 in
lemma well (h : n * 2^u ≤ 2^w) : Well (kit S hb hs) K w Z n where
  size := size S hb hs
  heat _ := Nat.zero_le _
  charge _ _ := by change |(0 : ℤ)| ≤ _; simp
  records j := by
    have a : Nat.card (R S) ≤ n*2^u := card_semidirect hs.size (fun v => (hs.small v).card)
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (a.trans
      (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left w (by omega)))))

def gate : CostGate Unit := ⟨fun _ => 1,fun _ => 0,()⟩

end SumProductProof.Grammar.Init

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

namespace Init
variable {u n : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)

set_option maxHeartbeats 4000000 in
lemma bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      (2:ℝ)^j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  have accept : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue,cost,Finset.sum_const_zero,accept,↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum,Int.cast_sum,Finset.mul_sum]
  simp [CostGate.exponent]

set_option maxHeartbeats 4000000 in
lemma budgeted (h : (∑ i, b i)*n ≤ N) (noLower : ∀ d, P d) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  refine fun c _ => ⟨le_trans ?_ h,noLower _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))
end Init

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Knit

variable {b : ℕ} {D : Type}
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal : ∀ r, L.terminal (forget r) = U.terminal r
  bit : ∀ r, L.bit (forget r) = U.bit r
  charge : ∀ r, L.charge (forget r) = U.charge r
  heat : ∀ r, L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port} (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj
variable {U L : Knit b D} (p : U.Proj L) {V : Type} {x : Fin b → Bool}
set_option maxHeartbeats 4000000 in
lemma matches_of {G : Map V} {f : V → U.R} (h : G.Match (onPorts U.sock f)) :
    G.Match (onPorts L.sock (fun v => p.forget (f v))) := fun d => p.compatible (h d)
set_option maxHeartbeats 4000000 in
lemma bal_of {m : Multiset U.R} (h : Bal U.sock m) : Bal L.sock (m.map p.forget) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hG⟩ := bal_tab.mp h
  rw [Multiset.map_tab]
  exact bal_tab.mpr ⟨G,p.matches_of hG⟩

@[simp] lemma cost_map (m : Multiset U.R) : L.cost (m.map p.forget) = U.cost m := by
  simp [cost,p.charge]
@[simp] lemma mass_map (q) (m : Multiset U.R) : L.mass q (m.map p.forget) = U.mass q m := by
  simp [mass,p.heat]
@[simp] lemma roots_map (m : Multiset U.R) : L.roots (m.map p.forget) = U.roots m := by
  simp [roots,p.terminal]
@[simp] lemma exposes_map (m : Multiset U.R) : L.Exposes x (m.map p.forget) ↔ U.Exposes x m := by
  simp [Exposes,p.terminal,p.bit]

set_option maxHeartbeats 4000000 in
lemma valid_iff {m : Multiset U.R} :
    U.Valid x m ↔ Bal U.sock m ∧ L.Valid x (m.map p.forget) :=
  ⟨fun h => ⟨h.bal,p.bal_of h.bal,(p.roots_map _).trans h.roots,(p.exposes_map _).mpr h.exposes⟩,
    fun ⟨g,h⟩ => ⟨g,(p.roots_map _).symm.trans h.roots,(p.exposes_map _).mp h.exposes⟩⟩
def cfg (u : U.Cfg x) : L.Cfg x := ⟨_,(p.valid_iff.mp u.valid).2⟩
@[simp] lemma rows_cfg (u : U.Cfg x) : (p.cfg u).rows = u.rows.map p.forget := rfl
end Proj

end SumProductProof.Knit

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Knit.Proj

variable {b : ℕ} {D V : Type} {U L : Knit b D} (p : U.Proj L) {x : Fin b → Bool}

variable [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
  {G : Map V} (hm : G.Match (onPorts L.sock f))
include hm hf

set_option maxHeartbeats 4000000 in
lemma matched_iff (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
    U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
  rw [p.valid_iff,Multiset.map_tab,funext hg,hf,and_iff_left c.valid,bal_tab]
  refine ⟨?_,fun h => ⟨G,h⟩⟩
  rintro ⟨H,h⟩
  have a := p.matches_of h
  rw [funext hg] at a
  rwa [hm.unique a (c.valid.sock_inj hf)]

set_option maxHeartbeats 4000000 in
lemma equiv_fiber :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
        {u : U.Cfg x // p.cfg u = c}, ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  let F := {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)}
  let A (g : F) : U.Cfg x := ⟨_,(p.matched_iff c hf hm g.val g.2.1).mpr g.2.2⟩
  have proj (g : F) : p.cfg (A g) = c := by
    apply Cfg.ext
    change (Multiset.tab g.val).map p.forget = _
    rw [Multiset.map_tab,funext g.2.1,hf]
  let lift (g : F) : {u : U.Cfg x // p.cfg u = c} := ⟨A g,proj g⟩
  have inj : Function.Injective lift := by
    intro g k h
    exact Subtype.ext (Multiset.tab_ext (c.valid.inj hf) g.2.1 k.2.1
      (congrArg (fun u => (Subtype.val u).rows) h))
  have onto : Function.Surjective lift := by
    rintro ⟨u,hu⟩
    have ep : u.rows.map p.forget = Multiset.tab f := (congrArg Cfg.rows hu).trans hf.symm
    obtain ⟨g,eq,pg⟩ := Multiset.exists_tab_of_map_eq ep
    have v : U.Valid x (Multiset.tab g) := eq.symm ▸ u.valid
    exact ⟨⟨g,pg,(p.matched_iff c hf hm _ pg).mp v⟩,Subtype.ext (Cfg.ext eq)⟩
  exact ⟨Equiv.ofBijective lift ⟨inj,onto⟩,fun _ => rfl⟩

end SumProductProof.Knit.Proj

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Function
variable {b : ℕ} {D : Type}

set_option maxHeartbeats 4000000 in
lemma Knit.Proj.bijective_cfg {U L : Knit b D} (p : U.Proj L) {x : Fin b → Bool}
    (h : ∀ (V : Type) [Finite V] (G : Map V) (f : V → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Bijective (p.cfg (x:=x)) := by
  have single (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨V,_,f,hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    have valid : L.Valid x (Multiset.tab f) := hf.symm ▸ c.valid
    obtain ⟨g,hg,uniq⟩ := h V G f valid hm
    let z := e ⟨g,hg⟩
    refine ⟨z.val,z.property,?_⟩
    intro y hy
    have eq : e.symm ⟨y,hy⟩ = ⟨g,hg⟩ := Subtype.ext (uniq _ (e.symm ⟨y,hy⟩).2)
    exact congrArg Subtype.val ((e.apply_symm_apply ⟨y,hy⟩).symm.trans (congrArg e eq))
  exact ⟨fun _ _ h => (single _).unique h rfl,fun c => (single c).exists⟩

structure Kit.Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt : ∀ r, L.wt (forget r) = U.wt r
  bijective : ∀ x, Bijective (toProj.cfg (x:=x))

@[simp] lemma Kit.Refines.weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by simp [Kit.weight,p.wt]

section Bundle
variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

set_option maxHeartbeats 4000000 in
lemma Kit.Refines.value {U L : ∀ i, Kit (b i) D} (p : ∀ i, (U i).Refines (L i))
    (C : CostGate D) (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  unfold bundleValue
  apply Fintype.sum_equiv (Equiv.piCongrRight fun i => Equiv.ofBijective _ ((p i).bijective (x i)))
  intro c
  simp
namespace Grammar
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
set_option maxHeartbeats 4000000 in
lemma volume_proj (q : ℕ) (u : ∀ i, (U i).Cfg (x i)) :
    volume q (fun i => (p i).cfg (u i)) = volume q u := by simp [volume]
set_option maxHeartbeats 4000000 in
lemma bill_proj (u : ∀ i, (U i).Cfg (x i)) :
    bill (fun i => (p i).cfg (u i)) = bill u := by simp [bill]
set_option maxHeartbeats 4000000 in
lemma Budgeted.of_proj {U L : ∀ i, Kit (b i) D} (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) : Budgeted U G x j q N P := by
  intro u
  rw [← volume_proj p,← bill_proj p]
  exact h _
end Grammar
end Bundle

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Kit

variable {b : ℕ} {D : Type} (U : Kit b D)

def trim : Kit b D where
  toKnit := { U.toKnit with
    K := Set.range (Socket.ends U.sock)
    sock := fun r i => (⟨_,(r,i,true),rfl⟩,⟨_,(r,i,false),rfl⟩)
    sound := by
      intro V _ ne G f h a
      let un (p : Socket (Set.range (Socket.ends U.sock))) : Socket U.K := (p.1.val,p.2.val)
      obtain ⟨inj,p⟩ := U.sound ne G f (fun d => congrArg un (h d)) a
      exact ⟨fun _ _ e => inj (congrArg un e),p⟩ }
  wt := U.wt
  cheap := U.cheap

instance : Finite U.trim.K := Set.finite_range (Socket.ends U.sock)
set_option maxHeartbeats 4000000 in
lemma card_trim_key : Nat.card U.trim.K ≤ Nat.card U.R * 8 := by
  have := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f:=Socket.ends U.sock))
  change Nat.card (Set.range (Socket.ends U.sock)) ≤ _
  simpa [Nat.card_prod,Port] using this

set_option maxHeartbeats 4000000 in
lemma same_trim : SameMatches U.sock U.trim.sock := by
  intro r i s j
  simp [trim,Socket.ends,Prod.ext_iff,Subtype.ext_iff]

def untrim : U.trim.toKnit.Proj U.toKnit where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := U.same_trim.mpr

def trimRefines : U.trim.Refines U where
  toProj := U.untrim
  wt _ := rfl
  bijective _ := U.untrim.bijective_cfg fun _ _ _ f _ hm =>
    ⟨f,⟨fun _ => rfl,(SameMatches.match_iff U.same_trim).mp hm⟩,fun _ p => funext p.1⟩

end SumProductProof.Kit

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge : ∀ r d, |L.charge r d| ≤ 2^height

structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope : ∀ d, |costGate.slope d| ≤ 1
  limit : ∀ d, |costGate.limit d| ≤ s.D
  kit : ∀ a, Kit (b a) D
  tiny : ∀ a, Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ s.N*s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (s.N*s.B z*s.B 1)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A) (h : ∑ i, b (a i) ≤ s.N*s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
    let cost := ∑ i, (kit (a i)).cost (c i).rows
    costGate.Accept j cost →
      (∑ i, (c i).rows.card ≤ s.N*s.B z*s.B 1) ∧
      -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
instance instP52Compressionfinite : (fun {α : Sort _} (_ : α) => α) (@Compression.finite) := @Compression.finite

structure Compression.Sharp {s : Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)}
    (u : Compression s z t S) (c : ℕ) : Prop where
  fields : Nat.card u.D ≤ 1+4*s.T
  records : ∀ a, Nat.card (u.kit a).R ≤ 2^(s.B (t+22))
  keys : ∀ a, Nat.card (u.kit a).K ≤ 2^(s.B (t+22))
  levels : ∀ a r, (u.kit a).heat r ≤ c
  charge : ∀ a r d, |(u.kit a).charge r d| ≤ s.B c

variable {b K w Z n : ℕ} {D : Type} {U : Kit b D}

set_option maxHeartbeats 4000000 in
lemma Well.trim_counts (h : Well U K w Z n) {B : ℕ} (a : (K+1)*w+3 ≤ B) :
    Nat.card U.trim.R ≤ 2^B ∧ Nat.card U.trim.K ≤ 2^B := by
  refine ⟨h.card.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  refine U.card_trim_key.trans ((Nat.mul_le_mul_right 8 h.card).trans ?_)
  rw [show 8 = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) a

set_option maxHeartbeats 4000000 in
lemma Well.tiny_trim (h : Well U K w Z n) {B l : ℕ} (a : (K+1)*w+3 ≤ B) (c : Z ≤ 2^l) :
    Tiny U.trim B l :=
  ⟨(h.trim_counts a).1,inferInstance,(h.trim_counts a).2,
    fun r d => (h.charge r d).trans (by exact_mod_cast c)⟩

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {D : Type}

structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope : ∀ i, |G.slope i| ≤ 1
  limit : ∀ i, |G.limit i| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

set_option maxHeartbeats 4000000 in
lemma GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (a : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent,add_comm]
  simpa [h.top,h.zero] using a G.τ

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance : Fintype Field4 :=
  ⟨{.vol,.neg,.low,.exponent},by intro a; cases a <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4
set_option maxHeartbeats 4000000 in
lemma extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Field4)]
  exact congrArg (Nat.card D + ·) (show Fintype.card Field4 = 4 by decide)

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

set_option maxHeartbeats 4000000 in
lemma forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔ (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun _ => h _,h _,h _,h _,h _⟩,?_⟩
  rintro ⟨f,a,g,b,h⟩ (d|r)
  · exact f d
  cases r <;> assumption

set_option maxHeartbeats 4000000 in
lemma four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ} (a : ∀ d, |old d| ≤ A)
    (b : |v| ≤ A) (c : |n| ≤ A) (d : |l| ≤ A) (f : |e| ≤ A) :
    ∀ i, |four old v n l e i| ≤ A := (forall_fields _).mpr ⟨a,b,c,d,f⟩

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)
variable {X : Type} {b : X → ℕ} (S : ∀ a, Slab (b a))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ a, Kit (b a) D
  well : ∀ a, Well (U a) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X) (h : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

instance instP52Stagefinite : (fun {α : Sort _} (_ : α) => α) (@Stage.finite) := @Stage.finite

namespace Plan
variable {S}
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

set_option maxHeartbeats 4000000 in
lemma start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate],fun _ => by simp [Init.gate],rfl,rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := ?_
    invariant := ?_ }⟩
  · intro x
    simpa [width,area] using
      Init.well (K:=p.K) (Z:=p.cap t s 0) (S x) (hb x) (hs x) π.initial
  intro I _ a h x j hj
  constructor
  · rw [Init.bundle _ _ _ hj]
    exact (Near.refl _).mono (err_nonneg _)
  exact Init.budgeted _ _ _ ((Nat.mul_le_mul_right _ h).trans π.quota_start) (by simp)
end Plan

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable {V : Type} {G : Map V} {f : V → p.Tile} (hm : G.Match (onPorts p.sock f))
include hm
set_option maxHeartbeats 4000000 in
lemma realize (v : V) : (f v).val = G.env (fun u => (f u).val.self) v :=
  (Map.match_env (e:=fun v => (f v).val)).mp hm v

set_option maxHeartbeats 4000000 in
lemma pass (v : V) : p.test (G.env (fun u => (f u).val.self) v) :=
  (p.realize hm v) ▸ (f v).property

set_option maxHeartbeats 4000000 in
lemma sound [Finite V] (hne : Nonempty V)
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧ Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).val.self.2.1
  have ok (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) := (p.pass hm v).1
  have root : ∃! v, t v = some 0 := by
    obtain ⟨v,h⟩ := p.cert.rooted G t c ok (choice hne)
    refine ⟨v,h,?_⟩
    rw [Multiset.map_tab,Multiset.count_tab,Finite.card_le_one_iff_subsingleton] at hr
    intro u e
    exact congrArg Subtype.val (hr.1 ⟨u,e⟩ ⟨v,h⟩)
  obtain ⟨a,i,m⟩ := p.cert.sound G t root c ok
  have cut := p.sep.cut G (p.name ∘ f) i (fun u => (f u).val.self.2.2) (fun u => (p.pass hm u).2)
  refine ⟨⟨?_,a⟩,i,cut,m⟩
  intro d e h
  exact Prod.ext (i (congrArg (fun s => p.cert.name s.1.1.2.1) h))
    (congrArg (fun s => s.1.2) h)

end SumProductProof.Grammar.Reset

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable {V : Type} [Finite V] {G : Map V}

set_option maxHeartbeats 4000000 in
lemma unique_lift (a : V → Profile b D K Z)
    (hp : G.Panel (fun v => (a v).1)) (hs : Nat.card V ≤ n) :
    ∃! f : V → p.Tile, (∀ v, a v = p.data (f v)) ∧ G.Match (onPorts p.sock f) := by
  let t v := (a v).1
  obtain ⟨c,hc,un⟩ := p.cert.valid G t hs hp
  let name v := p.cert.name (c v)
  have i : Injective name := (p.cert.sound G t (hp.each 0) c hc).2.1
  obtain ⟨s,h,u⟩ := p.sep.valid G name i
  let labels (v : V) : p.Label := (a v,c v,s v)
  let lift (v : V) : p.Tile := ⟨G.env labels v,hc v,h v⟩
  refine ⟨lift,⟨fun _ => rfl,G.match_env_of labels⟩,?_⟩
  rintro f ⟨d,m⟩
  have ec : (fun v => (f v).val.self.2.1) = c := by
    apply un
    intro v
    dsimp only [t]
    rw [funext d]
    exact (p.pass m v).1
  have es : (fun v => (f v).val.self.2.2) = s := by
    apply u
    intro v
    unfold name
    rw [← ec]
    exact (p.pass m v).2
  have e : (fun v => (f v).val.self) = labels :=
    funext fun v => Prod.ext (d v).symm (Prod.ext (congrFun ec v) (congrFun es v))
  exact funext fun v => Subtype.ext ((p.realize m v).trans (congrArg (fun l => G.env l v) e))

end SumProductProof.Grammar.Reset

end
end

section
noncomputable section
open Classical
namespace SumProductProof

structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap : ∀ r s, |(rule r).wt s| ≤ 1

namespace Deck
variable {b : ℕ} {D V : Type} {x : Fin b → Bool} (L : Deck b D)

def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal r := L.terminal r.1
  bit r := L.bit r.1
  pos := L.pos
  K := L.K × ℕ
  sock r i := Socket.pair (L.sock r.1 i) ((L.rule r.1).msg r.2 i)
  charge r := L.charge r.1
  heat r := L.heat r.1
  wt r := (L.rule r.1).wt r.2
  cheap r := L.cheap _ _
  sound {V} _ ne G f h a := by
    let g (v : V) := (f v).1
    have hg : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (h d)).1
    obtain ⟨inj,p⟩ := L.sound ne G g hg (by simpa [g] using a)
    exact ⟨fun _ _ e => inj (congrArg (fun s => (s.1.1,s.2.1)) e),p⟩

def proj : L.full.toKnit.Proj L.toKnit where
  forget r := r.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1

set_option maxHeartbeats 4000000 in
lemma match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) (fun v => (f v).2)) :=
  ⟨fun h => ⟨fun d => (Socket.pair_swap.mp (h d)).1,fun d => (Socket.pair_swap.mp (h d)).2⟩,
    fun ⟨h,g⟩ d => Socket.pair_swap.mpr ⟨h d,g d⟩⟩

def weight (c : L.Cfg x) := ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.val.rows
set_option maxHeartbeats 4000000 in
lemma lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) : ∃ u, L.proj.cfg u = c := by
  by_contra! no
  have : IsEmpty {u // L.proj.cfg u = c} := ⟨fun u => no u.val u.property⟩
  exact h (by simp [weight,finsum_eq_sum_of_fintype])
end Deck

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own : ∀ r i, peer (sock r i).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (v : toKnit.Valid x (Multiset.tab f)) {G : Map V} (h : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat : ∀ r, L.heat r ≤ K
  charge : ∀ r d, |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small : ∀ r, (L.rule r).Small ((K+1)*(2*w))
  clean : ∀ r, L.heat r = 0 → (L.rule r).Small (2*w)
  states : ∀ r, Nat.card (L.rule r).state ≤ 2^((L.heat r+1)*w)

namespace CutDeck
variable (L : CutDeck b D rate K)
def outer (s : Socket L.K) := L.peer s.1 ≠ L.peer s.2
set_option maxHeartbeats 4000000 in
lemma outer_iff {V : Type} {G : Map V} {f : V → L.R} (hm : G.Match (onPorts L.sock f))
    (d : Dart V) :
    L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  unfold outer
  rw [← show (onPorts L.sock f (G.flip d)).1 = (onPorts L.sock f d).2 from congrArg Prod.fst (hm d)]
  simp only [onPorts,own]
end CutDeck

end SumProductProof.Grammar

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  pos := U.pos
  K := Dart p.Label
  sock := p.sock
  charge r d := ((p.data r).2.2.2 d).val
  heat r := (p.data r).2.2.1.val
  rule := p.rule
  cheap _ s := U.cheap s.val
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  sound ne _ _ h a := (p.sound h ne a).1
  guarantee := by
    intro _ _ _ _ v _ h
    obtain ⟨_,i,a,_⟩ := p.sound h (v.nonempty rfl) v.roots.le
    exact ⟨i,a⟩

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).val) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

set_option maxHeartbeats 4000000 in
lemma full_ext {r s : p.deck.full.R} (i : r.1 = s.1) (e : p.proj.forget r = p.proj.forget s) :
    r = s := by
  rcases r with ⟨r,x⟩
  rcases s with ⟨s,y⟩
  change r = s at i
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext e)

end SumProductProof.Grammar.Reset

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

def refines : p.deck.full.Refines U where
  toProj := p.proj
  wt _ := rfl
  bijective x := by
    apply p.proj.bijective_cfg
    intro V _ G f v m
    have e : (Multiset.tab f).card ≤ n := p.well.size ⟨_,v⟩
    rw [Multiset.card_tab] at e
    obtain ⟨l,⟨a,h⟩,un⟩ := p.unique_lift (p.profile ∘ f) (v.sound rfl m).2 e
    let lift (u : V) : p.deck.full.R := ⟨l u,f u,a u⟩
    have mat : G.Match (onPorts p.deck.full.sock lift) :=
      p.deck.toDeck.match_full.mpr ⟨h,(SameMatches.match_iff p.same).mp m⟩
    refine ⟨lift,⟨fun _ => rfl,mat⟩,?_⟩
    rintro g ⟨r,b⟩
    have hl : (fun u => (g u).1) = l := by
      refine un _ ⟨?_,(p.deck.toDeck.match_full.mp b).1⟩
      intro u
      exact (congrArg p.profile (r u).symm).trans (g u).2.2
    exact funext fun u => p.full_ext (congrFun hl u) (r u)

end SumProductProof.Grammar.Reset

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

set_option maxHeartbeats 4000000 in
lemma footprint {e : ℕ} (hb : b ≤ n) (h : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.Tile + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  have card : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
    omega
  let z := (n+1)*(2*((K+1)*(2*Z+1)^Nat.card D))*((n+n+2)^1000*(n+2)^e)
  have cert : Nat.card p.cert.alphabet ≤ (n+n+2)^1000 := p.cert.card.trans (by gcongr)
  have bound : Nat.card p.Label ≤ z := by
    unfold Label Profile z
    simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,card,
      show Nat.card Bool = 2 by simp,show Nat.card (Option (Fin b)) = b+1 by simp]
    gcongr
  have tile : Nat.card p.Tile ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at tile
  change _ ≤ (z*(z*4)^4+2)^K
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (tile.trans (by gcongr)) 2) _

end SumProductProof.Grammar.Reset

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

set_option maxHeartbeats 4000000 in
lemma level (r : p.deck.R) : p.deck.heat r ≤ K :=
  Nat.le_of_lt_succ (p.data r).2.2.1.isLt

set_option maxHeartbeats 4000000 in
lemma states (r : p.deck.R) : Nat.card (p.deck.rule r).state ≤ 2^((p.deck.heat r+1)*w) := by
  let f : (p.deck.rule r).state → {s // U.heat s ≤ p.deck.heat r} :=
    fun s => ⟨s.1,(p.proj.heat ⟨r,s⟩).le⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h => by
    have a := congrArg Subtype.val h
    exact Subtype.ext a)).trans
    (p.well.records _)

set_option maxHeartbeats 4000000 in
lemma rule_size (r : p.deck.R) (m : ℕ) (b : (p.deck.heat r+1)*w ≤ m)
    (h : ∀ s, U.heat s = p.deck.heat r → ∀ i,
      max (p.send s i).1 (p.send s i).2 < 2^m) : (p.deck.rule r).Small m where
  card := (p.states r).trans (Nat.pow_le_pow_right (by decide) b)
  fst s i := (le_max_left ..).trans_lt (h s.1 (p.proj.heat ⟨r,s⟩) i)
  snd s i := (le_max_right ..).trans_lt (h s.1 (p.proj.heat ⟨r,s⟩) i)
  wt := p.deck.cheap _

set_option maxHeartbeats 4000000 in
lemma ready {e : ℕ} (hb : b ≤ n) (h : Nat.card p.sep.alphabet ≤ (n+2)^e)
    (hc : overhead K e n Z (Nat.card D) ≤ 2^w) : Ready p.deck w Z n where
  size := by
    rintro x ⟨m,v⟩
    obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
    obtain ⟨G,g⟩ := v.exists_match rfl
    change (Multiset.tab f).card ≤ _
    rw [Multiset.card_tab]
    exact (p.sound g (v.nonempty rfl) v.roots.le).2.2.2
  heat := p.level
  charge r d := abs_le.mpr (Finset.mem_Icc.mp ((p.data r).2.2.2 d).property)
  vocabulary := (p.footprint hb h).trans hc
  states := p.states
  small r := p.rule_size r _ (Nat.mul_le_mul (Nat.add_le_add_right (p.level r) 1) (by omega))
    (fun s _ => p.max_send s)
  clean r h0 := p.rule_size r _ (by rw [h0]; omega) (fun s a => p.max_clean s (a.trans h0))

end SumProductProof.Grammar.Reset

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
variable {V : Type}

def rot : Equiv.Perm (Dart V) := (Equiv.refl V).prodCongr (Equiv.addRight 1)
def face (G : Map V) : Equiv.Perm (Dart V) := G.involutive.toPerm.trans rot
set_option maxHeartbeats 4000000 in
lemma rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl
set_option maxHeartbeats 4000000 in
lemma face_apply (G : Map V) (d : Dart V) : face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net
variable {b : ℕ} (N : Net V b)
def boundary := List.ofFn N.t
set_option maxHeartbeats 4000000 in
lemma mem (i) : N.t i ∈ N.boundary := List.mem_ofFn.mpr ⟨i,rfl⟩
set_option maxHeartbeats 4000000 in
lemma nodup : N.boundary.Nodup := List.nodup_ofFn.mpr N.inj
set_option maxHeartbeats 4000000 in
lemma fixed_of_mem (d : Dart V) (h : d ∈ N.boundary) : N.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact N.fixed i
set_option maxHeartbeats 4000000 in
lemma other {d} (h : d ∉ N.boundary) : N.g.flip d ∉ N.boundary := by
  intro e
  exact h (by rwa [← N.g.flip_flip d,N.fixed_of_mem _ e])

def edges : Submodule ℚ (Dart V → ℚ) :=
  { add_mem' ha hb := fun d e => by simp [ha d e,hb d e,add_comm]
    carrier := {x | ∀ d ∉ N.boundary, x (N.g.flip d) = -x d}
    zero_mem' := fun _ _ => by simp
    smul_mem' r _ ha := fun d e => by simp [ha d e] }

def balance : N.edges →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]
set_option maxHeartbeats 4000000 in
lemma balanced (x : N.edges) :
    N.g.Flow N.boundary x.val ↔ N.balance x = 0 :=
  ⟨fun h => funext h.sum,fun h => ⟨fun v => congrFun h v,x.property⟩⟩

def faces : Submodule ℚ (Dart V → ℚ) :=
  { add_mem' ha hb := fun d e => by simp [ha d e,hb d e]
    carrier := {c | ∀ d ∉ N.boundary, c (face N.g d) = c d}
    zero_mem' := fun _ _ => rfl
    smul_mem' r _ ha := fun d e => by simp [ha d e] }

set_option maxHeartbeats 4000000 in
lemma cross (c : N.faces) {d} (e : d ∉ N.boundary) : c.val (rot d) = c.val (N.g.flip d) := by
  simpa only [face_apply,flip_flip] using c.property _ (N.other e)
def deriv (c : Dart V → ℚ) (d : Dart V) := c (rot d) - c d
set_option maxHeartbeats 4000000 in
lemma flow (c : N.faces) : N.g.Flow N.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib,sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun p => c.val (v,p))
  intro d hd
  have e : c.val (rot (N.g.flip d)) = c.val d := c.property d hd
  rw [deriv,deriv,e,N.cross c hd,neg_sub]
end Net

end SumProductProof.Map.Euler

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open Function
structure Runs (D : Type) (M b : ℕ) where
  perm : Equiv.Perm D
  mark : D → Option (Fin b)
  key : D → Fin M
  inj : Injective key
  priority : ∀ x y, mark x ≠ none → mark y = none → key x ≤ key y

namespace Runs
open Function
variable {D : Type} {M b : ℕ} (r : Runs D M b)

include r in
set_option maxHeartbeats 4000000 in
lemma finite : Finite D := Finite.of_injective _ r.inj

def orbit (d : D) := Set.range (fun k => r.perm^[k] d)
set_option maxHeartbeats 4000000 in
lemma start (d) : d ∈ r.orbit d := ⟨0,rfl⟩
set_option maxHeartbeats 4000000 in
lemma onward {d e a} (h : e ∈ r.orbit d) (g : a ∈ r.orbit e) : a ∈ r.orbit d := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨j+i,iterate_add_apply ..⟩
set_option maxHeartbeats 4000000 in
lemma back (d) : d ∈ r.orbit (r.perm d) := by
  have := r.finite
  let X := r.orbit (r.perm d)
  have closed : Set.MapsTo r.perm X X := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,iterate_succ_apply' ..⟩
  let f : X → X := fun e => ⟨r.perm e,closed e.property⟩
  have onto : Surjective f := Finite.surjective_of_injective fun _ _ e =>
    Subtype.ext (r.perm.injective (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := onto ⟨_,r.start (r.perm d)⟩
  have e : y.val = d := r.perm.injective (congrArg Subtype.val hy)
  exact (show d ∈ X from e ▸ y.property)

set_option maxHeartbeats 4000000 in
lemma rev {d e} (h : e ∈ r.orbit d) : d ∈ r.orbit e := by
  obtain ⟨i,rfl⟩ := h
  induction i with
  | zero => exact r.start d
  | succ i ih =>
    dsimp only
    rw [iterate_succ_apply']
    exact r.onward (r.back _) ih

def stop (d) := r.mark d ≠ none ∨
  ∀ e ∈ r.orbit d, r.mark e = none ∧ r.key d ≤ r.key e

set_option maxHeartbeats 4000000 in
lemma hit (d) : ∃ j, r.stop (r.perm^[j] d) := by
  have := r.finite
  by_cases h : ∃ e ∈ r.orbit d, r.mark e ≠ none
  · obtain ⟨e,⟨i,rfl⟩,u⟩ := h
    exact ⟨i,.inl u⟩
  push Not at h
  let _ := Fintype.ofFinite D
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (r.orbit d).toFinset r.key
    ⟨d,Set.mem_toFinset.mpr (r.start d)⟩
  obtain ⟨i,rfl⟩ := Set.mem_toFinset.mp ha
  refine ⟨i,.inr fun e he => ?_⟩
  have q := r.onward (Set.mem_toFinset.mp ha) he
  exact ⟨h e q,hmin _ (Set.mem_toFinset.mpr q)⟩

def dist (d : D) := Nat.find (r.hit d)
def root (d : D) := r.perm^[r.dist d] d
set_option maxHeartbeats 4000000 in
lemma ends (d) : r.stop (r.root d) := Nat.find_spec (r.hit d)
set_option maxHeartbeats 4000000 in
lemma mem (d) : r.root d ∈ r.orbit d := ⟨r.dist d,rfl⟩
set_option maxHeartbeats 4000000 in
lemma zero (d) (h : r.stop d) : r.dist d = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (r.hit d) (m:=0) h)
set_option maxHeartbeats 4000000 in
lemma fixed (d) (h : r.stop d) : r.root d = d := by rw [root,r.zero d h,iterate_zero_apply]
set_option maxHeartbeats 4000000 in
lemma root_stop (d) (h : r.mark d ≠ none) : r.root d = d := r.fixed d (.inl h)
set_option maxHeartbeats 4000000 in
lemma root_root (d) : r.root (r.root d) = r.root d := r.fixed _ (r.ends d)
end Runs

end SumProductProof.Map.Euler

end
end
