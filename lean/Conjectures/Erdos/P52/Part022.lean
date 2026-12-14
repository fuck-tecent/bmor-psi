import Mathlib
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part019
import Conjectures.Erdos.P52.Part020
import Conjectures.Erdos.P52.Part021

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Deck

variable {b : ℕ} {D V : Type} {x : Fin b → Bool} (L : Deck b D)

set_option maxHeartbeats 4000000 in
lemma states_of {Y : L.R → Type} {f : V → L.R} (g : V → Sigma Y)
    (h : ∀ v, (g v).1 = f v) : ∃ s : ∀ v, Y (f v), (fun v => (⟨_,s v⟩ : Sigma Y)) = g := by
  cases funext h
  exact ⟨fun v => (g v).2,rfl⟩

set_option maxHeartbeats 4000000 in
lemma weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  let M (s : ∀ v, (L.rule (f v)).state) :=
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)
  let T := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧ G.Match (onPorts L.full.sock g)}
  let add (s : Subtype M) : T := ⟨fun v => ⟨_,s.val v⟩,fun _ => rfl,L.match_full.mpr ⟨hm,s.2⟩⟩
  have bi : Function.Bijective add := by
    refine ⟨fun a b eq => Subtype.ext (funext fun v => ?_),?_⟩
    · exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val eq) v)).2
    rintro ⟨g,hg,hh⟩
    obtain ⟨s,rfl⟩ := L.states_of (Y:=fun r => (L.rule r).state) (f:=f) g hg
    exact ⟨⟨s,(L.match_full.mp hh).2⟩,rfl⟩
  obtain ⟨e,eq⟩ := L.proj.equiv_fiber c hf hm
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite ((v : V) → (L.rule (f v)).state)
  rw [weight,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_filter,
    Finset.sum_subtype (p:=M) _ (by simp [M])]
  symm
  apply Fintype.sum_equiv ((Equiv.ofBijective add bi).trans e)
  intro s
  change _ = L.full.weight (e (add s)).val.rows
  rw [eq, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl

end SumProductProof.Deck

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open Function Map
variable {I K : Type} {b : ℕ} {k : I → ℕ} (w : ∀ i, Window b (k i))

structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l

set_option maxHeartbeats 4000000 in
lemma Boundary.ext {φ : Stubs k → Stubs k} {l : ℕ} {a b : Boundary φ l} (h0 : a.msg = b.msg) : a = b := by
  cases a; cases b; simp_all

namespace Boundary
variable {φ : Stubs k → Stubs k} {l : ℕ}
def get (y : Boundary φ l) (i : I) (j : Fin (k i)) := y.msg ⟨i,j⟩

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' _ _ e := Boundary.ext (funext fun j => congrArg
    (fun x : Socket (Fin (2^l)) => (x.1.val,x.2.val)) (congrFun e j))
instance [Finite I] : Fintype (Boundary φ l) := by
  let _ := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

set_option maxHeartbeats 4000000 in
lemma card [Fintype I] (φ : Stubs k → Stubs k) (l : ℕ) :
    Fintype.card (Boundary φ l) ≤ 2^(2*l*∑ i, k i) := by
  rw [Fintype.card_eq_nat_card]
  refine (Nat.card_le_card_of_injective _ (code φ l).injective).trans ?_
  rw [Nat.card_fun,Nat.card_prod,Nat.card_sigma,pow_mul 2 (2*l),two_mul,pow_add]
  simp
end Boundary

def part {n : ℕ} (A : Window b n) (r : A.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  A.G.partition r A.stub

set_option maxHeartbeats 4000000 in
lemma match_filter [Finite I] {φ : Stubs k → Stubs k} (inv : Involutive φ)
    {l : ℕ} (s : Dart (Vert w) → Socket ℕ) (hs : ∀ d, (s d).1 < 2^l ∧ (s d).2 < 2^l) (r : ℤ) :
    (if (glue w φ inv).Match s then r else 0) = ∑ y : Boundary φ l,
      if ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i) then r else 0 := by
  let P (y : Boundary φ l) := ∀ i, (w i).G.Matched (w i).stub (y.get i) (s ∘ inc w i)
  have eq (y) (h : P y) : y.msg = s ∘ embedStub w :=
    funext fun u => ((h u.1).leg u.2).symm
  by_cases h : (glue w φ inv).Match s
  · obtain ⟨hi,a⟩ := (match_glue_iff ..).mp h
    let y : Boundary φ l := ⟨_,a,fun _ => hs _⟩
    rw [ite_eq_left h,Fintype.sum_eq_single y]
    · exact (ite_eq_left fun i => ⟨hi i,fun _ => rfl⟩).symm
    exact fun z n => ite_eq_right fun g => n (Boundary.ext (eq z g))
  rw [ite_eq_right h]
  symm
  refine Finset.sum_eq_zero fun y _ => ite_eq_right fun g => h ?_
  rw [match_glue_iff,← eq y g]
  exact ⟨fun i => (g i).flip,y.fits⟩

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open Function Map
variable {I K : Type} {b : ℕ} {k : I → ℕ} (w : ∀ i, Window b (k i))

variable [Fintype I] {φ : Stubs k → Stubs k} (inv : Involutive φ)
    {l : ℕ}
set_option maxHeartbeats 4000000 in
lemma factor (r : Vert w → LocalRule) (h : ∀ v, (r v).Small l) :
    (∑ᶠ s : (v : Vert w) → (r v).state,
      if (glue w φ inv).Match (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v) else 0)
      = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => r ⟨i,v⟩) (y.get i) := by
  let _ (i : I) := Fintype.ofFinite (w i).V
  let _ (v : Vert w) := Fintype.ofFinite (r v).state
  have small (s : ∀ v, (r v).state) (d) :
      (LocalRule.messages r s d).1 < 2^l ∧ (LocalRule.messages r s d).2 < 2^l :=
    ⟨(h d.1).fst _ _,(h d.1).snd _ _⟩
  rw [finsum_eq_sum_of_fintype]
  simp_rw [fun s => match_filter w inv _ (small s)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [part,Map.partition_eq]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piCurry fun i v => (r ⟨i,v⟩).state)
  intro s
  rw [finprod_eq_prod_of_fintype,Fintype.prod_sigma,Fintype.prod_ite_zero]
  congr!

set_option maxHeartbeats 4000000 in
lemma deck_factor {D : Type} (L : Deck b D)
    {x : Fin b → Bool} (c : L.Cfg x) {f : Vert w → L.R}
    (hf : Multiset.tab f = c.rows) (hm : (glue w φ inv).Match (onPorts L.sock f))
    (h : ∀ v, (L.rule (f v)).Small l) :
    L.weight c = ∑ y : Boundary φ l, ∏ i, (w i).part (fun v => L.rule (f ⟨i,v⟩)) (y.get i) :=
  (L.weight_eq c hf hm).trans (factor w inv _ h)

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Zipper

open Function Window
variable {T K I : Type} {b : ℕ} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

def rows (t : T) : Multiset (Vert w) := Multiset.tab (Sigma.mk t)
abbrev Key (K : Type) := Dart (Vert w) ⊕ K
def outerPart (s : Socket K) : Socket (Key w K) := (Sum.inr s.1,Sum.inr s.2)
set_option maxHeartbeats 4000000 in
lemma outerPart_injective : Injective (outerPart w (K:=K)) := fun _ _ e =>
  Prod.ext (Sum.inr.inj (congrArg Prod.fst e)) (Sum.inr.inj (congrArg Prod.snd e))

def socket (t : T) (d : Dart (w t).V) : Socket (Key w K) :=
  if h : d ∈ Set.range (w t).stub then outerPart w (edge t h.choose)
  else (Sum.inl (inc w t d),Sum.inl (inc w t ((w t).G.flip d)))
def sock (r : Vert w) (p : Port) := socket w edge r.1 (r.2,p)

set_option maxHeartbeats 4000000 in
lemma socket_stub (t : T) (i : Fin (k t)) :
    socket w edge t ((w t).stub i) = outerPart w (edge t i) := by
  have e : (w t).stub i ∈ Set.range (w t).stub := ⟨i,rfl⟩
  simp only [socket,e,↓reduceDIte,(w t).inj e.choose_spec]

set_option maxHeartbeats 4000000 in
lemma inside (t : T) : (w t).Inside (socket w edge t) := by
  intro d h
  rw [socket,dite_eq_right ((w t).flip_out h),socket,dite_eq_right h,(w t).G.involutive]
  rfl

set_option maxHeartbeats 4000000 in
lemma socket_unique (t : T) (d : Dart (w t).V) (a : d ∉ Set.range (w t).stub)
    (r : Vert w) (p : Port) (e : sock w edge r p = socket w edge t d) :
    r = ⟨t,d.1⟩ ∧ p = d.2 := by
  have c := congrArg Prod.fst e
  rw [socket,dite_eq_right a,sock,socket] at c
  split at c
  · cases c
  have eq := Sum.inl.inj c
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

set_option maxHeartbeats 4000000 in
lemma count_eq [DecidableEq (Vert w)] {m : Multiset (Vert w)}
    (h : Bal (sock w edge) m) (t : T) (u v : (w t).V) :
    m.count ⟨t,u⟩ = m.count ⟨t,v⟩ := by
  apply ((w t).conn u v).const (fun x => m.count ⟨t,x⟩)
  intro d
  by_cases a : d ∈ Set.range (w t).stub
  · obtain ⟨i,rfl⟩ := a
    rw [(w t).fixed]
  exact h.count_eq (socket_unique w edge t d a)
    (socket_unique w edge t _ ((w t).flip_out a)) (inside w edge t d a)

end SumProductProof.Grammar.Zipper

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Zipper

open Function Window
variable {T K I : Type} {b : ℕ} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

variable (f : I → T)
abbrev windows (i : I) := w (f i)
abbrev present (v : Vert (windows w f)) : Vert w := ⟨f v.1,v.2⟩
abbrev stubs (s : Stubs (fun i => k (f i))) := edge (f s.1) s.2
set_option maxHeartbeats 4000000 in
lemma tab_present [Finite I] :
    Multiset.tab (present w f) = (Multiset.tab f).bind (rows w) := by
  rw [Multiset.tab_sigma,Multiset.bind,Multiset.map_tab]
  rfl
set_option maxHeartbeats 4000000 in
lemma sock_stub (s) :
    onPorts (sock w edge) (present w f) (embedStub (windows w f) s) =
      outerPart w (stubs edge f s) := socket_stub ..

set_option maxHeartbeats 4000000 in
lemma matches_glue {φ : Stubs (fun i => k (f i)) → Stubs (fun i => k (f i))}
    (inv : Involutive φ) (h : Fits φ (stubs edge f)) :
    (glue (windows w f) φ inv).Match (onPorts (sock w edge) (present w f)) := by
  refine (match_glue_iff ..).mpr ⟨fun i => inside w edge (f i),?_⟩
  intro s
  rw [comp_apply,comp_apply,sock_stub,sock_stub,h s]
  rfl

set_option maxHeartbeats 4000000 in
lemma balanced [Finite I] :
    Bal (sock w edge) ((Multiset.tab f).bind (rows w)) ↔ InBal (Multiset.tab (stubs edge f)) := by
  rw [← tab_present]
  constructor
  · rw [Bal,sockets_tab]
    intro a
    let P (s : Socket (Key w K)) : Prop := s.1.isRight ∧ s.2.isRight
    have h (i : I) (d : Dart (w (f i)).V) :
        P (socket w edge (f i) d) ↔ d ∈ Set.range (w (f i)).stub := by
      by_cases q : d ∈ Set.range (w (f i)).stub <;> simp [socket,P,outerPart,q]
    have bd := inBal_boundary (windows w f) (s:=onPorts (sock w edge) (present w f))
      P (fun _ => and_comm) h a
    rw [← inBal_map (outerPart w) (fun _ => rfl) (outerPart_injective w),Multiset.map_tab,
      ← funext (sock_stub w edge f)]
    exact bd
  intro h
  obtain ⟨φ,inv,a⟩ := (inBal_tab _).mp h
  exact bal_tab.mpr ⟨_,matches_glue w edge f inv a⟩

set_option maxHeartbeats 4000000 in
lemma injective_present (hf : Injective f) : Injective (present w f) := by
  rintro ⟨i,v⟩ ⟨j,u⟩ h
  have : i = j := hf (congrArg Sigma.fst h)
  subst j
  exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj h).2)

set_option maxHeartbeats 4000000 in
lemma injective_sock (hf : Injective f) (hi : Injective (stubs edge f)) :
    Injective (onPorts (sock w edge) (present w f)) := by
  let z := onPorts (sock w edge) (present w f)
  have one (i : I) (d : Dart (windows w f i).V) (a : d ∉ Set.range (windows w f i).stub)
      (u) (e : z u = z (inc (windows w f) i d)) : u = inc (windows w f) i d := by
    obtain ⟨b,c⟩ := socket_unique w edge (f i) d a _ _ e
    exact Prod.ext (injective_present w f hf b) c
  unfold Injective
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_ (fun i d a e h => (one i d a e h.symm).symm)
  intro x
  refine Map.stub_cases (fun i => (windows w f i).stub) ?_ (fun i d a e => one i d a _ e)
  intro y e
  rw [sock_stub,sock_stub] at e
  exact congrArg _ (hi (outerPart_injective w e))

end SumProductProof.Grammar.Zipper

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Zipper

open Function Window
variable {T K I : Type} {b : ℕ} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

def leader (t : T) : Vert w := ⟨t,ofNonempty⟩
def pack (m : Multiset (Vert w)) := (m.filter fun r => leader w r.1 = r).map Sigma.fst

set_option maxHeartbeats 4000000 in
lemma count_pack (m : Multiset (Vert w)) (t : T) :
    (pack w m).count t = m.count (leader w t) := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons r m ih =>
    have e : leader w t = r ↔ t = r.1 ∧ leader w r.1 = r := by
      refine ⟨fun a => ?_,fun h => by rw [h.1,h.2]⟩
      subst r
      exact ⟨rfl,rfl⟩
    unfold pack at *
    by_cases h : leader w r.1 = r <;> simp [h,Multiset.count_cons,e,ih]

set_option maxHeartbeats 4000000 in
lemma count_rows (u t : T) (v : (w t).V) :
    (rows w u).count ⟨t,v⟩ = if t = u then 1 else 0 := by
  rw [rows,Multiset.count_tab]
  by_cases h : t = u
  · subst u
    simp
  simp [h,Ne.symm h]

set_option maxHeartbeats 4000000 in
lemma count_flat (m : Multiset T) (t : T) (v : (w t).V) :
    (m.bind (rows w)).count ⟨t,v⟩ = m.count t := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.cons_bind,Multiset.count_add,count_rows,ih,Multiset.count_cons,add_comm]

@[simp] lemma pack_flat (m : Multiset T) : pack w (m.bind (rows w)) = m := by
  apply Multiset.ext.mpr
  exact fun t => (count_pack w _ t).trans (count_flat w _ _ _)

set_option maxHeartbeats 4000000 in
lemma flat_pack {m : Multiset (Vert w)} (h : Bal (sock w edge) m) :
    (pack w m).bind (rows w) = m := by
  apply Multiset.ext.mpr
  rintro ⟨t,v⟩
  rw [count_flat,count_pack]
  exact count_eq w edge h t _ v

end SumProductProof.Grammar.Zipper

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap : ∀ v s, |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt
variable {d : L.Desc} (a : Alt d)
def size := Nat.card a.W.V
def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum
def value : (Fin d.k → Socket ℕ) → ℤ := a.W.part a.rule
end Alt

structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)

namespace Catalog
variable {E : Type} (C : L.Catalog E)

abbrev J (d : L.Desc) := Fin (C.count d)
abbrev Tag := (d : L.Desc) × C.J d
abbrev win (t : C.Tag) : Window b t.1.k := (C.alt t.1 t.2).W
abbrev edge (t : C.Tag) := t.1.edge
abbrev R := Vert C.win
def bit (r : C.R) := (C.alt r.1.1 r.1.2).bit r.2
def terminal (r : C.R) := (C.win r.1).terminal r.2
abbrev sock := Zipper.sock C.win C.edge

def before (p : Multiset C.Tag) := flat (p.map Sigma.fst)
def after (p : Multiset C.Tag) := p.bind (Zipper.rows C.win)
abbrev pack := Zipper.pack C.win

set_option maxHeartbeats 4000000 in
lemma bal_after (p : Multiset C.Tag) : Bal C.sock (C.after p) ↔ Bal L.sock (C.before p) := by
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab p
  rw [before,Multiset.map_tab,bal_flat,after,sock,Zipper.balanced]

set_option maxHeartbeats 4000000 in
lemma obs_after (p : Multiset C.Tag) :
    observations C.terminal C.bit (C.after p) = L.obs (C.before p) := by
  rw [before,flat,Knit.obs,observations_bind,Multiset.bind_map,after,observations_bind]
  apply congrArg (Multiset.bind p)
  funext t
  rw [Zipper.rows,observations_tab]
  exact (C.alt t.1 t.2).obs

set_option maxHeartbeats 4000000 in
lemma pack_after (p : Multiset C.Tag) : C.pack (C.after p) = p := Zipper.pack_flat ..
set_option maxHeartbeats 4000000 in
lemma after_pack {m : Multiset C.R} (h : Bal C.sock m) : C.after (C.pack m) = m :=
  Zipper.flat_pack _ _ h

set_option maxHeartbeats 4000000 in
lemma old_nonempty {p : Multiset C.Tag} (h : C.after p ≠ 0) : C.before p ≠ 0 := by
  obtain ⟨r,m⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨t,a,_⟩ := Multiset.mem_bind.mp m
  obtain ⟨v,b⟩ := Multiset.card_pos_iff_exists_mem.mp t.1.size_pos
  have hv : v ∈ C.before p :=
    Multiset.mem_bind.mpr ⟨t.1,Multiset.mem_map.mpr ⟨t,a,rfl⟩,b⟩
  intro e
  simp [e] at hv
end Catalog

end SumProductProof.Grammar.CutDeck

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

set_option maxHeartbeats 4000000 in
lemma realize {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id) (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,m⟩ := hv.exists_match rfl
  have panel := (hv.sound rfl m).2
  have cut := (L.guarantee hv m).2
  let p v := L.part (f v) = i
  let row (v : Subtype p) := f v.val
  let exterior (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have conn : (G.induce p).Preconn := cut.part i
  have fix : ∀ d, exterior d → (G.induce p).flip d = d := G.induce_flip_of_neg p
  obtain ⟨k,leg,inj,ran,lift⟩ := Map.order_boundary conn exterior fix
  obtain ⟨v,hv⟩ := hi
  have inner (u : Subtype p) (h : L.terminal (row u) ≠ none) : p (G.flip (u,0)).1 := by
    rw [panel.stub u.val h]
    exact u.property
  have nozero (h : ∀ u, L.terminal (row u) = none) : 0 < k := by
    by_contra hn
    have all (u : V) : p u := by
      refine (panel.preconn v u).induct (P:=p) hv ?_
      intro y j hy
      by_contra he
      obtain ⟨s,_⟩ := (ran (⟨y,hy⟩,j)).mpr he
      exact hn (Fin.pos s)
    obtain ⟨u,hu,_⟩ := panel.each ⟨0,L.pos⟩
    cases hu.symm.trans (h ⟨u,all u⟩)
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := G.induce p
    conn := conn
    stub := leg
    inj := inj
    fixed := fun s => fix _ ((ran _).mp (Set.mem_range_self s))
    terminal := L.terminal ∘ row
    term_fixed := by
      intro u h
      rw [G.induce_flip_of_pos _ _ (inner u h)]
      simp [panel.stub u.val h]
    sep := fun u h e => (ran _).mp e (inner u h) }
  have outer (d : Dart (Subtype p)) :
      L.outer (onPorts L.sock row d) ↔ d ∈ Set.range leg := by
    rw [ran]
    refine (L.outer_iff m (d.1.val,d.2)).trans ?_
    change L.part (f d.1.val) ≠ L.part (f (G.flip (d.1.val,d.2)).1) ↔
      L.part (f (G.flip (d.1.val,d.2)).1) ≠ i
    rw [show L.part (f d.1.val) = i from d.1.property]
    exact ne_comm
  have inside : W.Inside (onPorts L.sock row) := by
    intro d h
    have g : p (G.flip (d.1,d.2)).1 := not_not.mp (mt (ran _).mpr h)
    dsimp only [W]
    rw [G.induce_flip_of_pos p d g]
    exact m (d.1.val,d.2)
  obtain ⟨u,g,a⟩ := cut.leader v
  let A : L.Layout := ⟨k,W,row,i,fun u => u.property,
    ⟨⟨u,g.trans hv⟩,a.trans hv⟩,fun _ => rfl,cut.small i,outer,inside,lift,nozero⟩
  exact ⟨⟨_,A,rfl⟩,rfl⟩

set_option maxHeartbeats 4000000 in
lemma cover (c : L.Cfg x) : ∃ p : Multiset L.Desc, flat p = c.rows := by
  rcases c with ⟨r,h⟩
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab r
  let label v := L.part (f v)
  let I := Set.range label
  let _ : Finite I := Set.finite_range label
  choose d hd using fun i : I => realize h i i.2
  let e : (Σ i : I, {v // label v = i.val}) ≃ V := {
    toFun t := t.2.val
    invFun u := ⟨⟨label u,u,rfl⟩,u,rfl⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨u,h⟩⟩
      change label u = i at h
      subst i
      rfl
    right_inv _ := rfl }
  refine ⟨Multiset.tab d,?_⟩
  change _ = Multiset.tab f
  rw [flat,Multiset.bind,Multiset.map_tab,funext hd,← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl

end SumProductProof.Grammar.CutDeck

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

set_option maxHeartbeats 4000000 in
lemma filter_flat {I : Type} [Finite I] (d : I → L.Desc)
    (h : L.Valid x (flat (Multiset.tab d))) (i : I) :
    (flat (Multiset.tab d)).filter (fun r => L.part r = (d i).layout.id) = (d i).rows := by
  let P (v : Vert (windows d)) := L.part (present d v) = (d i).layout.id
  let label (u : (d i).W.V) : Subtype P := ⟨⟨i,u⟩,(d i).layout.part u⟩
  have b : Bijective label := by
    constructor
    · intro u v e
      have l := congrArg Subtype.val e
      exact eq_of_heq (Sigma.mk.inj l).2
    rintro ⟨⟨j,v⟩,a⟩
    have e : j = i := id_injective d h (((d j).layout.part v).symm.trans a)
    subst j
    exact ⟨v,rfl⟩
  rw [← tab_present, Multiset.filter_tab, ← (d i).tab_row]
  exact (Multiset.tab_eq_iff.mpr ⟨Equiv.ofBijective label b,fun _ => rfl⟩).symm

set_option maxHeartbeats 4000000 in
lemma mem_flat {p : Multiset L.Desc} (h : L.Valid x (flat p)) (r : L.Desc) :
    r ∈ p ↔ (flat p).filter (fun a => L.part a = r.layout.id) = r.rows := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  rw [Multiset.mem_tab]
  constructor
  · rintro ⟨i,rfl⟩
    exact filter_flat d h i
  intro e
  let v : r.W.V := ofNonempty
  have a : r.row v ∈ r.rows := by rw [← r.tab_row]; exact Multiset.mem_tab.mpr ⟨_,rfl⟩
  rw [← e,Multiset.mem_filter,← tab_present,Multiset.mem_tab] at a
  obtain ⟨⟨⟨i,u⟩,g⟩,b⟩ := a
  have t := ((d i).layout.part u).symm.trans ((congrArg L.part g).trans b)
  refine ⟨i,Desc.ext ?_⟩
  rw [← filter_flat d h i,t,e]

set_option maxHeartbeats 4000000 in
lemma nodup {p : Multiset L.Desc} (h : L.Valid x (flat p)) : p.Nodup := by
  obtain ⟨I,_,d,rfl⟩ := Multiset.exists_tab p
  exact Multiset.nodup_tab.mpr (desc_injective d h)

set_option maxHeartbeats 4000000 in
lemma unique {p q : Multiset L.Desc} (h : L.Valid x (flat p)) (e : flat p = flat q) : p = q := by
  have g : L.Valid x (flat q) := e ▸ h
  rw [Multiset.Nodup.ext (nodup h) (nodup g)]
  exact fun r => (mem_flat h r).trans (by rw [mem_flat g,e])

end SumProductProof.Grammar.CutDeck

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)
instance instP52Exhibitfinite : (fun {α : Sort _} (_ : α) => α) (@Exhibit.finite) := @Exhibit.finite

set_option maxHeartbeats 4000000 in
lemma exhibit (c : L.Cfg x) : Nonempty (L.Exhibit c) := by
  obtain ⟨m,h⟩ := cover c
  obtain ⟨I,_,f,rfl⟩ := Multiset.exists_tab m
  have a := (bal_flat f).mp (h.symm ▸ c.valid.bal)
  obtain ⟨φ,inv,fit⟩ := (inBal_tab _).mp a
  exact ⟨⟨I,f,h,φ,inv,fit⟩⟩

def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ := d.W.part d.rule
namespace Exhibit
variable {c : L.Cfg x} (P : L.Exhibit c)

set_option maxHeartbeats 4000000 in
lemma valid : L.Valid x (flat (Multiset.tab P.d)) := P.rows.symm ▸ c.valid
set_option maxHeartbeats 4000000 in
lemma inj : Injective P.d := desc_injective P.d P.valid
set_option maxHeartbeats 4000000 in
lemma tab : Multiset.tab (present P.d) = c.rows := (tab_present _).trans P.rows
set_option maxHeartbeats 4000000 in
lemma tab_unique {p : Multiset L.Desc} (hp : flat p = c.rows) :
    p = Multiset.tab P.d := (unique P.valid (P.rows.trans hp.symm)).symm

abbrev disk := glue (windows P.d) P.φ P.inv
set_option maxHeartbeats 4000000 in
lemma realized : P.disk.Match (onPorts L.sock (present P.d)) := glue_match P.d P.inv P.fits
set_option maxHeartbeats 4000000 in
lemma panel : P.disk.Panel (terminals (windows P.d)) :=
  by rw [← terminal_present]; exact (c.valid.sound P.tab P.realized).2
set_option maxHeartbeats 4000000 in
lemma stubs_inj : Injective (stubs P.d) :=
  (c.valid.sock_inj P.tab).comp (embedStub_injective (windows P.d))

set_option maxHeartbeats 4000000 in
lemma size : ∑ i, (P.d i).size = c.rows.card := by
  rw [← P.rows,flat,Multiset.card_bind,Multiset.map_tab,Multiset.sum_tab]
  rfl
set_option maxHeartbeats 4000000 in
lemma parts : Fintype.card P.I ≤ c.rows.card := by
  rw [← P.size]
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => show 1 ≤ (P.d i).size from
    (P.d i).size_pos
set_option maxHeartbeats 4000000 in
lemma terms : ∑ i, (P.d i).terms = b := by
  apply Eq.trans _ c.valid.terms
  rw [← P.rows,flat,Knit.terms_bind,Multiset.map_tab,Multiset.sum_tab]
set_option maxHeartbeats 4000000 in
lemma mass (q : ℕ) : ∑ i, (P.d i).mass q = L.mass q c.rows := by
  rw [← P.rows,flat,Knit.mass_bind,Multiset.map_tab,Multiset.sum_tab]
set_option maxHeartbeats 4000000 in
lemma cost : ∑ i, (P.d i).cost = L.cost c.rows := by
  rw [← P.rows,flat,Knit.cost_bind,Multiset.map_tab,Multiset.sum_tab]

set_option maxHeartbeats 4000000 in
lemma bound : rate * ∑ i, (P.d i).k ≤ c.rows.card := by
  let key := L.part ∘ present P.d
  have cut := (L.guarantee (P.tab.symm ▸ c.valid) P.realized).2
  have lim := cut.bound 0 P.panel.sparse
  rw [mul_zero,add_zero] at lim
  obtain ⟨e,_⟩ := stub_bijective (windows P.d)
    (p:=fun d => key d.1 ≠ key (P.disk.flip d).1)
    (fun i t => (L.outer_iff P.realized _).symm.trans (cross P.d i t))
  have count : P.disk.cross key = ∑ i, (P.d i).k := by
    rw [Map.cross,← Nat.card_congr e,Nat.card_sigma]
    simp [arity]
  rw [← count,← P.tab,Multiset.card_tab]
  exact lim

abbrev Data (l : ℕ) := Boundary P.φ l
set_option maxHeartbeats 4000000 in
lemma data_card (l : ℕ) : Fintype.card (P.Data l) ≤ 2^(2*l * ∑ i, (P.d i).k) :=
  Boundary.card ..
set_option maxHeartbeats 4000000 in
lemma weight {l : ℕ} (h : ∀ r, (L.rule r).Small l) :
    L.weight c = ∑ y : P.Data l, ∏ i, (P.d i).value (y.get i) :=
  deck_factor (windows P.d) P.inv L.toDeck c P.tab P.realized (fun _ => h _)
end Exhibit

end SumProductProof.Grammar.CutDeck

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

variable (r : Fin b → Σ i, (W i).V)
  (each : ∀ j, ∃! v, terminals W v = some j) (hr : ∀ j, terminals W (r j) = some j)

include each hr
set_option maxHeartbeats 4000000 in
lemma off_boundary (i : I) (d : Dart (W i).V) :
    embedDart i d ∉ List.ofFn (fun j => (r j, (0 : Port))) ↔
      (d.2 = 0 → (W i).terminal d.1 = none) := by
  rw [List.mem_ofFn]
  rcases d with ⟨v,p⟩
  constructor
  · intro h e
    change p = 0 at e
    subst p
    change (W i).terminal v = none
    cases a : (W i).terminal v with
    | none => rfl
    | some j =>
      have k : r j = ⟨i,v⟩ := (each j).unique (hr j) a
      exact (h ⟨j,congrArg (fun x => (x,(0 : Port))) k⟩).elim
  rintro h ⟨j,e⟩
  have eq : r j = ⟨i,v⟩ := congrArg Prod.fst e
  have a : terminals W ⟨i,v⟩ = some j := eq ▸ hr j
  have bad := (h (congrArg Prod.snd e.symm)).symm.trans a
  cases bad

set_option maxHeartbeats 4000000 in
lemma flow_iff (u : Dart (Σ i, (W i).V) → Plane) (x : Fin b → Plane) :
    ((glue W φ inv).Flow (List.ofFn fun j => (r j,0)) u ∧ (fun j => u (r j,0)) = x) ↔
      ((∀ i, (W i).Admissible x (u ∘ embedDart (V:=fun i => (W i).V) i)) ∧
        ∀ s, u (embedStub W (φ s)) = -u (embedStub W s)) := by
  have off := off_boundary W r each hr
  constructor
  · rintro ⟨g,rfl⟩
    constructor
    · intro i
      refine ⟨fun v => g.sum ⟨i,v⟩,?_,?_⟩
      · intro d hd h
        rw [comp_apply,← flip_other W φ inv i d hd]
        exact g.neg _ ((off i d).mpr h)
      intro v j h
      have e : r j = ⟨i,v⟩ := (each j).unique (hr j) h
      rw [e]
      rfl
    rintro ⟨i,s⟩
    rw [← flip_stub W φ inv]
    refine g.neg _ ((off i ((W i).stub s)).mpr fun p => ?_)
    by_contra ne
    exact (W i).sep _ ne ⟨s,Prod.ext rfl p⟩
  rintro ⟨a,g⟩
  refine ⟨⟨fun v => (a v.1).sum v.2,?_⟩,funext fun j => (a _).val _ j (hr j)⟩
  refine Map.stub_cases (fun i => (W i).stub) ?_ ?_
  · intro s _
    rw [flip_stub]
    exact g s
  intro i d hd h
  rw [flip_other W φ inv i d hd]
  exact (a i).neg _ hd ((off i d).mp h)

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

set_option maxHeartbeats 4000000 in
lemma exterior [NeZero b] (p : (glue W φ inv).Panel (terminals W)) (i : I)
    (empty : ∀ v, (W i).terminal v = none) : 0 < k i := by
  obtain ⟨⟨j,y⟩,m⟩ := (p.each 0).exists
  have ne : j ≠ i := by
    intro e
    subst j
    change (W i).terminal y = some 0 at m
    simp [empty] at m
  have g := (glue_preconn_iff W φ inv).mp p.preconn i j
  by_contra no
  apply ne
  have isolated (j) (h : WiringReach φ i j) : j = i := by
    induction h with
    | refl => rfl
    | tail _ e ih =>
      subst_vars
      obtain ⟨x,_⟩ := e
      exact (no (Nat.zero_lt_of_lt x.isLt)).elim
  exact isolated _ g

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

variable {W φ inv}
set_option maxHeartbeats 4000000 in
theorem glue_subs [Finite I] {B : ∀ i, Window b (k i)} (h : ∀ i, (W i).Subs (B i))
    (p : (glue W φ inv).Panel (terminals W)) :
    (glue B φ inv).Panel (terminals B) := by
  have each := fun j => same_terminals h (p.each j)
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp p.preconn),
    each,flip_term B φ inv,?_⟩
  intro r hr u hu
  let z := fun j => u (r j,0)
  obtain ⟨pieces,wires⟩ := (flow_iff B φ inv r each hr u z).mp ⟨hu,rfl⟩
  choose v valid ends equal using fun i => (h i).pull (pieces i)
  let x (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have at_wire (s) : x (embedStub W s) = u (embedStub B s) := ends s.1 s.2
  have old := (flow_iff W φ inv p.root p.each p.terminal_root x z).mpr
    ⟨valid,fun s => by rw [at_wire,at_wire,wires]⟩
  have a : totalArea u = totalArea x := by
    let _ := Fintype.ofFinite I
    rw [totalArea_sigma,totalArea_sigma]
    exact Finset.sum_congr rfl fun i _ => (equal i).symm
  rw [a,p.disk x old.1,List.map_ofFn,List.map_ofFn]
  exact congrArg area (congrArg List.ofFn old.2)

end SumProductProof.Window

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck.Catalog

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {E : Type} (C : L.Catalog E)

variable {V : Type} [Finite V] {G : Map V} {g : V → C.R}

set_option maxHeartbeats 4000000 in
lemma valid_shape (hm : G.Match (onPorts C.sock g)) {I : Type} [Fintype I]
    (f : I → C.Tag) (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  rw [before,Multiset.map_tab] at hv
  obtain ⟨φ,inv,a⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,inv,a⟩
  have inj : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  have m := Zipper.matches_glue C.win C.edge f inv a
  have i := Zipper.injective_sock C.win C.edge f inj P.stubs_inj
  have p := glue_subs (W:=windows d) (B:=Zipper.windows C.win f)
    (fun t => (C.alt (f t).1 (f t).2).subs) P.panel
  exact m.transfer hm ((Zipper.tab_present ..).trans he) i p

set_option maxHeartbeats 4000000 in
lemma sound (ne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let p := C.pack (Multiset.tab g)
  have bal := bal_tab.mpr ⟨G,hm⟩
  have e : C.after p = Multiset.tab g := C.after_pack bal
  have a : Bal L.sock (C.before p) := (C.bal_after p).mp (e.symm ▸ bal)
  have r : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs,← C.obs_after,e,count_observations]
    exact hr
  have s : C.before p ≠ 0 := by
    apply C.old_nonempty
    rw [e,Ne,← Multiset.card_eq_zero,Multiset.card_tab]
    exact Nat.card_pos.ne'
  obtain ⟨y,v,_⟩ := Knit.existsUnique_valid a r s
  obtain ⟨I,_,f,h⟩ := Multiset.exists_tab p
  exact C.valid_shape hm f ((congrArg C.after h).trans e) (h.symm ▸ v)

def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2

set_option maxHeartbeats 4000000 in
lemma valid_after (p : Multiset C.Tag) : C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have e : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  erw [C.output.toKnit.valid_obs,L.toDeck.toKnit.valid_obs,e]
  exact and_congr (C.bal_after p) Iff.rfl

def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows),(C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩

end SumProductProof.Grammar.CutDeck.Catalog

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck.Catalog

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {E : Type} (C : L.Catalog E)

variable {c : L.Cfg x} (P : L.Exhibit c)

abbrev Choices := (i : P.I) → C.J (P.d i)
abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩
abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)

set_option maxHeartbeats 4000000 in
lemma before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before,tags,Multiset.map_tab]
  exact P.rows

def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j),(C.valid_after _).mpr ((C.before_tags P j).symm ▸ c.valid)⟩

set_option maxHeartbeats 4000000 in
lemma back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  refine Knit.Cfg.ext ?_
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after,C.before_tags]

set_option maxHeartbeats 4000000 in
lemma lift_choices {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X} (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : ∀ i, Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,e⟩ := Multiset.exists_tab_of_map_eq h
  cases funext e
  exact ⟨fun i => (g i).2,rfl⟩

set_option maxHeartbeats 4000000 in
lemma surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have a : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,e⟩ := lift_choices a
  exact ⟨j,Knit.Cfg.ext ((congrArg C.after e).trans (C.after_pack u.valid.bal))⟩

set_option maxHeartbeats 4000000 in
lemma injective : Injective (C.expand P) := by
  intro i j e
  have a : C.tags P i = C.tags P j := by
    have h := congrArg (fun u => C.pack u.rows) e
    change C.pack (C.after _) = C.pack (C.after _) at h
    rwa [C.pack_after,C.pack_after] at h
  have b : C.tag P i = C.tag P j :=
    Multiset.tab_ext P.inj (p:=Sigma.fst) (fun _ => rfl) (fun _ => rfl) a
  exact funext fun t => eq_of_heq (Sigma.mk.inj (congrFun b t)).2

def equiv : C.Choices P ≃ {u // C.back u = c} := by
  let f (j : C.Choices P) : {u // C.back u = c} := ⟨_,C.back_expand P j⟩
  refine Equiv.ofBijective f ⟨fun _ _ e => C.injective P (congrArg Subtype.val e),?_⟩
  rintro ⟨u,e⟩
  obtain ⟨j,rfl⟩ := C.surj P u e
  exact ⟨j,rfl⟩

set_option maxHeartbeats 4000000 in
lemma equiv_apply (j : C.Choices P) : (C.equiv P j).1 = C.expand P j := rfl

end SumProductProof.Grammar.CutDeck.Catalog

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck.Catalog

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {E : Type} (C : L.Catalog E)

set_option maxHeartbeats 4000000 in
lemma charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact Or.inl rfl
  exact Or.inr rfl

set_option maxHeartbeats 4000000 in
lemma cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let _ := Fintype.ofFinite (C.win t).V
  erw [Knit.cost,Zipper.rows,Multiset.map_tab,Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single ofNonempty]
  · exact ite_eq_left rfl
  exact fun _ h => ite_eq_right h

variable {c : L.Cfg x} (P : L.Exhibit c)

set_option maxHeartbeats 4000000 in
lemma size (j : C.Choices P) : (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after (C.tags P j)).card = _
  rw [after,tags,Multiset.card_bind,Multiset.map_tab,Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => Multiset.card_tab _

set_option maxHeartbeats 4000000 in
lemma mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after (C.tags P j)) = _
  erw [after,tags,Knit.mass_bind,Multiset.map_tab,Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass,Zipper.rows,Multiset.map_tab]
  rfl

set_option maxHeartbeats 4000000 in
lemma cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after (C.tags P j)) = _
  erw [after,tags,Knit.cost_bind,Multiset.map_tab,Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _

set_option maxHeartbeats 4000000 in
lemma weight {l : ℕ} (h : ∀ d j v, ((C.alt d j).rule v).Small l) (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) P.inv C.output _
    (Zipper.tab_present ..) (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => h (P.d v.1) (j v.1) v.2)

end SumProductProof.Grammar.CutDeck.Catalog

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k + p.damage * (p.low w e + p.high w e)

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ)*patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M)*patchBits w
  size : a.size ≤ 12*d.size
  heat : ∀ v, a.heat v ≤ p.K
  small : ∀ v, (a.rule v).Small (p.bits w)
  states : ∀ v, Nat.card (a.rule v).state ≤ 2^(1000*(a.heat v+1)*patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

set_option maxHeartbeats 4000000 in
lemma wide (h : Ready U w Z n) (r : U.R) : (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs,← d.tab_row,observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

set_option maxHeartbeats 4000000 in
lemma order_small : 4*p.a*(p.K+1) ≤ p.q :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 100))
set_option maxHeartbeats 4000000 in
lemma damage_small : 4*p.a*(12*p.K*p.q^p.K) ≤ p.damage := by
  unfold damage
  rw [← mul_assoc,← mul_assoc,show 4*p.a*12 = 48*p.a by ring]
  gcongr
  decide

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := ((observations_eq_zero ..).mpr (fun _ _ => rfl)).trans (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

set_option maxHeartbeats 4000000 in
lemma fresh_size : t.n ≤ 12*d.size := by
  have := t.size
  have := d.k_le
  omega
set_option maxHeartbeats 4000000 in
lemma fresh_bounds : p.AltBounds w (p.fresh d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    exact p.fresh_size d t
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤ 2^(1000*((if _ then _ else _)+1)*patchBits w)
    split
    next h => exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    split
    · rw [pow_zero,mul_one]
      have a : 4*p.a*t.n ≤ p.rate*d.k := by
        apply (Nat.mul_le_mul_left _ t.size).trans
        rw [← mul_assoc,show 4*p.a*3 = 12*p.a by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 12 ≤ 100))
      omega
    next h =>
      have a : t.n ≤ 12*p.K := (p.fresh_size d t).trans (Nat.mul_le_mul_left _ d.small)
      have b := (Nat.mul_le_mul_left (4*p.a) (Nat.mul_le_mul_right (p.q^p.K) a)).trans p.damage_small
      exact (b.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))).trans (Nat.le_add_left ..)

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

set_option maxHeartbeats 4000000 in
lemma cooled_shrink (d : U.Desc) (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    4*p.a * (p.cooled d).mass p.q ≤ d.mass p.q + 4*p.a*p.K*d.terms := by
  let _ := Fintype.ofFinite d.W.V
  let g (v : d.W.V) := U.heat (d.row v)
  let c := 4*p.a*(p.K+1)
  have old : d.mass p.q = ∑ v, p.q ^ g v := by
    rw [Desc.mass,Knit.mass,← d.tab_row,Multiset.map_tab,Multiset.sum_tab]
  have one (v) : c * p.q^(g v-1) ≤ p.q^g v + c := by
    cases g v with
    | zero => simp
    | succ t =>
      rw [Nat.succ_sub_one,pow_succ']
      exact (Nat.mul_le_mul_right _ p.order_small).trans (Nat.le_add_right ..)
  have all : c * (p.cooled d).mass p.q ≤ d.mass p.q + c*p.K := by
    change c * (Multiset.tab fun v => p.q^(g v-1)).sum ≤ _
    rw [old,Multiset.sum_tab,Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=Finset.univ) fun v _ => one v).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Fintype.card_eq_nat_card,d.card,mul_comm d.size]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ d.small) _
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p.K)
  rw [mul_right_comm (4*p.a)]
  apply all.trans
  rw [add_mul]
  rcases hf with h|⟨v,h⟩
  · refine Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) ?_
    unfold c
    rw [mul_right_comm _ (p.K+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h)
  have a : c ≤ d.mass p.q := by
    rw [old]
    refine p.order_small.trans ((Nat.le_self_pow (show g v ≠ 0 from h.ne') _).trans ?_)
    exact Finset.single_le_sum (f:=fun i => p.q^g i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have := Nat.mul_le_mul_right p.K a
  rw [Nat.mul_succ]
  omega

set_option maxHeartbeats 4000000 in
lemma cooled_bounds (h : Ready U w Z n) (d : U.Desc)
    (hf : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)) :
    p.AltBounds w (p.cooled d) where
  lower := by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)
  upper := by change (0:ℤ) ≤ _; positivity
  size := d.card.trans_le (Nat.le_mul_of_pos_left _ (by decide))
  heat v := (Nat.sub_le _ _).trans (h.heat _)
  small v := p.wide h _
  states v := by
    refine (h.states (d.row v)).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ?_
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    change U.heat (d.row v)+1 ≤ 1000*(U.heat (d.row v)-1+1)
    omega
  shrink := (p.cooled_shrink d hf).trans (by unfold allowance; omega)

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params)
variable {D : Type}

def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent

def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)

set_option maxHeartbeats 4000000 in
lemma gate_ok {w N S : ℕ} {G : CostGate D} (a : GateOK G S) (hw : 0 < w)
    (h : p.depth w N ≤ S) : GateOK (p.gate w N G) S := by
  have t : p.L * patchBits w * N ≤ S :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans h
  have b : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans t
  refine ⟨four_bound a.slope (by simp) (by simp) (by simp) (by simp),
    four_bound a.limit (by simpa) ?_ (by simpa) (by simp),rfl,rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast t

variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

set_option maxHeartbeats 4000000 in
lemma sum_low : ∑ i, p.low w (e i) = Finset.card {i | 2*e i ≤ -(p.L:ℤ)*patchBits w} := by
  simp [low]
set_option maxHeartbeats 4000000 in
lemma sum_high : ∑ i, p.high w (e i) = Finset.card {i | 4*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by
  simp [high]
set_option maxHeartbeats 4000000 in
lemma exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent,gate,tariff,four,Finset.sum_add_distrib,add_assoc]

set_option maxHeartbeats 4000000 in
lemma accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
      G.Accept j (∑ i, old i) ∧ ∑ i, m i ≤ N ∧
        Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept,forall_fields]
  simp only [gate,tariff,Finset.sum_apply,four,zero_mul,one_mul,add_zero,
    CostGate.Accept,CostGate.exponent,Clip,← sum_low,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [neg_mul,one_mul,← Nat.cast_sum,← Nat.cast_mul,Int.ofNat_le]
  apply and_congr Iff.rfl
  omega

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

set_option maxHeartbeats 4000000 in
lemma choicesAvailable (h : Ready U w Z n) (patch : p.CanPatch w) (d : U.Desc) :
    ∃ (c : ℕ) (a : Fin c → Alt d), c ≤ 2^(2*patchBits w) ∧
      (∀ i, p.AltBounds w (a i)) ∧
      ∀ y, (d.value y : ℝ) = ∑ i, (2:ℝ) ^ (a i).e * (a i).value y := by
  by_cases keep : 0 < d.terms ∨ ∃ v, 0 < U.heat (d.row v)
  · refine ⟨1,fun _ => p.cooled d,Nat.one_le_pow _ _ (by decide),
      fun _ => p.cooled_bounds h d keep,?_⟩
    intro y
    change _ = ∑ _ : Fin 1, (2:ℝ) ^ (0:ℤ) * d.value y
    simp
  have zero := Nat.eq_zero_of_not_pos (mt Or.inl keep)
  have small (v) : (d.rule v).Small (patchBits w) :=
    h.clean _ (Nat.eq_zero_of_not_pos fun a => keep (Or.inr ⟨v,a⟩))
  obtain ⟨c,t,hc,ht,he⟩ := patch (d.card.trans_le d.small) d.W.G d.rule small
    (d.k_pos zero) d.W.stub d.W.inj d.W.fixed
  exact ⟨c,fun i => p.fresh d zero (t i) (ht i),hc,
    fun i => p.fresh_bounds d zero (t i) (ht i),he⟩

structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count : ∀ d, A.count d ≤ 2^(2*patchBits w)
  alt : ∀ d i, p.AltBounds w (A.alt d i)
  exact_expansion : ∀ (d : U.Desc) y, (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge : ∀ d i, A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e

set_option maxHeartbeats 4000000 in
lemma catalog (h : Ready U w Z n) (patch : p.CanPatch w) (G : CostGate D) :
    ∃ A : U.Catalog (Extended D), p.Correct w Z n G A := by
  choose c a hc ha he using p.choicesAvailable h patch
  let f (d : U.Desc) i := p.tariff w G d.cost (d.mass p.q) (a d i).e
  exact ⟨⟨c,a,f⟩,h,hc,ha,he,fun _ _ => rfl⟩

end SumProductProof.Grammar.Params

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}

abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) := ∀ i, {u // (A i).back u = c i}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))

abbrev Parts := Σ i, (P i).I
abbrev desc (s : Parts P) := (P s.1).d s.2
abbrev J (s : Parts P) := (A s.1).J (desc P s)
abbrev Choices := ∀ s, J A P s
abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t
abbrev nextTuple (z : Choices A P) (i : I) := (A i).expand (P i) (fun s => z ⟨i,s⟩)
abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

set_option maxHeartbeats 4000000 in
lemma parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)
set_option maxHeartbeats 4000000 in
lemma sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q
set_option maxHeartbeats 4000000 in
lemma sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost
set_option maxHeartbeats 4000000 in
lemma sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms
set_option maxHeartbeats 4000000 in
lemma arity : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)
set_option maxHeartbeats 4000000 in
lemma data_count (h : volume p.q c ≤ N) : Fintype.card (Data P w) ≤ 2^(2*p.bits w*N) := by
  rw [Fintype.card_pi]
  apply (Finset.prod_le_prod fun i _ => (P i).data_card (p.bits w)).trans
  rw [Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]
  have a := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans h)
  rw [Fintype.sum_sigma] at a
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ a)

set_option maxHeartbeats 4000000 in
lemma volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)

end SumProductProof.Grammar.Step

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

set_option maxHeartbeats 4000000 in
lemma bill_next (z : Choices A P) : bill (nextTuple A P z) =
    ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
    (Finset.sum_congr rfl fun _ _ => (h i).charge ..)
set_option maxHeartbeats 4000000 in
lemma accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h,p.accept_sum,sum_mass,sum_cost]

set_option maxHeartbeats 4000000 in
lemma weight_old : ∏ i, (L i).weight (c i) =
    ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

set_option maxHeartbeats 4000000 in
lemma weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple,fun i => (A i).weight (P i) (fun d l => ((h i).alt d l).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

set_option maxHeartbeats 4000000 in
lemma descend (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let Q i := choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A Q).surjective u
  obtain ⟨a,g,_⟩ := (accept_next Q h z).mp ha
  exact ⟨a,g⟩

end SumProductProof.Grammar.Step

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D I : Type} [Fintype I] {N S w : ℕ} {G : CostGate D} {j : ℤ}

set_option maxHeartbeats 4000000 in
lemma joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N) (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N) (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (h : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ)*patchBits w ≤ e i)
    (loc : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  have lo := h.2.1
  have hi := h.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
  rw [← sum_low] at lo
  rw [← sum_high] at hi
  have budget : p.damage * ((∑ i, p.low w (e i)) + ∑ i, p.high w (e i)) ≤ N := by
    rw [B,mul_assoc] at lo hi
    rw [mul_add]
    omega
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => loc i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at g
  rw [mul_assoc 4 p.a] at g
  constructor
  · omega
  unfold depth
  push_cast
  simpa only [neg_mul] using h.lower he hc

end SumProductProof.Grammar.Params

end
end
