import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part007DSLLogic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part017MesoSpec
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part026SoupCalculus
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part049PhaseBSlabs

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge
section

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)

/-- Charges contributed by a row of sockets. -/
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)

theorem pulse_swap (k : Socket K) : pulse k.swap = - pulse k := by
  ext a; simp only [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  split_ifs <;> decide

theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega

theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl

theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩

variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}

theorem emits_pulse {f : X → Socket K}
    (hf : (c.prod c).Easy w S k f) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (k+k) (fun x => pulse (f x)) :=
  Codec.Emits.add
    (.single hf (.const 1) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
    (.single (hf.snd.prod hf.fst) (.const (-1)) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)

theorem emits_socketCharge {sock : X → Port → Socket K}
    (hs : ∀ p, (c.prod c).Easy w S k (fun x => sock x p)) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (4*(k+k)) (socketCharge sock) := by
  simpa only [Fintype.card_fin] using! Codec.Emits.sum (fun p => emits_pulse (hs p) hk)

/-! ## Sparsity across groups -/

theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]

private theorem sum_zero_of_flip {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g : D → D} (hg : Function.Involutive g)
    (h : ∀ d, f (g d) = - f d) :
    ∑ d, f d = 0 := by
  have he : -(∑ d, f d) = ∑ d, f d := by
    simp_rw [← Finset.sum_neg_distrib, ← h]
    exact Equiv.sum_comp (Function.Involutive.toPerm g hg) f
  ext a
  have := congrFun he a
  rw [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  omega

variable {V Y : Type} [Finite K] [Finite V] {G : Map V}

theorem load_pulse (a : Socket K) : load (pulse a) ≤ 2 :=
  (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))

theorem socketCharge_sparse [Fintype Y] {sock : X → Port → Socket K}
    {f : V → X} (key : X → Y) (h : G.Match (onPorts sock f)) :
    (∑ y, load ((((Multiset.tab f).filter (fun x => key x = y)).map
      (socketCharge sock)).sum)) ≤
      Nat.card {d : Dart V // key (f d.1) ≠ key (f (G.flip d).1)} * 2 := by
  let := Fintype.ofFinite V
  let q (d : Dart V) := key (f d.1)
  let m (d : Dart V) := pulse (onPorts sock f d)
  have hm (d : Dart V) : m (G.flip d) = -m d := by
    unfold m; rw [h d, pulse_swap]
  let tail (d : Dart V) := if q d ≠ q (G.flip d) then m d else 0
  have cyc (y : Y) :
      ((((Multiset.tab f).filter (fun x => key x = y)).map
        (socketCharge sock)).sum) = ∑ d, if q d = y then tail d else 0 := by
    calc
      _ = ∑ d, if q d = y then m d else 0 := by
        rw [sum_filter_post, Multiset.map_tab, Multiset.sum_tab, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : key (f v) = y <;> simp [q, hv]
        rfl
      _ = _ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        apply sum_zero_of_flip _ G.involutive
        intro d
        by_cases e : q d = q (G.flip d)
        · by_cases a : q (G.flip d) = y <;> simp [tail, e, a, hm]
        · simp [tail, e, Ne.symm e]
  simp_rw [cyc]
  refine (Finset.sum_le_sum (fun _ _ => load_finset_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d, if q d ≠ q (G.flip d) then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.sum_eq_single_of_mem (q d) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
        unfold tail
        split
        · exact load_pulse _
        · exact load_zero.le
      · intro y _ hy
        rw [ite_eq_right (Ne.symm hy), load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoom
section

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

structure Loom (s : Scale) where
  /-- Vertex label alphabet. -/
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  /-- Charge dimensions (a small type). -/
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1

namespace Loom

instance {s : Scale} (t : Loom s) : Finite t.R := finite t
instance {s : Scale} (t : Loom s) : Finite t.D := finiteD t

variable {s : Scale} (L : Loom s) {V : Type}

def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)

def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f

def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)

structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0

structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m

abbrev Config (x : s.Input) := {m // L.Valid x m}

instance (x : s.Input) : Finite (L.Config x) :=
  Multiset.finite_of_cardBound s.loomCap (fun _ h => h.size)

def term (m : Multiset L.R) : ℝ :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod

def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val

structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)

def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames

namespace CutParams

variable {L} (P : CutParams L)

abbrev Alphabet := P.sep.alphabet

abbrev Color := L.R × P.Alphabet

def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))

abbrev Row := {e : Env P.Color // P.good e}

def base (r : P.Row) : L.R := r.val.self.1

def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2

def sock (r : P.Row) := r.val.sock

end CutParams
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)

/-- One charge in each direction to enforce equality. -/
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)

def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)

namespace CutParams

variable {L} (P : CutParams L)

abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key

end CutParams

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]

theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]

theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp

namespace CutParams

variable {L} (P : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl

theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl

theorem soup_term (m : Multiset P.Row) :
    P.soup.term m = L.term (m.map P.base) := by
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl

theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩

/-! ## Correspondence of configurations -/

def label (r : P.Row) : P.Alphabet := r.val.self.2

def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)

variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}

theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩

variable {x : s.Input}

theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩

def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩

theorem lift_neat (P : CutParams L) [Finite V]
    (h : L.Neat G f) (hchecks : L.Checks x (Multiset.tab f)) :
    ∃ r : V → P.Row,
      ((Multiset.tab r).map P.base = Multiset.tab f) ∧
      P.soup.Valid x (Multiset.tab r) ∧ G.Match (onPorts P.sock r) ∧
      Cut G (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      ∀ m, P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  have hn : Function.Injective (P.name ∘ f) := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid G _ hn
  let r (v : V) : P.Row :=
    ⟨G.env (fun u => (f u, c u)) v, h.woven v, hc v⟩
  have hr : G.Match (onPorts P.sock r) := Map.match_env_of G (fun u => (f u, c u))
  have hb : (Multiset.tab r).map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, ?_, hr, P.sep.cut G _ hn c hc, ?_⟩
  · rw [P.soup_valid_iff, hb]
    exact ⟨hchecks, bal_tab.mpr ⟨G, hr⟩⟩
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp ((P.soup_valid_iff ..).mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc (v : V) : P.label (g v) = c v := congrFun (huniq _ hc') v
  congr 1
  funext v
  exact Subtype.ext (by simp only [he, hgc]; rfl)

variable (P)

theorem bijective_flatten (hL : L.Regular) (x : s.Input) :
    Function.Bijective (P.flatten (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨m,hm⟩
  obtain ⟨W,_,g,H,rfl,h⟩ := hL _ _ hm
  obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
  exact ⟨⟨_,hv⟩, Subtype.ext hb, fun m' hm' =>
    Subtype.ext (hu _ m'.property (congrArg Subtype.val hm'))⟩

theorem soup_val (hL : L.Regular) (x : s.Input) :
    P.soup.val x = L.val x := by
  simp only [Soup.val, val, P.soup_term]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hL x))
    (f := fun m => L.term m.val)

end CutParams

/-! ## Sparsity -/

theorem sum_key_load_le {Y K C : Type} [Finite C] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → C → ℤ) :
    (∑ k, load (((m.filter fun y => key y = k).map q).sum)) ≤ (m.map (load ∘ q)).sum := by
  refine (Finset.sum_le_sum (fun k _ => load_multiset_sum_le ..)).trans ?_
  simp_rw [sum_filter_post]
  rw [← Multiset.sum_map_sum]
  simp

theorem money_sparse {x : s.Input} {m : Multiset L.R} (hm : L.Inputs x m) :
    (m.map (load ∘ L.money)).sum ≤ s.N * 2 := by
  calc
    _ ≤ (m.map (fun r => if L.mark r then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      · exact (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
      · simp [ticket, load_zero]
    _ = (m.filter fun r => L.mark r).card * 2 := by
      rw [← sum_filter_post]
      simp
    _ = _ := by
      rw [← Multiset.card_map L.label, hm, Multiset.card_tab]
      simp [Scale.pid, Scale.N]

namespace CutParams

variable {L} (P : CutParams L) [Finite V] {x : s.Input}

theorem sparsity_le {G : Map V} {r : V → P.Row}
    (hg : G.Match (onPorts P.sock r)) (hconn : G.Preconn)
    (hv : P.soup.Valid x (Multiset.tab r)) :
    P.soup.sparsity (Multiset.tab r) ≤
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s.N * 2 + G.cross (P.key ∘ r) * 2) := by
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money k := load (((g k).map (L.money ∘ P.base)).sum)
  let socket k := load (((g k).map (socketCharge P.sock)).sum)
  let active (k : P.soup.Key) := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have hmoney : ∑ k, money k ≤ s.N * 2 := by
    have h := L.money_sparse (flatten_valid hv).inputs
    rw [Multiset.map_map] at h
    exact (sum_key_load_le m P.key (L.money ∘ P.base)).trans h
  have hsocket : ∑ k, socket k ≤ _ := socketCharge_sparse P.key hg
  have hactive : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D) := by
    calc
      _ = Nat.card (Set.range q) * (1 + Nat.card L.D) := by
        unfold active
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        change _ = Nat.card {k // k ∈ Set.range q}
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one hconn _)
  refine le_trans ?_ (Nat.add_le_add hactive (Nat.add_le_add hmoney hsocket))
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  change @ite _ (g k = 0) ?_ 0 1 + load (P.soup.charges (g k)) ≤ _
  split
  next h =>
    rw [h]
    simp [Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp only [Multiset.mem_filter] at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active k = 1 + Nat.card L.D := ite_eq_left ⟨v,hk⟩
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    change 1 + (money k + (?_ + socket k)) ≤ _
    calc
      _ ≤ 1 + (money k + (Nat.card L.D + socket k)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (load_le_card _) le_rfl))
      _ = _ := by ac_rfl

theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} (hv : P.soup.Valid x m) :
    P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
    ∀ k, (P.soup.group m k).card ≤ s.mesoSize := by
  have raw := flatten_valid hv
  obtain ⟨W, _, f, G, he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  · have hsize : Nat.card W ≤ s.loomCap := (Multiset.card_tab f ▸ raw.size)
    have hc : G.cross (P.key ∘ r) ≤ s.N * s.B (peak - 3*gap/2) := by
      apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
      refine (cut.bound _ h.sparse).trans ?_
      exact (Nat.le_trans (BoundCore.R_add s true (Nat.card W) (s.mesoSize * (s.N * s.L)) ⟨1,(((10^200)^5) +
          10^20),0,1⟩ 1 1 (BoundCore.R_trans true (Nat.card W) s.loomCap (BoundCore.v s ⟨1,(((10^200)^5)
          + 10^20),0,1⟩) hsize (by
            exact BoundCore.R_mul s true s.N (s.B (peak + 10 ^ 20)) ⟨1,0,0,1⟩ ⟨0,(((10^200)^5) + 10^20),0,1⟩
              (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
              true (s.B (peak + 10 ^ 20)) (BoundCore.v s ⟨0,(((10^200)^5) + 10^20),0,1⟩) (BoundCore.v_B
              s (((10^200)^5) + 10^20))))) (BoundCore.R_trans true (s.mesoSize * (s.N * s.L)) (BoundCore.v
          s ⟨1,(((10^200)^4*10^150) + 10^6),0,1⟩) (BoundCore.v s ⟨1,(((10^200)^5) + 10^20),0,1⟩) (by
            exact BoundCore.R_mul s true s.mesoSize (s.N * s.L) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨1,1000000,0,1⟩
              (BoundCore.R_of_eq true (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 150)) (BoundCore.v
              s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^150)))) (by
                exact BoundCore.R_mul s true s.N s.L ⟨1,0,0,1⟩ ⟨0,1000000,0,1⟩ (BoundCore.R_of_eq true
                  s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B 1000000)
                  (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)))) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨1,(((10^200)^4*10^150) + 10^6),0,1⟩ ⟨1,(((10^200)^5) + 10^20),0,1⟩ (by decide +kernel)))))
          (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨1,(((10^200)^5) + 10^20),0,2⟩ ⟨1,(((10^200)^5)
          + 5*((10^200)^4*10^99)),0,1⟩ (by decide +kernel))) (by
            exact BoundCore.R_mul s false s.mesoShrink (s.N * s.B (peak - 3 * gap / 2)) ⟨0,(2*((10^200)^4*10^100)),0,1⟩
              ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
              (BoundCore.R_of_eq false (s.B (2 * gap)) (BoundCore.v s ⟨0,(2*((10^200)^4*10^100)),0,1⟩)
              (BoundCore.v_B s (2*((10^200)^4*10^100)))) (by
                exact BoundCore.R_mul s false s.N (s.B (peak - 3 * gap / 2)) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
                  (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                  false (s.B (peak - 3 * gap / 2)) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
                  (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99))))))))
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    exact (Nat.le_trans (BoundCore.R_add s true ((G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D)) (s.N * 2
        + G.cross (P.key ∘ r) * 2) ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)
        + 1),0,4⟩ 4 1 (by
          exact BoundCore.R_mul s true (G.cross (P.key ∘ r) + 1) (1 + Nat.card L.D) ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,2⟩
            ⟨0,1,0,2⟩ (BoundCore.R_add s true (G.cross (P.key ∘ r)) 1 ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
            1 1 (BoundCore.R_trans true (G.cross (P.key ∘ r)) (s.N * s.B (peak - 3 * gap / 2)) (BoundCore.v
            s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
            hc (by
              exact BoundCore.R_mul s true s.N (s.B (peak - 3 * gap / 2)) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
                (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                true (s.B (peak - 3 * gap / 2)) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
                (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99))))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
            (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
            (by decide +kernel))))) (BoundCore.R_add s true 1 (Nat.card L.D) ⟨0,1,0,1⟩ 1 1 (BoundCore.R_trans
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩
            (by decide +kernel)))) (BoundCore.R_trans true (Nat.card L.D) (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩)
            hd (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))))) (BoundCore.R_trans
        true (s.N * 2 + G.cross (P.key ∘ r) * 2) (BoundCore.v s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,3⟩)
        (BoundCore.v s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)
        + 1),0,1⟩) (BoundCore.R_add s true (s.N * 2) (G.cross (P.key ∘ r) * 2) ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
        1 2 (BoundCore.R_trans true (s.N * 2) (BoundCore.v s ⟨1,0,0,2⟩) (BoundCore.v s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
        (by
          exact BoundCore.R_mul s true s.N 2 ⟨1,0,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (BoundCore.v
            s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
            s 2))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨1,0,0,2⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (G.cross (P.key ∘ r)) 2 ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
            ⟨0,0,0,2⟩ (BoundCore.R_trans true (G.cross (P.key ∘ r)) (s.N * s.B (peak - 3 * gap / 2)) (BoundCore.v
            s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
            hc (by
              exact BoundCore.R_mul s true s.N (s.B (peak - 3 * gap / 2)) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩
                (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                true (s.B (peak - 3 * gap / 2)) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,1⟩)
                (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99))))))
            (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)),0,3⟩
        ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)
        + 1),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999985*((10^200)^4*10^99)
        + 1),0,5⟩ ⟨1,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩ (by decide +kernel))) (by
          exact BoundCore.R_mul s false s.N (s.B (peak - gap)) ⟨1,0,0,1⟩ ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩
            (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
            false (s.B (peak - gap)) (BoundCore.v s ⟨0,((10^100 - 1)*((10^200)^4*10^100)),0,1⟩) (BoundCore.v_B
            s ((10^100 - 1)*((10^200)^4*10^100)))))))
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k

set_option maxRecDepth 5000 in
theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2

end CutParams
end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseASpeed
section

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast (s.mesoWidth) (s.loomBudget)
  test : Test (s.mesoWidth) row.env.src (s.loomBudget) L.test
  mark : Bit (s.mesoWidth) row.src (s.loomBudget) L.mark
  label : (Soup.inputCodec s).Easy (s.mesoWidth) row.src (s.loomBudget) L.label
  weight : Digits (s.mesoWidth) row.src (s.loomBudget) L.weight
  exp : Digits (s.mesoWidth) row.src (s.loomBudget) L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^(s.loomBudget)
  charge (d) : Digits (s.mesoWidth) row.src (s.loomBudget) (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^(s.loomBudget)

variable {L : Loom s} {row : Codec L.R}

private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast (s.mesoWidth) (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy (s.mesoWidth) src 0 id := .id _
  have first : row.env.Easy (s.mesoWidth) src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy (s.mesoWidth) src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact (Nat.le_trans (BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget
        + s.mesoBudget + 1)) 1 ⟨0,(10^100),0,19⟩ 19 1 (BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget
        + 1) + 24) (s.loomBudget + s.mesoBudget + 1) ⟨0,(10^100),0,16⟩ 16 3 (BoundCore.R_add s true (5
        * (s.loomBudget + s.mesoBudget + 1)) 24 ⟨0,(10^100),0,15⟩ 15 1 (by
          exact BoundCore.R_mul s true 5 (s.loomBudget + s.mesoBudget + 1) ⟨0,0,0,5⟩ ⟨0,(10^100),0,3⟩
            (BoundCore.R_of_eq true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (BoundCore.R_add
            s true (s.loomBudget + s.mesoBudget) 1 ⟨0,(10^100),0,2⟩ 2 1 (BoundCore.R_add s true s.loomBudget
            s.mesoBudget ⟨0,(10^100),0,1⟩ 1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s ⟨0,(10^20),0,1⟩)
            (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩)
            (BoundCore.v_B s (10^20))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,1⟩ ⟨0,(10^100),0,1⟩
            (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s ⟨0,(10^100),0,1⟩)
            (BoundCore.v_B s (10^100)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
            s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s
            1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))))
        (BoundCore.R_trans true 24 (BoundCore.v s ⟨0,0,0,24⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq
        true 24 (BoundCore.v s ⟨0,0,0,24⟩) (BoundCore.v_lit s 24)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,24⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (s.loomBudget +
        s.mesoBudget) 1 ⟨0,(10^100),0,2⟩ 2 1 (BoundCore.R_add s true s.loomBudget s.mesoBudget ⟨0,(10^100),0,1⟩
        1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩)
        (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20)))
        (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
        true (s.B (10 ^ 100)) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.v_B s (10^100)))) (BoundCore.R_trans
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩
        (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(10^100),0,20⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^
        200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit (s.mesoWidth) S (s.loomBudget) b) (ha : (Soup.inputCodec s).Easy (s.mesoWidth) S (s.loomBudget) a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits (s.mesoWidth) S ((s.loomBudget)+1+((s.loomBudget)+1)) (fun x => ticket (v (b x)) (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy (s.mesoWidth) S ((s.loomBudget)+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^((s.loomBudget)+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1)) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B 1000) (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.v_B s 1000))))).trans
    (le_max_right ..)))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (tiny L.D).len 1 ⟨0,1,0,1⟩ 1 1 (BoundCore.R_trans true (tiny
        L.D).len (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) len (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s
        ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
        s ⟨0,1,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,1,0,2⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false
        (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B
      s (10^20))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,1⟩ ⟨0,(10^200),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
      (BoundCore.v_B s (10^200)))))
  have input : rowC.Easy (s.mesoWidth) rowC.src 0 id := .id _
  have self : color.env.Easy (s.mesoWidth) rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy (s.mesoWidth) rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 100)) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.v_B
          s (10^100))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^100),0,1⟩ ⟨0,(10^200),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
          (BoundCore.v_B s (10^200))))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact (Nat.le_trans (by
          exact BoundCore.R_mul s true (Nat.clog 2 s.mesoNames + 3) 3 ⟨0,(10^20),0,2⟩ ⟨0,0,0,3⟩ (BoundCore.R_add
            s true (Nat.clog 2 s.mesoNames) 3 ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_trans true (Nat.clog 2
            s.mesoNames) s.loomBudget (BoundCore.v s ⟨0,(10^20),0,1⟩) clog (BoundCore.R_of_eq true (s.B
            (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20)))) (BoundCore.R_trans
            true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.R_of_eq true 3
            (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩
            ⟨0,(10^20),0,1⟩ (by decide +kernel))))) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩)
            (BoundCore.v_lit s 3))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,6⟩
        ⟨0,(10^200),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v
        s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (1 + (s.L + 1 + 1)) 1 ⟨0,1000000,0,4⟩ 4 1 (BoundCore.R_add
          s true 1 (s.L + 1 + 1) ⟨0,1000000,0,1⟩ 1 3 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))
          (BoundCore.R_add s true (s.L + 1) 1 ⟨0,1000000,0,2⟩ 2 1 (BoundCore.R_add s true s.L 1 ⟨0,1000000,0,1⟩
          1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,1000000,0,5⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^
          20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget +
        s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5))) 5 ⟨0,(10^100),0,114⟩
        114 1 (by
          exact BoundCore.R_mul s true 3 (s.loomBudget + (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget
            + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) ⟨0,0,0,3⟩ ⟨0,(10^100),0,38⟩
            (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add
            s true s.loomBudget (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget
            + s.mesoBudget + 1 + 3 + 1) + 1)) + 5) ⟨0,(10^100),0,1⟩ 1 37 (BoundCore.R_trans true s.loomBudget
            (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true (s.B
            (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,(10^20),0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (3 * (s.loomBudget
            + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)))
            5 ⟨0,(10^100),0,36⟩ 36 1 (by
              exact BoundCore.R_mul s true 3 (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1
                + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) ⟨0,0,0,3⟩ ⟨0,(10^100),0,12⟩ (BoundCore.R_of_eq
                true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add s true s.loomBudget
                (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) +
                1) ⟨0,(10^100),0,1⟩ 1 11 (BoundCore.R_trans true s.loomBudget (BoundCore.v s ⟨0,(10^20),0,1⟩)
                (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 20)) (BoundCore.v
                s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,1⟩
                ⟨0,(10^100),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (s.loomBudget + s.mesoBudget
                + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1)) 1 ⟨0,(10^100),0,10⟩ 10 1 (BoundCore.R_add
                s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1) (s.loomBudget + s.mesoBudget + 1 + 3
                + 1) ⟨0,(10^100),0,5⟩ 5 5 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3)
                1 ⟨0,(10^100),0,4⟩ 4 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1) 3 ⟨0,(10^100),0,3⟩
                3 1 (BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 ⟨0,(10^100),0,2⟩ 2 1 (BoundCore.R_add
                s true s.loomBudget s.mesoBudget ⟨0,(10^100),0,1⟩ 1 1 (BoundCore.R_trans true s.loomBudget
                (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true
                (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (Nat.le_of_lt
                (BoundCore.lt_of_dom s ⟨0,(10^20),0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
                true (s.B (10 ^ 100)) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.v_B s (10^100)))) (BoundCore.R_trans
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true
                1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 3 (BoundCore.v
                s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s
                ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(10^100),0,1⟩
                (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
                s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
                s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel)))))
                (BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 ⟨0,(10^100),0,4⟩ 4 1 (BoundCore.R_add
                s true (s.loomBudget + s.mesoBudget + 1) 3 ⟨0,(10^100),0,3⟩ 3 1 (BoundCore.R_add s true
                (s.loomBudget + s.mesoBudget) 1 ⟨0,(10^100),0,2⟩ 2 1 (BoundCore.R_add s true s.loomBudget
                s.mesoBudget ⟨0,(10^100),0,1⟩ 1 1 (BoundCore.R_trans true s.loomBudget (BoundCore.v s
                ⟨0,(10^20),0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 20))
                (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,(10^20),0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B
                (10 ^ 100)) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.v_B s (10^100)))) (BoundCore.R_trans
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true
                1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 3 (BoundCore.v
                s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s
                ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(10^100),0,1⟩
                (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
                s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
                s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))))
                (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,0,0,1⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 5 (BoundCore.v
            s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq true 5 (BoundCore.v s ⟨0,0,0,5⟩)
            (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩ ⟨0,(10^100),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v s ⟨0,(10^100),0,1⟩) (BoundCore.R_of_eq
        true 5 (BoundCore.v s ⟨0,0,0,5⟩) (BoundCore.v_lit s 5)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,5⟩
        ⟨0,(10^100),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^100),0,115⟩
        ⟨0,(10^200),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v
        s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact (Nat.le_trans (BoundCore.R_trans true (Nat.card L.D) (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) h.dim (BoundCore.R_of_eq
            true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,1,0,1⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 20))
            (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.loomBudget + 1 + (s.loomBudget + 1)) (s.loomBudget + 4
        * (1 + 1)) ⟨0,(10^20),0,4⟩ 4 2 (BoundCore.R_add s true (s.loomBudget + 1) (s.loomBudget + 1) ⟨0,(10^20),0,2⟩
        2 2 (BoundCore.R_add s true s.loomBudget 1 ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10
        ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel)))))
        (BoundCore.R_add s true s.loomBudget 1 ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^
        20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))))))
        (BoundCore.R_add s true s.loomBudget (4 * (1 + 1)) ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_of_eq true
        (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (BoundCore.R_trans
        true (4 * (1 + 1)) (BoundCore.v s ⟨0,0,0,8⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (by
          exact BoundCore.R_mul s true 4 (1 + 1) ⟨0,0,0,4⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true 4 (BoundCore.v
            s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (BoundCore.R_add s true 1 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,8⟩ ⟨0,(10^20),0,1⟩
        (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,6⟩ ⟨0,(10^200),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
        (BoundCore.v_B s (10^200))))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact (Nat.le_trans (BoundCore.R_add s true (s.loomBudget + 1) (s.loomBudget + 1) ⟨0,(10^20),0,2⟩ 2 2
          (BoundCore.R_add s true s.loomBudget 1 ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10
          ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (BoundCore.R_trans true 1
          (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩
          (by decide +kernel))))) (BoundCore.R_add s true s.loomBudget 1 ⟨0,(10^20),0,1⟩ 1 1 (BoundCore.R_of_eq
          true (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩
          (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^20),0,4⟩
          ⟨0,(10^200),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200)) (BoundCore.v
          s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))))

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows
section

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

variable {s : Scale}

/-- Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]

def Anchor (t : E.Tile) := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl

theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this

private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl

theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _

/-- Sum restricted to one position, e.g. to anchors. -/
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => ite_eq_right fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)

/-- Read sums of anchor quantities, e.g., number of slots, hot exponent,
or net charge at any coordinate. -/
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def vote (z a : Bool) : ℤ := if z = a then 1 else 0

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    simp only [Jobs.total_apply,
      Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp

/-! ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl

theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp

theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal

theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total_apply, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]

theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩

/-- Decoding from the decorated rows.

1. Read the worker's records and use root count and socket balance to get a kit execution.
2. Each terminal is present once, so read a unique packet per slot.
3. The exposed bits agree with the packet encoding by the token inequalities.
-/
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

end
end
end
