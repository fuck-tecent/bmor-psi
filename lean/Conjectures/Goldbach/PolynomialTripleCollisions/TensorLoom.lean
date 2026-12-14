import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCore
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorDisk
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorGrammar
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorScript
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoom.lean
section TensorSourceDiagonalPhaseALoom
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseALoom0 : ℕ := (2*((10^90)^10))
private def gradePhaseALoom1 : ℕ := (((10^95)^10))
private def gradePhaseALoom2 : ℕ := (((10^95)^10) + 1000000)
private def gradePhaseALoom3 : ℕ := ((10^101 - 15)*((10^89)^10 * 10^9))
private def gradePhaseALoom4 : ℕ := ((10^101 - 15)*((10^89)^10 * 10^9) + 1)
private def gradePhaseALoom5 : ℕ := ((10^100 - 1)*((10^90)^10))
private def gradePhaseALoom6 : ℕ := (((10^100)^10) + (10^20))
private def gradePhaseALoom7 : ℕ := (((10^100)^10) + (5*((10^89)^10 * 10^9)))

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

structure Loom (s : Scale) where

  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool

  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1

namespace Loom

instance tensorLoomfinite {s : Scale} (x : Loom s) : Finite x.R := x.finite
instance tensorLoomfiniteD {s : Scale} (x : Loom s) : Finite x.D := x.finiteD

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
      exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseALoom6,0,2⟩) _
          (R_add s true _ _ ⟨1,gradePhaseALoom6,0,1⟩ 1 1
            (R_trans true _ _ _ (hsize)
              (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseALoom6,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseALoom6))))
            (R_trans true _ _ _
              (R_mul s true _ _ ⟨0,gradePhaseALoom1,0,1⟩ ⟨1,1000000,0,1⟩ (R_of_eq true _ _ (v_B s gradePhaseALoom1))
                (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s 1000000))))
              (Nat.le_of_lt
                (lt_of_dom s ⟨1,gradePhaseALoom2,0,1⟩ ⟨1,gradePhaseALoom6,0,1⟩ rfl))))
          (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseALoom6,0,2⟩) (BoundCore.v s ⟨1,gradePhaseALoom7,0,1⟩) _
            (Nat.le_of_lt
              (lt_of_dom s ⟨1,gradePhaseALoom6,0,2⟩ ⟨1,gradePhaseALoom7,0,1⟩ rfl))
            (R_mul s false _ _ ⟨0,gradePhaseALoom0,0,1⟩ ⟨1,gradePhaseALoom3,0,1⟩ (R_of_eq false _ _ (v_B s gradePhaseALoom0))
              (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseALoom3,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseALoom3))))))
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseALoom4,0,5⟩) _
        (R_add s true _ _ ⟨1,gradePhaseALoom4,0,4⟩ 4 1
          (R_mul s true _ _ ⟨1,gradePhaseALoom3,0,2⟩ ⟨0,1,0,2⟩
            (R_add s true _ _ ⟨1,gradePhaseALoom3,0,1⟩ 1 1
              (R_trans true _ _ _ (hc)
                (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseALoom3,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseALoom3))))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨1,gradePhaseALoom3,0,1⟩ rfl))))
            (R_add s true _ _ ⟨0,1,0,1⟩ 1 1
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ rfl))) (R_trans true _ _ _ (hd) (R_of_eq true _ _ (v_B s 1)))))
          (R_trans true _ _ _
            (R_add s true _ _ ⟨1,gradePhaseALoom3,0,1⟩ 1 2
              (R_trans true _ _ _
                (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_lit s 2)))
                (Nat.le_of_lt (lt_of_dom s ⟨1,0,0,2⟩ ⟨1,gradePhaseALoom3,0,1⟩ rfl)))
              (R_mul s true _ _ ⟨1,gradePhaseALoom3,0,1⟩ ⟨0,0,0,2⟩
                (R_trans true _ _ _ (hc)
                  (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseALoom3,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseALoom3)))) (R_of_eq true _ _ (v_lit s 2))))
            (Nat.le_of_lt
              (lt_of_dom s ⟨1,gradePhaseALoom3,0,3⟩ ⟨1,gradePhaseALoom4,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseALoom4,0,5⟩) (BoundCore.v s ⟨1,gradePhaseALoom5,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨1,gradePhaseALoom4,0,5⟩ ⟨1,gradePhaseALoom5,0,1⟩ rfl))
          (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseALoom5,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseALoom5)))))
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k

theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2

end CutParams
end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end TensorSourceDiagonalPhaseALoom

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseABus.lean
section TensorSourceDiagonalPhaseABus
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Scale

variable (s : Scale)

abbrev headerLen := s.headerCodec.len

abbrev arity := s.headerLen + s.L*s.n

def headerBit (h : s.Header) (i : Fin s.headerLen) : Bool :=
  s.headerCodec.val h ((Finite.equivFin _).symm i)

def early (i : Fin s.headerLen) : Fin s.arity :=
  Fin.castAdd _ i

abbrev cable (i : Fin s.L) (j : Fin s.n) : Fin s.arity :=
  s.cableTerm s.headerLen i j

def ask (u : s.Invoc) : Fin s.arity → Bool :=
  Fin.addCases (s.headerBit u.1)
    (fun t => u.2 (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)

@[simp] theorem ask_early (u : s.Invoc) (i : Fin s.headerLen) :
    s.ask u (s.early i) = s.headerBit u.1 i := by
  simp [ask, early]

@[simp] theorem ask_cable (u : s.Invoc) (i : Fin s.L) (j : Fin s.n) :
    s.ask u (s.cable i j) = u.2 i j := by
  rw [ask, cable, cableTerm, Fin.addCases_right, Equiv.symm_apply_apply]

theorem terminal_cases (t : Fin s.arity) :
    (∃ a, t = s.early a) ∨ ∃ i j, t = s.cable i j := by
  refine Fin.addCases (fun a => .inl ⟨a,rfl⟩) (fun b => .inr ?_) t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨i,j,rfl⟩

theorem ask_inj : Function.Injective s.ask := by
  intro x y h
  apply Prod.ext
  · apply s.headerCodec.inj
    funext i
    obtain ⟨a,rfl⟩ := (Finite.equivFin _).symm.surjective i
    exact (s.ask_early x a).symm.trans ((congrFun h (s.early a)).trans (s.ask_early y a))
  · funext i j
    simpa using congrFun h (s.cable i j)

abbrev Call := s.Pin × s.Wiring

def header (x : s.Input) (c : s.Call) (p : s.pid) : s.Header :=
  (p, x p, c.1)

def invoke (x : s.Input) (c : s.Call) (p : s.pid) : s.Invoc :=
  (s.header x c p, c.2.val p)

def query (x : s.Input) (c : s.Call) (p : s.pid) : Fin s.arity → Bool :=
  s.ask (s.invoke x c p)

def origin : s.pid := fun _ => false

theorem query_inj (x : s.Input) : Function.Injective (s.query x) := by
  intro c d h
  have h' (p : s.pid) : s.invoke x c p = s.invoke x d p := s.ask_inj (congrFun h p)
  apply Prod.ext
  · exact congrArg (fun u => u.1.2.2) (h' s.origin)
  · exact Subtype.ext (funext fun p => congrArg Prod.snd (h' p))

def shift (i : s.Pin) : ℤ := -(i.val : ℤ)

theorem shift_nonpos (i : s.Pin) : s.shift i ≤ 0 := by simp [shift]

end Scale

structure Bus (s : Scale) where
  D : Type
  [finite : Finite D]
  kit : Kit s.arity D
  gate : CostGate D

namespace Bus

instance tensorBusfinite {s : Scale} (x : Bus s) : Finite x.D := x.finite

variable {s : Scale} (B : Bus s)

abbrev Record := s.Header × B.kit.R

def root : Fin s.arity := ⟨0,B.kit.pos⟩

def marked (t : B.kit.R) : Bool :=
  decide (B.kit.terminal t = some B.root)

theorem marked_iff (t : B.kit.R) : B.marked t = true ↔ B.kit.terminal t = some B.root :=
  decide_eq_true_iff

def bonus {α : Type} [Zero α] (f : s.Pin → α) (r : B.Record) : α :=
  if B.marked r.2 ∧ r.1.1 = s.origin then f r.1.2.2 else 0

def offset (i : s.Pin) (d : B.D) :=
  B.gate.slope d * s.shift i - B.gate.limit d

def Preamble (r : B.Record) : Prop :=
  ∀ a, B.kit.terminal r.2 = some (s.early a) → B.kit.bit r.2 = s.headerBit r.1 a

def Slot (d : Dart B.kit.R) (i : Fin s.L) (j : Fin s.n) : Prop :=
  B.kit.terminal d.1 = some (s.cable i j) ∧ d.2 = 0

def Fits (d d' : Dart B.kit.R) : Prop :=
  B.kit.sock d'.1 d'.2 = (B.kit.sock d.1 d.2).swap

def Internal (d d' : Dart B.kit.R) : Prop :=
  (¬∃ i j, B.Slot d i j) ∧ B.Fits d d'

def Bridge (d d' : Dart B.kit.R) (i : Fin s.L) : Prop :=
  (∃ j, B.Slot d i j ∧ B.Slot d' i j.rev) ∧
    B.kit.bit d.1 = B.kit.bit d'.1 ∧ B.Fits d d

abbrev forget (d : Dart B.Record) : Dart B.kit.R := (d.1.2, d.2)

def Linked (d d' : Dart B.Record) : Prop :=
  (B.Internal (B.forget d) (B.forget d') ∧ d'.1.1 = d.1.1) ∨
    ∃ i, B.Bridge (B.forget d) (B.forget d') i ∧
      d'.1.1.1 = s.neighbor d.1.1.1 i ∧
      d'.1.1.2.2 = d.1.1.2.2

abbrev loom : Loom s where
  R := B.Record
  test e := B.Preamble e.self ∧ ∀ u, B.Linked (e.self,u) (e.nbr u)
  mark r := B.marked r.2
  label r := (r.1.1, r.1.2.1)
  D := B.D
  charge r := B.kit.charge r.2 + B.bonus B.offset r
  exp r := B.bonus s.shift r + B.kit.charge r.2 B.gate.τ
  weight r := B.kit.wt r.2
  weight_bound _ := B.kit.cheap _

abbrev Deal (x : s.Input) :=
  Σ c : s.Call, ∀ p, B.kit.Cfg (s.query x c p)

variable {x : s.Input}

def records (t : B.Deal x) : Multiset B.Record :=
  ∑ p, (t.2 p).rows.map (Prod.mk (s.header x t.1 p))

def cost (t : B.Deal x) :=
  ∑ p, B.kit.cost (t.2 p).rows

def Accepted (t : B.Deal x) : Prop :=
  B.gate.Accept (s.shift t.1.1) (B.cost t)

def exponent (t : B.Deal x) :=
  B.gate.exponent (s.shift t.1.1) (B.cost t)

def Bounded : Prop :=
  ∀ x (t : B.Deal x), B.Accepted t →
    (∑ p, (t.2 p).rows.card) ≤ s.loomCap ∧
    -(s.D : ℤ) ≤ B.exponent t ∧ B.exponent t ≤ 0

private theorem mmap_sum {I A C : Type} (S : Finset I) (m : I → Multiset A) (f : A → C) :
    (∑ i ∈ S, m i).map f = ∑ i ∈ S, (m i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) _ _

private theorem filter_sum {I A : Type} (S : Finset I) (m : I → Multiset A)
    (p : A → Prop) [DecidablePred p] :
    (∑ i ∈ S, m i).filter p = ∑ i ∈ S, (m i).filter p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]

theorem records_rows (t : B.Deal x) (p : s.pid) :
    ((B.records t).filter fun r => r.1.1 = p).map Prod.snd = (t.2 p).rows := by
  rw [records, filter_sum, Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [Multiset.filter_map, Multiset.map_map]
    simp [Function.comp_def, Scale.header]
  · intro q _ h
    rw [Multiset.filter_map]
    simp [Function.comp_def, Scale.header, h]

theorem records_inj (x : s.Input) : Function.Injective (B.records (x := x)) := by
  intro t t' h
  have he (p) : (t.2 p).rows = (t'.2 p).rows := by
    rw [← B.records_rows, ← B.records_rows, h]
  have hcall : t.1 = t'.1 := by
    apply s.query_inj x
    funext p
    have h₁ := (t.2 p).valid
    have h₂ := (t'.2 p).valid
    rw [← he] at h₂
    have hne : (t.2 p).rows ≠ 0 := by
      intro h0
      simpa [h0, Knit.roots] using h₁.roots
    exact (Knit.existsUnique_valid h₁.bal h₁.roots.le hne).unique h₁ h₂
  rcases t with ⟨c,u⟩
  rcases t' with ⟨c',u'⟩
  change c = c' at hcall
  subst c'
  exact congrArg (Sigma.mk c) (funext fun p => Knit.Cfg.ext (he p))

theorem card_marked (m : Multiset B.kit.R) :
    (m.filter fun t => B.marked t).card = B.kit.roots m := by
  rw [Knit.roots, Multiset.count_map]
  exact congrArg _ (Multiset.filter_congr (fun t _ => (B.marked_iff t).trans eq_comm))

theorem marks (t : B.Deal x) {A : Type} (f : s.Header → A) :
    ((B.records t).filter fun r => B.marked r.2).map (fun r => f r.1) =
      Multiset.tab fun p => f (s.header x t.1 p) := by
  rw [records, filter_sum, mmap_sum, Multiset.tab_eq_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Multiset.filter_map, Multiset.map_map]
  change (((t.2 p).rows.filter fun r => B.marked r).map (fun _ => f (s.header x t.1 p))) = _
  simp [B.card_marked, (t.2 p).valid.roots]

theorem sum_bonus (t : B.Deal x) {A : Type} [AddCommMonoid A] (f : s.Pin → A) :
    ((B.records t).map (B.bonus f)).sum = f t.1.1 := by
  let g (h : s.Header) := if h.1 = s.origin then f h.2.2 else 0
  have : B.bonus f = (fun r => if B.marked r.2 then g r.1 else 0) := by
    funext r
    simp [bonus, g, ite_and]
  rw [this, ← sum_filter_post, B.marks, Multiset.sum_tab]
  simp [g, Scale.header]

theorem inputs (t : B.Deal x) : B.loom.Inputs x (B.records t) :=
  B.marks t (fun h => (h.1,h.2.1))

theorem sum_cost (t : B.Deal x) :
    ((B.records t).map (fun r => B.kit.charge r.2)).sum = B.cost t := by
  simp only [records, mmap_sum, Multiset.sum_sum, Multiset.map_map]
  rfl

theorem sum_exp (t : B.Deal x) :
    ((B.records t).map B.loom.exp).sum = B.exponent t := by
  simp only [loom]
  rw [Multiset.sum_map_add, B.sum_bonus, exponent, CostGate.exponent, ← B.sum_cost,
    Pi.multiset_sum_apply, Multiset.map_map]
  rfl

theorem accepted_iff (t : B.Deal x) :
    B.Accepted t ↔ ∀ d, ((B.records t).map B.loom.charge).sum d ≤ 0 := by
  simp only [Accepted, CostGate.Accept, loom]
  rw [Multiset.sum_map_add, B.sum_bonus, B.sum_cost]
  simp only [Pi.add_apply, offset, ← add_sub_assoc, sub_nonpos]

theorem checks_iff (hb : B.Bounded) (t : B.Deal x) :
    B.loom.Checks x (B.records t) ↔ B.Accepted t := by
  refine ⟨fun h => (B.accepted_iff _).mpr h.charges, fun h => ?_⟩
  obtain ⟨size,lo,hi⟩ := hb _ _ h
  rw [← B.sum_exp] at lo hi
  exact ⟨B.inputs t, (B.accepted_iff _).mp h, by simpa [records, Multiset.card_sum], lo, hi⟩

structure Correct : Prop where
  neat (x : s.Input) (t : B.Deal x) :
    ∃ (V : Type) (_ : Finite V) (f : V → B.Record) (G : Map V),
      Multiset.tab f = B.records t ∧ B.loom.Neat G f
  extract (x : s.Input) (m : Multiset B.Record) :
    B.loom.Valid x m → ∃ t : B.Deal x, B.records t = m

theorem regular (h : B.Correct) : B.loom.Regular := by
  intro x m hm
  obtain ⟨t,rfl⟩ := h.extract _ _ hm
  exact h.neat x t

theorem valid_iff (hb : B.Bounded) (h : B.Correct) (t : B.Deal x) :
    B.loom.Valid x (B.records t) ↔ B.Accepted t := by
  rw [← B.checks_iff hb]
  obtain ⟨V,_,f,G,hf,hg⟩ := h.neat x t
  exact ⟨Loom.Valid.toChecks, fun hc => ⟨hc, V, _, f, G, hf, hg.woven⟩⟩

theorem records_term (t : B.Deal x) :
    B.loom.term (B.records t) = (2 : ℝ) ^ B.exponent t *
      ((∏ p, B.kit.weight (t.2 p).rows : ℤ) : ℝ) := by
  rw [Loom.term, B.sum_exp, records, mmap_sum]
  simp only [Multiset.prod_sum, Multiset.map_map]
  rfl

theorem loom_val (hb : B.Bounded) (h : B.Correct) (x : s.Input) :
    B.loom.val x = ∑ c : s.Call,
      bundleValue (fun _ => B.kit) B.gate (s.query x c) (s.shift c.1) := by
  let g (t : {t : B.Deal x // B.Accepted t}) : B.loom.Config x :=
    ⟨B.records t.1, (B.valid_iff hb h _).mpr t.2⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ e => Subtype.ext (B.records_inj x (congrArg Subtype.val e))
    · rintro ⟨m,hm⟩
      obtain ⟨t,rfl⟩ := h.extract _ _ hm
      exact ⟨⟨t,(B.valid_iff hb h _).mp hm⟩, rfl⟩
  rw [Loom.val, ← finsum_comp_equiv (Equiv.ofBijective _ hg), finsum_eq_sum_of_fintype]
  calc
    _ = ∑ t : B.Deal x, if B.Accepted t then B.loom.term (B.records t) else 0 := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) (fun t => B.loom.term (B.records t))).symm
    _ = _ := by
      simp_rw [B.records_term]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro c _
      unfold bundleValue
      apply Finset.sum_congr
      · ext; simp
      · intros; rfl

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end TensorSourceDiagonalPhaseABus

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean
section TensorSourceDiagonalPhaseASpeed
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseASpeed0 : ℕ := (10^20)
private def gradePhaseASpeed1 : ℕ := (10^100)
private def gradePhaseASpeed2 : ℕ := (10^200)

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
    simp only [Nat.mul_zero, Nat.zero_add]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed1,0,20⟩) _
              (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,19⟩ 19 1
                (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,16⟩ 16 3
                  (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,15⟩ 15 1
                    (R_mul s true _ _ ⟨0,0,0,5⟩ ⟨0,gradePhaseASpeed1,0,3⟩ (R_of_eq true _ _ (v_lit s 5))
                      (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,2⟩ 2 1
                        (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,1⟩ 1 1
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                            (Nat.le_of_lt
                              (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseASpeed1)))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl)))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 24))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,24⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
                  (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,2⟩ 2 1
                    (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,1⟩ 1 1
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                        (Nat.le_of_lt
                          (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseASpeed1)))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed1,0,20⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed1,0,20⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2)))))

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
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1,0,1⟩) _ (R_of_eq true _ _ (v_B s 1))
              (@Nat.le_trans (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v s ⟨0,1000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000))))).trans
    (le_max_right ..)))).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1,0,2⟩) _
              (R_add s true _ _ ⟨0,1,0,1⟩ 1 1 (R_trans true _ _ _ (len) (R_of_eq true _ _ (v_B s 1)))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,1,0,2⟩) (BoundCore.v s ⟨0,gradePhaseASpeed0,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,2⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed0)))))

private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed0,0,1⟩) _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed0,0,1⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2))))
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
      rw [Nat.mul_zero, Nat.zero_add]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed1,0,1⟩) _ (R_of_eq true _ _ (v_B s gradePhaseASpeed1))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed1,0,1⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed1,0,1⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2)))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed0,0,6⟩) _
              (R_mul s true _ _ ⟨0,gradePhaseASpeed0,0,2⟩ ⟨0,0,0,3⟩
                (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,1⟩ 1 1
                  (R_trans true _ _ _ (clog) (R_of_eq true _ _ (v_B s gradePhaseASpeed0)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)))) (R_of_eq true _ _ (v_lit s 3)))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed0,0,6⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed0,0,6⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2)))))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000000,0,5⟩) _
              (R_add s true _ _ ⟨0,1000000,0,4⟩ 4 1
                (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 3
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))
                  (R_add s true _ _ ⟨0,1000000,0,2⟩ 2 1
                    (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,1000000,0,5⟩) (BoundCore.v s ⟨0,gradePhaseASpeed0,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,5⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed0)))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed1,0,115⟩) _
              (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,114⟩ 114 1
                (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseASpeed1,0,38⟩ (R_of_eq true _ _ (v_lit s 3))
                  (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,1⟩ 1 37
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                      (Nat.le_of_lt
                        (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl)))
                    (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,36⟩ 36 1
                      (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,gradePhaseASpeed1,0,12⟩ (R_of_eq true _ _ (v_lit s 3))
                        (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,1⟩ 1 11
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                            (Nat.le_of_lt
                              (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl)))
                          (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,10⟩ 10 1
                            (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,5⟩ 5 5
                              (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,4⟩ 4 1
                                (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,3⟩ 3 1
                                  (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,2⟩ 2 1
                                    (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,1⟩ 1 1
                                      (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                                        (Nat.le_of_lt
                                          (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseASpeed1)))
                                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
                              (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,4⟩ 4 1
                                (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,3⟩ 3 1
                                  (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,2⟩ 2 1
                                    (R_add s true _ _ ⟨0,gradePhaseASpeed1,0,1⟩ 1 1
                                      (R_trans true _ _ _ (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                                        (Nat.le_of_lt
                                          (lt_of_dom s ⟨0,gradePhaseASpeed0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseASpeed1)))
                                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
                                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3))
                                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
                                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl)))))
                            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                              (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 5))
                  (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,5⟩ ⟨0,gradePhaseASpeed1,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed1,0,115⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed1,0,115⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2)))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1,0,1⟩) _ (R_trans true _ _ _ (h.dim) (R_of_eq true _ _ (v_B s 1)))
              (@Nat.le_trans (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v s ⟨0,gradePhaseASpeed0,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed0)))))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed0,0,6⟩) _
              (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,4⟩ 4 2
                (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,2⟩ 2 2
                  (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl))))
                  (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)))))
                (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                  (R_trans true _ _ _
                    (R_mul s true _ _ ⟨0,0,0,4⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (v_lit s 4))
                      (R_add s true _ _ ⟨0,0,0,1⟩ 1 1 (R_of_eq true _ _ (v_lit s 1)) (R_of_eq true _ _ (v_lit s 1))))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,8⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed0,0,6⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed0,0,6⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2)))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseASpeed0,0,4⟩) _
              (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,2⟩ 2 2
                (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,gradePhaseASpeed0,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s gradePhaseASpeed0))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseASpeed0,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseASpeed0,0,4⟩) (BoundCore.v s ⟨0,gradePhaseASpeed2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseASpeed0,0,4⟩ ⟨0,gradePhaseASpeed2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseASpeed2)))))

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
end TensorSourceDiagonalPhaseASpeed
