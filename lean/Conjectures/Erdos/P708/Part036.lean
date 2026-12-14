import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Conjectures.Erdos.P708.Part005

-- John Tripodo, Apache-2.0. Modified for P708; see P708.lean.

-- DeepMind708Spec.lean
section
namespace Erdos708
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)
def HasProductCover (A : Finset ℕ) (start k : ℕ) : Prop :=
  ∃ B : Finset ℕ, B ⊆ window start (A.sup id) ∧ B.card ≤ k ∧
    (∏ a ∈ A, a) ∣ ∏ b ∈ B, b
def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) → ∀ start : ℕ,
    HasProductCover A start k
noncomputable def g (n : ℕ) : ℕ := sInf {k : ℕ | HasCoveringSize n k}
end Erdos708
end

-- DoubleCanonical.lean
section
namespace Erdos708.Double
open Finset
open scoped Classical
noncomputable def finTop (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.max' h else 0
theorem finTop_mem {S : Finset ℕ} (h : S.Nonempty) : finTop S ∈ S := by
  rw [finTop, dite_eq_left h]
  exact max'_mem S h
theorem le_finTop {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x ≤ finTop S := by
  rw [finTop, dite_eq_left ⟨x,hx⟩]
  exact le_max' S x hx
def highRows (A : Finset ℕ) := A.filter (fun a ↦ 3 ≤ a.primeFactors.card)
noncomputable def topOwner (a : ℕ) := finTop a.primeFactors
noncomputable def nextOwner (a : ℕ) := finTop (a.primeFactors.erase (topOwner a))
theorem high_top_mem {a : ℕ} (ha : 3 ≤ a.primeFactors.card) :
    topOwner a ∈ a.primeFactors :=
  finTop_mem (card_pos.mp (by omega))
theorem high_next_mem_erase {a : ℕ} (ha : 3 ≤ a.primeFactors.card) :
    nextOwner a ∈ a.primeFactors.erase (topOwner a) := by
  apply finTop_mem
  apply card_pos.mp
  have h := card_erase_add_one (high_top_mem ha)
  omega
noncomputable def canonicalOwner (i : ℕ × Bool) :=
  if i.2 then topOwner i.1 else nextOwner i.1
theorem high_owner_mem {i : ℕ × Bool} (hi : 3 ≤ i.1.primeFactors.card) :
    canonicalOwner i ∈ i.1.primeFactors := by
  cases hb : i.2 with
  | false => simpa [canonicalOwner,hb] using (mem_erase.mp (high_next_mem_erase hi)).2
  | true => simpa [canonicalOwner,hb] using high_top_mem hi
theorem high_owner_diff {a : ℕ} (h : 3 ≤ a.primeFactors.card) :
    canonicalOwner (a,false) ≠ canonicalOwner (a,true) := by
  simpa [canonicalOwner] using (mem_erase.mp (high_next_mem_erase h)).1
theorem high_owner_small {i : ℕ × Bool} {p : ℕ}
    (hp : p ∈ i.1.primeFactors \ {canonicalOwner (i.1,false), canonicalOwner (i.1,true)}) :
    p < canonicalOwner i := by
  obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hp
  have hn : p ≠ nextOwner i.1 ∧ p ≠ topOwner i.1 := by simpa [canonicalOwner] using hnot
  cases hb : i.2 with
  | false =>
    have h : p ≤ nextOwner i.1 := le_finTop (mem_erase.mpr ⟨hn.2,hmem⟩)
    simp only [canonicalOwner,hb, Bool.false_eq_true, ↓reduceIte]
    exact lt_of_le_of_ne h hn.1
  | true =>
    have h : p ≤ topOwner i.1 := le_finTop hmem
    simp only [canonicalOwner,hb, ↓reduceIte]
    exact lt_of_le_of_ne h hn.2
theorem highRows_subset (A : Finset ℕ) : highRows A ⊆ A :=
  filter_subset _ _
theorem not_high_rank {A : Finset ℕ} {a : ℕ} (ha : a ∈ A \ highRows A) :
    a.primeFactors.card ≤ 2 := by
  obtain ⟨hm, hn⟩ := mem_sdiff.mp ha
  have : ¬ 3 ≤ a.primeFactors.card := fun h ↦ hn (mem_filter.mpr ⟨hm,h⟩)
  omega
noncomputable def Problem.canonical (A : Finset ℕ) (clr : ℕ → Bool)
    (hA : ∀ a ∈ A, 0 < a) : Problem where
  R := highRows A
  own := canonicalOwner
  clr := clr
  pos a ha := hA a (mem_filter.mp ha).1
  member _ hi := high_owner_mem (mem_filter.mp (mem_twin.mp hi)).2
  diff _ ha := high_owner_diff (mem_filter.mp ha).2
  small _ _ _ hp := high_owner_small hp
end Erdos708.Double
end

-- DoubleColor.lean
section
namespace Erdos708.Double
open Finset
def primeCut (s : ℕ) : Finset ℕ := (range s).filter Nat.Prime
theorem mem_primeCut {p s : ℕ} : p ∈ primeCut s ↔ p < s ∧ p.Prime := by
  simp [primeCut]
def primeColor (p : ℕ) : Bool := decide ((primeCut p).card % 2 = 1)
noncomputable def priorPrime (p : ℕ) : ℕ := finTop (primeCut p)
theorem prior_mem {p : ℕ} (hp : 2 < p) : priorPrime p ∈ primeCut p :=
  finTop_mem ⟨2,mem_primeCut.mpr ⟨hp,Nat.prime_two⟩⟩
theorem le_prior_of_prime_lt {p q : ℕ} (hq : q.Prime) (hqp : q < p) :
    q ≤ priorPrime p :=
  le_finTop (mem_primeCut.mpr ⟨hqp,hq⟩)
theorem primeCut_prior_insert {p : ℕ} (hp : 2 < p) :
    primeCut p = insert (priorPrime p) (primeCut (priorPrime p)) := by
  have h := mem_primeCut.mp (prior_mem hp)
  ext q
  simp only [mem_insert,mem_primeCut]
  constructor
  · intro hq
    have hle := le_prior_of_prime_lt hq.2 hq.1
    rcases lt_or_eq_of_le hle with hl | he
    · exact Or.inr ⟨hl,hq.2⟩
    · exact Or.inl he
  · rintro (rfl | ⟨hq,hprime⟩)
    · exact h
    · exact ⟨hq.trans h.1,hprime⟩
theorem prior_opp_color {p : ℕ} (hp : 2 < p) :
    primeColor (priorPrime p) ≠ primeColor p := by
  have hn : priorPrime p ∉ primeCut (priorPrime p) :=
    fun hm ↦ Nat.lt_irrefl _ (mem_primeCut.mp hm).1
  have hc := congrArg card (primeCut_prior_insert hp)
  rw [card_insert_of_notMem hn] at hc
  unfold primeColor
  rw [hc]
  intro he
  by_cases hm : (primeCut (priorPrime p)).card % 2 = 1
  · rw [decide_eq_true hm] at he
    have h := of_decide_eq_true he.symm
    omega
  · rw [decide_eq_false hm] at he
    have h : ¬ (((primeCut (priorPrime p)).card + 1) % 2 = 1) := by
      exact of_decide_eq_false he.symm
    omega
theorem same_color_below_prior {p q : ℕ}
    (hp : 2 < p) (hq : q.Prime) (hlt : q < p) (hc : primeColor q = primeColor p) :
    q < priorPrime p :=
  lt_of_le_of_ne (le_prior_of_prime_lt hq hlt)
    (fun he ↦ prior_opp_color hp (he ▸ hc))
theorem prior_injective_on_primes :
    Set.InjOn priorPrime {p | p.Prime ∧ 2 < p} := by
  intro p hp q hq he
  rcases lt_trichotomy p q with h | h | h
  · have hl := le_prior_of_prime_lt hp.1 h
    have hh := (mem_primeCut.mp (prior_mem hp.2)).1
    omega
  · exact h
  · have hl := le_prior_of_prime_lt hq.1 h
    have hh := (mem_primeCut.mp (prior_mem hq.2)).1
    omega
end Erdos708.Double
end

-- DoubleSlots.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
noncomputable def free (U : Finset ℤ) (f : ℕ → ℤ) (c : Bool) (i : ℕ × Bool) :=
  P.raw U c i \ (P.R.filter (P.blocker c i)).image f
noncomputable def slots (U : Finset ℤ) (f : ℕ → ℤ) (c : Bool) (i : ℕ × Bool) :=
  (P.free U f c i).image (fun x ↦ (x,P.own i))
theorem mem_slots {U : Finset ℤ} {f : ℕ → ℤ} {c : Bool} {i : ℕ × Bool} {s : ℤ × ℕ} :
    s ∈ P.slots U f c i ↔ s.1 ∈ P.free U f c i ∧ P.own i = s.2 := by
  cases s
  simp [slots]
variable {P} {U : Finset ℤ} {f : ℕ → ℤ}
theorem OwnerQuota.card (h : P.OwnerQuota U) (f : ℕ → ℤ) (c : Bool) (i : ℕ × Bool)
    (hi : i ∈ twin P.R) :
    ((twin P.R).filter (P.genuine c i)).card ≤ (P.slots U f c i).card := by
  unfold slots
  rw [card_image_of_injective _ (show Function.Injective (fun x : ℤ ↦ (x,P.own i))
    from fun _ _ he ↦ congrArg Prod.fst he)]
  have hh := h c i hi
  have hc : ((P.R.filter (P.blocker c i)).image f).card ≤ (P.R.filter (P.blocker c i)).card :=
    card_image_le
  unfold free
  exact (Nat.le_sub_of_add_le ((Nat.add_le_add_left hc _).trans hh)).trans
    (le_card_sdiff _ _)
theorem type_eq {c d : Bool} {i j : ℕ × Bool} {s : ℤ × ℕ}
    (h : s ∈ P.slots U f c i) (h' : s ∈ P.slots U f d j) : P.ty i = P.ty j := by
  obtain ⟨hm,he⟩ := P.mem_slots.mp h
  obtain ⟨hm',he'⟩ := P.mem_slots.mp h'
  exact depth_eq (mem_filter.mp (mem_sdiff.mp hm).1).2.1
    (mem_filter.mp (mem_sdiff.mp hm').1).2.1 (he.trans he'.symm)
theorem OwnerQuota.matching (h : P.OwnerQuota U) (f : ℕ → ℤ) (c : Bool) :
    ∃ g, Set.InjOn g (twin P.R) ∧ ∀ i ∈ twin P.R, g i ∈ P.slots U f c i := by
  refine cells (twin P.R) (fun i ↦ P.mono c i.1) (P.slots U f c) (P.genuine c)
    (fun i _ j _ ↦ P.mono_chain c i.1 j.1) ?_
    (fun i _ ↦ ⟨rfl,Set.Subset.rfl,self_agrees _ i.1⟩) (h.card f c)
  intro i _ j _ he s hx hy
  exact ⟨type_eq hx hy,he,touch he
    (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hx).1).1).2.2
    (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hy).1).1).2.2⟩
theorem Reserved.protect (h : P.Reserved U f) {i : ℕ × Bool} (hi : i ∈ twin P.R)
    {a : ℕ} (ha : a ∈ P.R) {c : Bool} (hx : f a ∈ P.free U f c i) :
    P.own i ∉ P.left a := by
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
  exact fun hp ↦ hn (mem_image_of_mem _ (mem_filter.mpr ⟨ha,h.lift hi ha hp hr⟩))
end Problem
end Erdos708.Double
end

-- DoubleReady.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
def layout (f : ℕ → ℤ) (π : ℕ × Bool → ℕ × Bool)
    (g : ℕ × Bool → ℤ × ℕ) : Layout (ℕ × Bool) where
  I := twin P.R
  color := Prod.snd
  baseColor := P.clr
  owner := fun i ↦ (P.ty (π i)).1
  height := fun i ↦ (P.ty (π i)).2
  layer := P.layer
  site := fun i ↦ (g i).1
  backup := fun i ↦ f i.1
variable {P} {U : Finset ℤ} {f : ℕ → ℤ} {π : ℕ × Bool → ℕ × Bool}
  {g : ℕ × Bool → ℤ × ℕ}
theorem layer_spec {i : ℕ × Bool} {p : ℕ} (h : 0 < P.layer i p) :
    p ∈ P.left i.1 ∧ P.clr p = i.2 ∧ P.layer i p = i.1.factorization p := by
  unfold layer at *
  split at h
  · rename_i hm
    exact ⟨hm.1,hm.2,ite_eq_left hm⟩
  · omega
theorem Reserved.charge (h : P.Reserved U f)
    (hgood : ∀ i ∈ twin P.R, ∃ b : Bool,
      P.ty (π i) = P.ty (i.1,b) ∧ g i ∈ P.slots U f i.2 (i.1,b)) :
    ∀ i ∈ twin P.R, ∀ p, 0 < P.layer i p → P.clr p = i.2 ∧ p < (P.ty (π i)).1 ∧
      Layout.powHit (g i).1 p (P.layer i p) ∧ Layout.powHit (f i.1) p (P.layer i p) := by
  intro i hi p hp
  obtain ⟨b,he,hm⟩ := hgood i hi
  obtain ⟨hl,hc,hd⟩ := layer_spec (P := P) (i := i) (p := p) hp
  have ha := mem_twin.mp (show i ∈ twin P.R from hi)
  have hprime := P.base_prime hl
  have hdiv : p ^ (P.layer i p) ∣ i.1 :=
    (hprime.pow_dvd_iff_le_factorization (P.pos _ ha).ne').mpr hd.le
  refine ⟨hc,?_,?_,?_⟩
  · rw [he]
    exact P.small (i.1,b) (mem_twin.mpr ha) p hl
  · have hx := (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hm).1).1).2.2
    exact (hx p (P.layer i p) ⟨hprime,hc,p,hl,hc,Or.inr ⟨rfl,hd.le⟩⟩).mpr hdiv
  · have hx := (mem_filter.mp (h.2 _ ha)).2
    exact (hx p (P.layer i p) ⟨hprime,p,hl,le_rfl⟩).mpr hdiv
theorem Reserved.no_risk (h : P.Reserved U f)
    (hgood : ∀ i ∈ twin P.R, ∃ b : Bool,
      P.ty (π i) = P.ty (i.1,b) ∧ g i ∈ P.slots U f i.2 (i.1,b)) :
    ∀ i ∈ (P.layout f π g).I, ¬ (P.layout f π g).risk i := by
  intro i hi hr
  obtain ⟨j,hj,heq,hpos⟩ := hr
  obtain ⟨b,he,hm⟩ := hgood i hi
  have hx := (P.mem_slots.mp hm).1
  change f j.1 = (g i).1 at heq
  rw [← heq] at hx
  have hl := (layer_spec (P := P) (i := j) (p := (P.ty (π i)).1) hpos).1
  rw [he] at hl
  exact h.protect (i := (i.1,b)) (a := j.1) (c := i.2) (mem_twin.mpr ((mem_twin (i := i)).mp hi)) (mem_twin.mp hj) hx hl
theorem Reserved.ready (h : P.Reserved U f) (hg : Set.InjOn g (twin P.R))
    (hgood : ∀ i ∈ twin P.R, ∃ b : Bool,
      P.ty (π i) = P.ty (i.1,b) ∧ g i ∈ P.slots U f i.2 (i.1,b)) :
    (P.layout f π g).Ready U ∧ (P.layout f π g).guarded := by
  have hin : ∀ i ∈ twin P.R, (P.ty (π i)).1 = (g i).2 := by
    intro i hi
    obtain ⟨b,he,hm⟩ := hgood i hi
    rw [he]
    exact (P.mem_slots.mp hm).2
  have v : (P.layout f π g).Ready U := by
    constructor
    · intro i hi
      obtain ⟨b,_,hm⟩ := hgood i hi
      exact (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hm).1).1).1
    · intro i hi
      exact (mem_filter.mp (h.2 i.1 (mem_twin.mp hi))).1
    · intro i hi j hj he
      apply hg hi hj
      exact Prod.ext ((Prod.mk.inj he).1)
        ((hin i hi).symm.trans (((Prod.mk.inj he).2).trans (hin j hj)))
    · intro i hi j hj he
      exact Prod.ext (h.1 (mem_twin.mp hi) (mem_twin.mp hj) ((Prod.mk.inj he).1))
        ((Prod.mk.inj he).2)
    · intro i hi
      obtain ⟨b,he,hm⟩ := hgood i hi
      change Layout.powHit (g i).1 (P.ty (π i)).1 (P.ty (π i)).2
      rw [he]
      exact (mem_filter.mp (mem_sdiff.mp (P.mem_slots.mp hm).1).1).2.1.1
    · exact h.charge hgood
  exact ⟨v,Layout.no_risk v (h.no_risk hgood)⟩
theorem build (h : P.FullQuota U) (ho : P.OwnerQuota U) :
    ∃ f π g, (twin P.R).image π = twin P.R ∧
      (P.layout f π g).Ready U ∧ (P.layout f π g).guarded := by
  obtain ⟨f,hf⟩ := h.realize
  choose slot hi hm using ho.matching f
  obtain ⟨π,b,_,hπ,ht,hg⟩ := transport P.R P.ty slot hi (by
    intro i h1 j h2 he
    have hh := hm true i h1
    rw [he] at hh
    exact type_eq hh (hm false j h2))
  exact ⟨f,π,_,hπ,hf.ready hg (fun i hi ↦
    ⟨b i,ht i hi,hm i.2 (i.1,b i) (mem_twin.mpr ((mem_twin (i := i)).mp hi))⟩)⟩
end Problem
end Erdos708.Double
end

-- DoubleCover.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
def deferred (A : Finset ℕ) (p : ℕ) :=
  ((A \ P.R).filter (fun a ↦ p ∈ a.primeFactors)).card
variable {P} {A : Finset ℕ} {f : ℕ → ℤ} {π : ℕ × Bool → ℕ × Bool}
  {g : ℕ × Bool → ℤ × ℕ}
theorem budget (hR : P.R ⊆ A) (hlo : ∀ a ∈ A \ P.R, a.primeFactors.card ≤ 2) :
    (P.layout f π g).I.card + (∑ p ∈ primes A, P.deferred A p) ≤ 2*A.card := by
  have he : (∑ p ∈ primes A, P.deferred A p) =
      ∑ a ∈ A \ P.R, ((primes A).filter (fun p ↦ p ∈ a.primeFactors)).card := by
    simp only [deferred,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hl : ∀ a ∈ A \ P.R, ((primes A).filter (fun p ↦ p ∈ a.primeFactors)).card ≤ 2 := by
    intro a ha
    exact (card_le_card (show (primes A).filter (fun p ↦ p ∈ a.primeFactors) ⊆
      a.primeFactors from fun _ h ↦ (mem_filter.mp h).2)).trans (hlo _ ha)
  rw [he]
  have hg := sum_le_sum hl
  rw [sum_const_nat (m := 2) (fun _ _ ↦ rfl),card_sdiff_of_subset hR] at hg
  have hh : (P.layout f π g).I.card = P.R.card * 2 := twin_card _
  have := card_le_card hR
  omega
theorem balance (ha : ∀ a ∈ A, 0 < a) (hπ : (twin P.R).image π = twin P.R) :
    (P.layout f π g).balance A (P.deferred A) := by
  intro p hp j hj
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < j := (mem_Icc.mp hj).1
  let L := P.layout f π g
  let T := L.tops p j
  let B := L.lower p j
  let E := (A \ P.R).filter (fun a ↦ p ∈ a.primeFactors)
  have hs : A.filter (fun a ↦ p^j ∣ a) ⊆
      (T.image π).image Prod.fst ∪ B.image Prod.fst ∪ E := by
    intro a h
    obtain ⟨hA,hd⟩ := mem_filter.mp h
    have hm := Nat.mem_primeFactors.mpr
      ⟨hpr,(dvd_pow_self _ hpos.ne').trans hd,(ha _ hA).ne'⟩
    have hl := (hpr.pow_dvd_iff_le_factorization (ha _ hA).ne').mp hd
    by_cases hr : a ∈ P.R
    · apply mem_union_left
      by_cases ho : ∃ b, P.own (a,b) = p
      · obtain ⟨b,hb⟩ := ho
        have hi : (a,b) ∈ (twin P.R).image π := by rw [hπ]; exact mem_twin.mpr hr
        obtain ⟨i,hi,he⟩ := mem_image.mp hi
        apply mem_union_left
        refine mem_image.mpr ⟨(a,b),mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩,rfl⟩
        change P.own (π i) = p ∧ j ≤ (π i).1.factorization (P.own (π i))
        rw [he,hb]
        exact ⟨rfl,hl⟩
      · have hleft : p ∈ P.left a := by
          apply mem_sdiff.mpr
          refine ⟨hm,?_⟩
          simp only [mem_insert,mem_singleton]
          exact fun h ↦ h.elim (fun e ↦ ho ⟨false,e.symm⟩) (fun e ↦ ho ⟨true,e.symm⟩)
        apply mem_union_right
        refine mem_image.mpr ⟨(a,P.clr p),mem_filter.mpr ⟨mem_twin.mpr hr,?_⟩,rfl⟩
        change j ≤ P.layer (a,P.clr p) p
        simp [layer,hleft,hl]
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA,hr⟩,hm⟩)
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ le_rfl
  exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans card_image_le) card_image_le)
theorem cover {z : ℤ} {W : ℕ} (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W)
    (hR : P.R ⊆ A) (hlo : ∀ a ∈ A \ P.R, a.primeFactors.card ≤ 2)
    (hf : P.FullQuota (signedSites z W)) (ho : P.OwnerQuota (signedSites z W)) :
    ∃ X ⊆ signedSites z W, X.card ≤ 2*A.card ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨f,π,g,hπ,v,h⟩ := build hf ho
  obtain ⟨X,hX,_,hc,hpay,hd⟩ := Layout.cover hA v h
    (balance (fun a ha ↦ (hA a ha).1) hπ) (budget hR hlo)
  exact ⟨X,hX,hc,hpay,hd⟩
end Problem
end Erdos708.Double
end

-- BlockEdge.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
structure Edge (c : Bool) (i : ℕ × Bool) (t : ℕ) : Prop where
  valid : i ∈ twin P.R
  terminal : t = 1 ∨ t ∈ P.left i.1 ∧ P.clr t = c
  largest : ∀ q ∈ P.left i.1, P.clr q = c → q ≤ t
def tag (c : Bool) (i : ℕ × Bool) (t q : ℕ) :=
  q = P.own i ∨ (P.clr q = c ∧ q ≤ t)
noncomputable def strip (c : Bool) (i : ℕ × Bool) (t : ℕ) :=
  blocks i.1 (P.tag c i t)
variable {P} {c : Bool} {i : ℕ × Bool} {t p q j : ℕ}
theorem terminal_exists (hi : i ∈ twin P.R) (c : Bool) : ∃ t, P.Edge c i t := by
  let S := (P.left i.1).filter (fun q ↦ P.clr q = c)
  rcases S.eq_empty_or_nonempty with h|h
  · refine ⟨1,hi,Or.inl rfl,?_⟩
    intro q hq hc
    have : q ∈ S := mem_filter.mpr ⟨hq,hc⟩
    simp [h] at this
  exact ⟨S.max' h,hi,Or.inr (mem_filter.mp (S.max'_mem h)),
    fun q hq hc ↦ le_max' S q (mem_filter.mpr ⟨hq,hc⟩)⟩
theorem Edge.spec (e : P.Edge c i t) : t = 1 ∨ (t.Prime ∧ P.clr t = c) :=
  e.terminal.imp_right (fun h ↦ ⟨P.base_prime h.1,h.2⟩)
theorem Edge.bound (e : P.Edge c i t) : t < P.own i := by
  rcases e.terminal with h|h
  · rw [h]
    exact (P.own_prime e.valid).one_lt
  exact P.small i e.valid t h.1
theorem Edge.pos (e : P.Edge c i t) : 0 < i.1 :=
  P.pos _ (mem_twin.mp e.valid)
theorem Edge.strip_pos (e : P.Edge c i t) : 0 < P.strip c i t :=
  blocks_pos e.pos _
theorem Edge.scope (e : P.Edge c i t) (hq : q.Prime) (hc : P.clr q = c)
    (hl : q < t ∨ q = t ∧ j ≤ i.1.factorization q) :
    (q,j) ∈ P.mono c i.1 := by
  rcases e.terminal with h|h
  · have := hq.one_lt
    omega
  refine ⟨hq,hc,t,h.1,h.2,?_⟩
  rcases hl with hl|⟨rfl,hl⟩
  · exact Or.inl hl
  · exact Or.inr ⟨rfl,hl⟩
theorem Edge.eval (e : P.Edge c i t) (hq : q.Prime) (ht : P.tag c i t q) :
    q^j ∣ P.strip c i t ↔ q^j ∣ i.1 := by
  rw [hq.pow_dvd_iff_le_factorization e.strip_pos.ne',
    hq.pow_dvd_iff_le_factorization e.pos.ne',strip,blocks_eval,ite_eq_left ht]
theorem own_depth (hi : i ∈ twin P.R) : depth (P.ty i) i.1 := by
  have hp := P.own_prime hi
  have hm := P.pos _ (mem_twin.mp hi)
  unfold depth Layout.powHit ty
  simp only [Int.natCast_dvd_natCast,hp.pow_dvd_iff_le_factorization hm.ne']
  omega
theorem exact_depth {a : ℕ} (ha : 0 < a) (hi : i ∈ twin P.R)
    (h : depth (P.ty i) a) (j : ℕ) : P.own i ^ j ∣ a ↔ P.own i ^ j ∣ i.1 := by
  have hp := P.own_prime hi
  have hm := P.pos _ (mem_twin.mp hi)
  unfold depth Layout.powHit ty at h
  simp only [Int.natCast_dvd_natCast,hp.pow_dvd_iff_le_factorization ha.ne'] at h
  rw [hp.pow_dvd_iff_le_factorization ha.ne',hp.pow_dvd_iff_le_factorization hm.ne']
  omega
end Problem
end Erdos708.Double
end

-- BlockCohort.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
noncomputable def cohort (c : Bool) (i : ℕ × Bool) :=
  ((twin P.R).filter (P.genuine c i)).image Prod.fst ∪ P.R.filter (P.blocker c i)
structure Source (c : Bool) (i : ℕ × Bool) (t a : ℕ) : Prop where
  row : a ∈ P.R
  exactOwner : depth (P.ty i) a
  tests : agrees (P.mono c i.1) i.1 a
  extra : ∃ r : ℕ, r.Prime ∧ t < r ∧ r ≠ P.own i ∧ r ∣ a
variable {P} {c : Bool} {i k : ℕ × Bool} {t p q j a : ℕ}
theorem own_not_left (P : Problem) (i : ℕ × Bool) : P.own i ∉ P.left i.1 := by
  rintro h
  apply (mem_sdiff.mp h).2
  rcases i with ⟨a,_|_⟩ <;> simp
theorem other_owner (P : Problem) (hk : k ∈ twin P.R) :
    P.own (k.1,!k.2) ≠ P.own k := by
  rcases k with ⟨a,_|_⟩
  · exact (P.diff _ (mem_twin.mp hk)).symm
  · exact P.diff _ (mem_twin.mp hk)
theorem cohort_card (P : Problem) (c : Bool) (i : ℕ × Bool) :
    (P.cohort c i).card =
    ((twin P.R).filter (P.genuine c i)).card + (P.R.filter (P.blocker c i)).card := by
  have hd : Disjoint (((twin P.R).filter (P.genuine c i)).image Prod.fst)
      (P.R.filter (P.blocker c i)) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have he : P.own i = P.own k := congrArg Prod.fst (mem_filter.mp hk).2.1
    have hl := (mem_filter.mp hb).2.1
    rw [he] at hl
    exact P.own_not_left _ hl
  have hi : Set.InjOn (Prod.fst : ℕ × Bool → ℕ) ((twin P.R).filter (P.genuine c i)) := by
    rintro ⟨a,b⟩ h1 ⟨a',b'⟩ h2 he
    change a = a' at he
    subst a'
    obtain ⟨hr,ht,_⟩ := mem_filter.mp (mem_coe.mp h1)
    have h : P.own (a,b) = P.own (a,b') :=
      congrArg Prod.fst (ht.symm.trans (mem_filter.mp (mem_coe.mp h2)).2.1)
    have hn := P.diff _ (mem_twin.mp hr)
    cases b <;> cases b' <;> first | rfl | exact False.elim (hn h) | exact False.elim (hn h.symm)
  rw [cohort,card_union_of_disjoint hd,card_image_of_injOn hi]
theorem Edge.extend (e : P.Edge c i t) (hk : k ∈ twin P.R)
    (h : P.genuine c i k) : P.Source c i t k.1 := by
  have hr := mem_twin.mp hk
  have ht : P.own i = P.own k := congrArg Prod.fst h.1
  let u := (k.1,!k.2)
  have hu : u ∈ twin P.R := mem_twin.mpr hr
  refine ⟨hr,?_,h.2.2, P.own u,P.own_prime hu,?_,?_,
    (Nat.mem_primeFactors.mp (P.member _ hu)).2.1⟩
  · rw [h.1]
    exact own_depth hk
  · rcases e.terminal with h1|⟨hl,hc⟩
    · rw [h1]
      exact (P.own_prime hu).one_lt
    have hm : (t,0) ∈ P.mono c i.1 := ⟨P.base_prime hl,hc,t,hl,hc,Or.inr ⟨rfl,Nat.zero_le _⟩⟩
    obtain ⟨_,_,s,hs,_,hls⟩ := h.2.1 hm
    have hle : t ≤ s := hls.elim (fun h ↦ h.le) (fun h ↦ h.1.le)
    exact lt_of_le_of_lt hle (P.small u hu s hs)
  · rw [ht]
    exact P.other_owner hk
theorem Edge.source (e : P.Edge c i t) (h : a ∈ P.cohort c i) : P.Source c i t a := by
  rcases mem_union.mp h with hg|hb
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
    exact e.extend (mem_filter.mp hk).1 (mem_filter.mp hk).2
  obtain ⟨ha,hl,he,hm⟩ := mem_filter.mp hb
  have hk : (a,false) ∈ twin P.R := mem_twin.mpr ha
  have hu := P.small (a,false) hk _ hl
  exact ⟨ha,he,hm,_,P.own_prime hk,e.bound.trans hu,hu.ne',
    (Nat.mem_primeFactors.mp (P.member _ hk)).2.1⟩
end Problem
end Erdos708.Double
end

-- BlockSource.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
noncomputable def fromRows (clr : ℕ → Bool) (c : Bool) (t p N : ℕ) :=
  (Icc 1 N).filter (fun n : ℕ ↦
    (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ q ∣ n) ∧ ¬ p ∣ n ∧
      ∃ r : ℕ, r.Prime ∧ t < r ∧ r ∣ n)
noncomputable def toSlots (clr : ℕ → Bool) (c : Bool) (t p N : ℕ) (z : ℤ) :=
  (Ico z (z+(N:ℤ))).filter (fun x : ℤ ↦
    (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ (q:ℤ) ∣ x) ∧ ¬ (p:ℤ) ∣ x)
def ColorComparison (clr : ℕ → Bool) :=
  ∀ (c : Bool) (t p N : ℕ) (z : ℤ),
    (t = 1 ∨ (t.Prime ∧ clr t = c)) → t < p → p.Prime →
    (fromRows clr c t p N).card ≤ (toSlots clr c t p N z).card
variable {P} {c : Bool} {i : ℕ × Bool} {t p q j a W : ℕ}
theorem Source.divides (s : P.Source c i t a) (e : P.Edge c i t) : P.strip c i t ∣ a := by
  have ha := P.pos _ s.row
  apply blocks_dvd e.pos ha
  intro q hq ht
  have hd := (hq.pow_dvd_iff_le_factorization e.pos.ne').mpr
    (le_rfl : i.1.factorization q ≤ i.1.factorization q)
  rcases ht with he|⟨hc,hl⟩
  · subst q
    exact (exact_depth ha e.valid s.exactOwner _).mpr hd
  have hm := e.scope (j := i.1.factorization q) hq hc
    (hl.lt_or_eq.imp_right (fun h ↦ ⟨h,le_rfl⟩))
  exact Int.natCast_dvd_natCast.mp ((s.tests _ _ hm).mpr hd)
theorem Source.send (s : P.Source c i t a) (e : P.Edge c i t) (hw : a ≤ W) :
    a / P.strip c i t ∈ fromRows P.clr c t (P.own i) (W / P.strip c i t) := by
  have hd := s.divides e
  have ha := P.pos _ s.row
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) e.strip_pos,
    Nat.div_le_div_right hw⟩,?_,?_,?_⟩
  · intro q hq hc hl
    apply quotient_rough ha hd hq
    intro j hj
    exact (e.eval (j := j) hq (Or.inr ⟨hc,hl.le⟩)).mpr
      ((s.tests q j (e.scope hq hc (Or.inl hl))).mp (Int.natCast_dvd_natCast.mpr hj))
  · have hp := P.own_prime e.valid
    apply quotient_rough ha hd hp
    intro j hj
    exact (e.eval (j := j) hp (Or.inl rfl)).mpr ((exact_depth ha e.valid s.exactOwner j).mp hj)
  obtain ⟨r,hr,hl,he,hm⟩ := s.extra
  refine ⟨r,hr,hl,quotient_keeps hd hr ?_ hm ha⟩
  have hn : ¬ P.tag c i t r := fun h ↦ h.elim he (fun h ↦ hl.not_ge h.2)
  rw [strip,blocks_eval,ite_eq_right hn]
theorem Edge.send (e : P.Edge c i t) (hW : ∀ a ∈ P.R, a ≤ W) :
    (P.cohort c i).card ≤ (fromRows P.clr c t (P.own i) (W / P.strip c i t)).card := by
  apply card_le_card_of_injOn (fun a ↦ a / P.strip c i t)
  · intro a ha
    have s := e.source (mem_coe.mp ha)
    exact s.send e (hW a s.row)
  intro a ha b hb he
  exact quotient_inj ((e.source (mem_coe.mp ha)).divides e)
    ((e.source (mem_coe.mp hb)).divides e) he
end Problem
end Erdos708.Double
end

-- BlockTarget.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
open scoped Classical
namespace Problem
variable (P : Problem)
variable {P} {c : Bool} {i : ℕ × Bool} {t p q j a W : ℕ}
theorem Edge.take_depth (e : P.Edge c i t) {x : ℤ} (hx : ¬ (P.own i : ℤ) ∣ x) :
    depth (P.ty i) (x * P.strip c i t) := by
  have hp := P.own_prime e.valid
  have he (j : ℕ) : Layout.powHit (x * P.strip c i t) (P.own i) j ↔
      Layout.powHit i.1 (P.own i) j :=
    (quotient_lift e.strip_pos hp hx j).trans
      ((e.eval hp (Or.inl rfl)).trans Int.natCast_dvd_natCast.symm)
  have hh := own_depth e.valid
  exact ⟨(he _).mpr hh.1,fun h ↦ hh.2 ((he _).mp h)⟩
theorem Edge.take_tests (e : P.Edge c i t) {x : ℤ}
    (hx : ∀ q : ℕ, q.Prime → P.clr q = c → q < t → ¬ (q:ℤ) ∣ x) :
    agrees (P.mono c i.1) i.1 (x * P.strip c i t) := by
  rintro q j ⟨hq,hc,s,hs,hcs,hl⟩
  have hst := e.largest s hs hcs
  have hle : q ≤ t := (hl.elim (fun h ↦ h.le) (fun h ↦ h.1.le)).trans hst
  have hval := e.eval (j := j) hq (Or.inr ⟨hc,hle⟩)
  rcases hle.lt_or_eq with h|h
  · exact (quotient_lift e.strip_pos hq (hx q hq hc h) j).trans hval
  have he : q = s := by change q < s ∨ q = s ∧ j ≤ i.1.factorization s at hl; omega
  have hdiv : q^j ∣ i.1 := by
    apply (hq.pow_dvd_iff_le_factorization e.pos.ne').mpr
    subst s
    exact (hl.resolve_left (lt_irrefl q)).2
  exact ⟨fun _ ↦ hdiv,fun hd ↦ dvd_mul_of_dvd_right
    (Int.natCast_dvd_natCast.mpr (hval.mpr hd)) x⟩
theorem Edge.take (e : P.Edge c i t) (z : ℤ) (W : ℕ) :
    ∃ u, (toSlots P.clr c t (P.own i) (W / P.strip c i t) u).card ≤
      (P.raw (signedSites z W) c i).card := by
  obtain ⟨u,hu⟩ := quotient_spine z W _ e.strip_pos
  refine ⟨u,card_le_card_of_injOn (fun x : ℤ ↦ x * P.strip c i t) ?_ ?_⟩
  · intro x hx
    obtain ⟨hm,hr,hp⟩ := mem_filter.mp (mem_coe.mp hx)
    exact mem_filter.mpr ⟨hu _ hm,e.take_depth hp,e.take_tests hr⟩
  intro x _ y _ he
  exact mul_right_cancel₀ (show (P.strip c i t:ℤ) ≠ 0 from
    Int.natCast_ne_zero.mpr e.strip_pos.ne') he
theorem ownerQuota_of_color (h : ColorComparison P.clr)
    (hW : ∀ a ∈ P.R, a ≤ W) (z : ℤ) : P.OwnerQuota (signedSites z W) := by
  intro c i hi
  obtain ⟨t,e⟩ := terminal_exists hi c
  obtain ⟨u,hu⟩ := e.take z W
  rw [← cohort_card]
  exact (e.send hW).trans ((h c t (P.own i) _ u e.spec e.bound (P.own_prime hi)).trans hu)
end Problem
end Erdos708.Double
end

-- DoubleOriginal.lean
section
namespace Erdos708.Double
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock Erdos708.Owner
theorem factorTwo_of_comparisons (hrough : Problem.RoughComparison)
    (hcolor : Problem.ColorComparison primeColor)
    (A : Finset ℕ) (z : ℤ) (W : ℕ)
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) :
    ∃ B ⊆ Finset.Ico z (z+(W:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  let P := Problem.canonical A primeColor (fun a ha ↦ (hA a ha).1)
  have hsub : P.R ⊆ A := highRows_subset A
  have hlow : ∀ a ∈ A \ P.R, a.primeFactors.card ≤ 2 :=
    fun _ ha ↦ not_high_rank ha
  have hW : ∀ a ∈ P.R, a ≤ W := fun a ha ↦ (hA a (hsub ha)).2
  obtain ⟨B,hB,hcard,_,hdiv⟩ := Problem.cover hA hsub hlow
    (Problem.fullQuota_of_rough hrough hW z) (Problem.ownerQuota_of_color hcolor hW z)
  exact ⟨B,hB,hcard,hdiv⟩
theorem erdos708_of_comparisons (hrough : Problem.RoughComparison)
    (hcolor : Problem.ColorComparison primeColor)
    (A : Finset ℕ) (h : A.Nonempty) (hA : ∀ a ∈ A, 2 ≤ a) (z : ℤ) :
    ∃ B ⊆ Finset.Ico z (z+(A.max' h:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b := by
  apply factorTwo_of_comparisons hrough hcolor
  intro a ha
  exact ⟨by have := hA a ha; omega,le_max' A a ha⟩
end Erdos708.Double
end

-- PDiscBase.lean
section
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section
def Paired (clr : ℕ → Bool) : Prop := ∀ r s : ℕ, r.Prime → s.Prime → r<s → clr r=clr s → ∃ b : ℕ, b.Prime ∧ r<b ∧ b<s ∧ clr b ≠ clr s
variable (clr : ℕ → Bool) (c : Bool)
def av (s n : ℕ) := ∀ q : ℕ, q.Prime → clr q = c → q ≤ s → ¬ q ∣ n
def az (s : ℕ) (x : ℤ) := ∀ q : ℕ, q.Prime → clr q = c → q ≤ s → ¬ (q:ℤ) ∣ x
def src (s N : ℕ) := (Icc 1 N).filter (av clr c s)
def tgt (s : ℕ) (z : ℤ) (N : ℕ) := (Ico z (z+(N:ℤ))).filter (az clr c s)
def tiny (s n : ℕ) := ∀ q : ℕ, q.Prime → q ∣ n → q ≤ s
def sm (s N : ℕ) := (src clr c s N).filter (tiny s)
def A (s p N : ℕ) := (src clr c s N).filter fun n => ¬ p ∣ n
def B (s p : ℕ) (z : ℤ) (N : ℕ) := (tgt clr c s z N).filter fun x => ¬ (p:ℤ) ∣ x
end
end Erdos708.Double.PDisc
end

-- DoublePairedColor.lean
section
namespace Erdos708.Double
theorem paired_color : PDisc.Paired primeColor := by
  intro r s hr _ hlt hc
  have hs2 : 2 < s := lt_of_le_of_lt hr.two_le hlt
  obtain ⟨hlt',hp⟩ := mem_primeCut.mp (prior_mem hs2)
  exact ⟨priorPrime s,hp,same_color_below_prior hs2 hr hlt hc,hlt',prior_opp_color hs2⟩
end Erdos708.Double
end

-- PDiscGrid.lean
section
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section
variable (clr : ℕ → Bool) (c : Bool) {s p : ℕ}
lemma av_mul (hp : p.Prime) (hlt : s < p) (n : ℕ) :
    av clr c s (p*n) ↔ av clr c s n := by
  constructor
  · intro h q hq hc hs hd
    exact h q hq hc hs (dvd_mul_of_dvd_right hd p)
  · intro h q hq hc hs hd
    rcases hq.dvd_mul.mp hd with h' | h'
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h'
      omega
    exact h q hq hc hs h'
lemma az_mul (hp : p.Prime) (hlt : s < p) (x : ℤ) :
    az clr c s (p*x) ↔ az clr c s x := by
  have h (y : ℤ) : az clr c s y ↔ av clr c s y.natAbs := by
    simp only [az, av, Int.natCast_dvd]
  rw [h, h, Int.natAbs_mul, Int.natAbs_natCast, av_mul clr c hp hlt]
lemma cut_src (hp : p.Prime) (hlt : s < p) (N : ℕ) :
    (A clr c s p N).card + (src clr c s (N/p)).card = (src clr c s N).card := by
  have eq : (src clr c s (N/p)).card = ((src clr c s N).filter fun n => p ∣ n).card := by
    apply card_bij fun n _ => p*n
    · intro n hn
      simp only [src, mem_filter, mem_Icc] at hn ⊢
      exact ⟨⟨⟨Nat.mul_pos hp.pos hn.1.1, by
        rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hn.1.2⟩,
        (av_mul clr c hp hlt n).mpr hn.2⟩, dvd_mul_right _ _⟩
    · intro a _ b _ h
      exact Nat.mul_left_cancel hp.pos h
    · intro m hm
      simp only [src, mem_filter, mem_Icc] at hm
      obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,n,rfl⟩ := hm
      refine ⟨n, ?_, rfl⟩
      simp only [src, mem_filter, mem_Icc]
      refine ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [Nat.mul_comm])⟩, (av_mul clr c hp hlt n).mp h₃⟩
      by_contra! h
      have : n = 0 := by omega
      simp [this] at h₁
  rw [eq, Nat.add_comm]
  exact card_filter_add_card_filter_not (fun n => p ∣ n)
lemma grid (h : 0 < p) (N : ℕ) (z : ℤ) :
    ∃ w : ℤ, (∀ x : ℤ, w ≤ x → x < w + (↑(N/p) : ℤ) → z ≤ p*x ∧ p*x < z+N) ∧
      (∀ x : ℤ, z ≤ p*x → p*x < z+N → w ≤ x ∧ x ≤ w + (↑(N/p) : ℤ)) := by
  have h' : (0:ℤ) < p := by omega
  let w := (z-1)/(p:ℤ)+1
  have hw : (p:ℤ)*(w-1) ≤ z-1 := by
    rw [mul_comm, ← Int.le_ediv_iff_mul_le h']
    dsimp [w]; omega
  have hw' : z-1 < (p:ℤ)*w := by
    rw [mul_comm, ← Int.ediv_lt_iff_lt_mul h']
    dsimp [w]; omega
  rw [mul_sub, mul_one] at hw
  have hN := Int.ofNat_le.mpr (Nat.mul_div_le N p)
  have hN' := Int.ofNat_lt.mpr (Nat.lt_mul_div_succ N h)
  rw [Nat.cast_mul] at hN
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hN'
  refine ⟨w, ?_, ?_⟩
  · intro x h₁ h₂
    have ha := Int.mul_le_mul_of_nonneg_left h₁ h'.le
    have hb := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ w + (↑(N/p) : ℤ) by omega) h'.le
    rw [mul_add, mul_one, mul_add] at hb
    omega
  · intro x h₁ h₂
    constructor
    · by_contra! he
      have hh := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ w by omega) h'.le
      rw [mul_add, mul_one] at hh
      omega
    · by_contra! he
      have hh := Int.mul_le_mul_of_nonneg_left (show w + (↑(N/p) : ℤ) + 1 ≤ x by omega) h'.le
      rw [mul_add, mul_one, mul_add] at hh
      omega
lemma cut_tgt (hp : p.Prime) (hlt : s < p) (N : ℕ) (z : ℤ) :
    ∃ w, (B clr c s p z N).card + (tgt clr c s w (N/p)).card ≤ (tgt clr c s z N).card ∧
      (tgt clr c s z N).card ≤ (B clr c s p z N).card + (tgt clr c s w (N/p)).card + 1 := by
  obtain ⟨w, hl, hu⟩ := grid hp.pos N z
  let M := (tgt clr c s z N).filter fun x => (p:ℤ) ∣ x
  let X := tgt clr c s w (N/p)
  let f : ℤ → ℤ := fun x => (p:ℤ)*x
  have hf : Function.Injective f := by
    intro x y h
    exact mul_left_cancel₀ (show (p:ℤ) ≠ 0 by have := hp.pos; omega) h
  have l : X.image f ⊆ M := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    simp only [X, tgt, mem_filter, mem_Ico] at hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (hl x hx.1.1 hx.1.2),
      (az_mul clr c hp hlt x).mpr hx.2⟩, dvd_mul_right _ _⟩
  have u : M ⊆ insert (f (w + (↑(N/p) : ℤ))) (X.image f) := by
    intro y hy
    simp only [M, tgt, mem_filter, mem_Ico] at hy
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,x,rfl⟩ := hy
    obtain ⟨h₄,h₅⟩ := hu x h₁ h₂
    rcases h₅.eq_or_lt with he | he
    · rw [he]; exact mem_insert_self _ _
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr ⟨h₄,he⟩, (az_mul clr c hp hlt x).mp h₃⟩, rfl⟩
  have lo := card_le_card l
  have up := (card_le_card u).trans (card_insert_le _ _)
  rw [card_image_of_injective _ hf] at lo up
  have sum : M.card + (B clr c s p z N).card = (tgt clr c s z N).card :=
    card_filter_add_card_filter_not (fun x => (p:ℤ) ∣ x)
  refine ⟨w, ?_⟩
  dsimp [X] at lo up
  omega
end
end Erdos708.Double.PDisc
end

-- PDiscSmooth.lean
section
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section
variable (clr : ℕ → Bool) (c : Bool) {s p t b : ℕ}
def Endpoint (s : ℕ) := s = 0 ∨ (s.Prime ∧ clr s = c)
def Prev (s t : ℕ) := ∀ q : ℕ, q.Prime → clr q = c → (q < t ↔ q ≤ s)
lemma previous (ht : 0 < t) :
    ∃ s, Endpoint clr c s ∧ s < t ∧ Prev clr c s t := by
  let F := (range t).filter fun q => q.Prime ∧ clr q = c
  by_cases h : F.Nonempty
  · have hm := max'_mem F h
    simp only [F, mem_filter, mem_range] at hm
    refine ⟨F.max' h, Or.inr hm.2, hm.1, ?_⟩
    intro q hq hc
    exact ⟨fun hqt => le_max' F q (mem_filter.mpr ⟨mem_range.mpr hqt, hq, hc⟩),
      fun hqs => lt_of_le_of_lt hqs hm.1⟩
  refine ⟨0, Or.inl rfl, ht, ?_⟩
  intro q hq hc
  have := hq.pos
  constructor
  · intro hqt
    exact False.elim (h ⟨q,mem_filter.mpr ⟨mem_range.mpr hqt,hq,hc⟩⟩)
  omega
lemma next_av (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p) (n : ℕ) :
    av clr c p n ↔ av clr c s n ∧ ¬p ∣ n := by
  constructor
  · intro h
    exact ⟨fun q hq hcol hqs => h q hq hcol ((hprev q hq hcol).mpr hqs).le, h p hp hc le_rfl⟩
  rintro ⟨h,hn⟩ q hq hcol hqp
  rcases hqp.eq_or_lt with rfl | hlt
  · exact hn
  exact h q hq hcol ((hprev q hq hcol).mp hlt)
lemma next_src (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p) (N : ℕ) :
    src clr c p N = A clr c s p N := by
  ext n
  simp only [src, A, mem_filter, next_av clr c hp hc hprev, and_assoc]
lemma next_tgt (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p) (N : ℕ) (z : ℤ) :
    tgt clr c p z N = B clr c s p z N := by
  have h (a : ℕ) (x : ℤ) : az clr c a x ↔ av clr c a x.natAbs := by
    simp only [az, av, Int.natCast_dvd]
  ext n
  simp only [tgt, B, mem_filter, h, next_av clr c hp hc hprev, and_assoc, Int.natCast_dvd]
lemma unit (s N : ℕ) (h : 0 < N) : 1 ≤ (sm clr c s N).card := by
  apply card_pos.mpr
  refine ⟨1, ?_⟩
  simp only [sm, src, mem_filter, mem_Icc]
  exact ⟨⟨⟨le_rfl,h⟩, fun q hq _ _ => hq.not_dvd_one⟩, fun q hq hd => (hq.not_dvd_one hd).elim⟩
lemma cutoff_zero (N : ℕ) (z : ℤ) :
    (src clr c 0 N).card = N ∧ (tgt clr c 0 z N).card = N := by
  have h (n : ℕ) : av clr c 0 n := fun q hq _ hq0 => (hq.pos.not_ge hq0).elim
  have g (x : ℤ) : az clr c 0 x := fun q hq _ hq0 => (hq.pos.not_ge hq0).elim
  simp [src, tgt, h, g, Nat.card_Icc, Int.card_Ico]
lemma reserve (hp : p.Prime) (hb : b.Prime) (hsb : s < b) (hbt : b ≤ t) (htp : t < p)
    {N K : ℕ} (hNK : b*K ≤ N) :
    (sm clr c s N).card + (sm clr c s K).card ≤
      ((A clr c s p N).filter (tiny t)).card := by
  let S := sm clr c s N
  let T := sm clr c s K
  let f : ℕ → ℕ := fun n => b*n
  have inj : Function.Injective f := fun _ _ he => Nat.mul_left_cancel hb.pos he
  have disj : Disjoint S (T.image f) := by
    apply disjoint_left.mpr
    intro n hn h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact hsb.not_ge ((mem_filter.mp hn).2 b hb (dvd_mul_right _ _))
  have subset : S ∪ T.image f ⊆ (A clr c s p N).filter (tiny t) := by
    intro n hn
    simp only [A, src, mem_filter, mem_Icc]
    rcases mem_union.mp hn with h | h
    · simp only [S, sm, src, mem_filter, mem_Icc] at h
      refine ⟨⟨h.1, ?_⟩, fun q hq hd => le_trans (h.2 q hq hd) (by omega)⟩
      intro hd
      have := h.2 p hp hd
      omega
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    simp only [T, sm, src, mem_filter, mem_Icc] at hx
    have small : tiny t (b*x) := by
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hb).mp h]
        exact hbt
      have := hx.2 q hq h
      omega
    exact ⟨⟨⟨⟨Nat.mul_pos hb.pos hx.1.1.1, (Nat.mul_le_mul_left b hx.1.1.2).trans hNK⟩,
      (av_mul clr c hb hsb x).mpr hx.1.2⟩, fun hd => htp.not_ge (small p hp hd)⟩, small⟩
  have h := card_le_card subset
  rw [card_union_of_disjoint disj, card_image_of_injective _ inj] at h
  exact h
lemma no_elements (s : ℕ) (z : ℤ) :
    (src clr c s 0).card = 0 ∧ (tgt clr c s z 0).card = 0 := by
  simp [src, tgt]
lemma small_eq {N : ℕ} (h : N ≤ p) :
    sm clr c p N = src clr c p N := by
  apply filter_true_of_mem
  intro n hn q hq hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact (Nat.le_of_dvd hl hd).trans (hu.trans h)
lemma reserve_step (hp : p.Prime) (hc : clr p = c) (hprev : Prev clr c s p)
    (hb : b.Prime) (hsb : s < b) (hbp : b < p) (N : ℕ) :
    (sm clr c s N).card + (sm clr c s (N/p)).card ≤ (sm clr c p N).card := by
  have hNK : b*(N/p) ≤ N := (Nat.mul_le_mul_right _ hbp.le).trans (Nat.mul_div_le N p)
  apply (reserve clr c hp hb hsb le_rfl hbp hNK).trans
  unfold sm
  rw [next_src clr c hp hc hprev]
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
    fun q hq hd => ((mem_filter.mp hn).2 q hq hd).trans hbp.le⟩
end
end Erdos708.Double.PDisc
end

-- PDiscBounds.lean
section
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section
variable (clr : ℕ → Bool) (bal : Paired clr) (c : Bool) {s p : ℕ}
include bal in
theorem disc (p : ℕ) (ep : Endpoint clr c p) (N : ℕ) (hN : 0 < N) (z : ℤ) :
    (src clr c p N).card ≤ (tgt clr c p z N).card + (sm clr c p N).card ∧
    (tgt clr c p z N).card + 1 ≤ (src clr c p N).card + (sm clr c p N).card := by
  induction p using Nat.strong_induction_on generalizing N z with
  | ind p ih =>
    have hu := unit clr c p N hN
    rcases ep with rfl | ⟨hp,hc⟩
    · obtain ⟨hs,ht⟩ := cutoff_zero clr c N z
      omega
    obtain ⟨s,es,hs,hprev⟩ := previous clr c hp.pos
    obtain ⟨w,hl,hr⟩ := cut_tgt clr c hp hs N z
    have ha := cut_src clr c hp hs N
    rw [← next_src clr c hp hc hprev] at ha
    rw [← next_tgt clr c hp hc hprev] at hl hr
    rcases es with rfl | ⟨hsp,hsc⟩
    · obtain ⟨sa,ta⟩ := cutoff_zero clr c N z
      obtain ⟨sb,tb⟩ := cutoff_zero clr c (N/p) w
      omega
    obtain ⟨b,hb,hsb,hbp,_⟩ := bal s p hsp hp hs (hsc.trans hc.symm)
    have hres := reserve_step clr c hp hc hprev hb hsb hbp N
    obtain ⟨ha₁,ha₂⟩ := ih s hs (Or.inr ⟨hsp,hsc⟩) N hN z
    by_cases hk : N/p = 0
    · have hnp := (Nat.div_lt_iff_lt_mul hp.pos).mp (show N/p < 1 by omega)
      rw [one_mul] at hnp
      have he := small_eq clr c hnp.le
      rw [hk] at ha hl hr
      obtain ⟨h₁,h₂⟩ := no_elements clr c s w
      rw [he] at hres ⊢
      omega
    obtain ⟨hb₁,hb₂⟩ := ih s hs (Or.inr ⟨hsp,hsc⟩) (N/p) (Nat.pos_of_ne_zero hk) w
    omega
include bal in
lemma extra_bound (ep : Endpoint clr c s) (hp : p.Prime) (hs : s < p) (N : ℕ)
    (hN : 0 < N) (z : ℤ) :
    (A clr c s p N).card ≤ (B clr c s p z N).card +
      (sm clr c s N).card + (sm clr c s (max 1 (N/p))).card := by
  obtain ⟨w,hl,hr⟩ := cut_tgt clr c hp hs N z
  have ha := cut_src clr c hp hs N
  have h₁ := (disc clr bal c s ep N hN z).1
  by_cases hk : N/p = 0
  · rw [hk] at ha hr ⊢
    obtain ⟨h₃,h₄⟩ := no_elements clr c s w
    have h₅ := unit clr c s (max 1 0) (by decide)
    omega
  rw [max_eq_right (show 1 ≤ N/p from Nat.pos_of_ne_zero hk)]
  have h₂ := (disc clr bal c s ep (N/p) (Nat.pos_of_ne_zero hk) w).2
  omega
end
end Erdos708.Double.PDisc
end

-- PDisc.lean
section
namespace Erdos708.Double.PDisc
open Finset
open scoped Classical
noncomputable section
lemma tiny_cut (clr : ℕ → Bool) (bal : Paired clr) (c : Bool) {s t p N : ℕ} (z : ℤ)
    (ep : Endpoint clr c s) (hs : s < t) (ht : t = 1 ∨ t.Prime) (hp : t < p) (hpp : p.Prime) :
    ((A clr c s p N).filter fun n => ¬tiny t n).card ≤ (B clr c s p z N).card := by
  by_cases hN : N ≤ t
  · have hem : ((A clr c s p N).filter fun n => ¬tiny t n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      simp only [A, src, mem_filter, mem_Icc] at hn
      exact hn.2 (fun _ _ hd => (Nat.le_of_dvd hn.1.1.1.1 hd).trans (hn.1.1.1.2.trans hN))
    simp [hem]
  have sum := card_filter_add_card_filter_not (s := A clr c s p N) (tiny t)
  rcases ht with rfl | ht
  · have he : s = 0 := by omega
    subst s
    have h1 : 1 ≤ ((A clr c 0 p N).filter (tiny 1)).card := by
      apply card_pos.mpr
      refine ⟨1,?_⟩
      simp only [A, src, mem_filter, mem_Icc]
      exact ⟨⟨⟨⟨le_rfl,by omega⟩, fun q hq _ _ => hq.not_dvd_one⟩,
        hpp.not_dvd_one⟩, fun q hq hd => (hq.not_dvd_one hd).elim⟩
    have ha := cut_src clr c hpp (show 0 < p by omega) N
    obtain ⟨w,_,hr⟩ := cut_tgt clr c hpp (show 0 < p by omega) N z
    obtain ⟨ha₁,hb₁⟩ := cutoff_zero clr c N z
    obtain ⟨ha₂,hb₂⟩ := cutoff_zero clr c (N/p) w
    omega
  have bound := extra_bound clr bal c ep hpp (lt_trans hs hp) N (by omega) z
  have hNK : t * max 1 (N/p) ≤ N := by
    rcases le_total 1 (N/p) with h | h
    · rw [max_eq_right h]
      exact (Nat.mul_le_mul_right (N/p) hp.le).trans (Nat.mul_div_le N p)
    rw [max_eq_left h, Nat.mul_one]
    omega
  have hres := reserve clr c hpp ht hs le_rfl hp hNK
  omega
theorem exactBound (clr : ℕ → Bool) (bal : Paired clr) (c : Bool) (t p N : ℕ) (z : ℤ)
    (ht : t = 1 ∨ (t.Prime ∧ clr t = c)) (hp : t < p) (hpp : p.Prime) :
    ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ q ∣ n) ∧ ¬ p ∣ n ∧ ∃ r : ℕ, r.Prime ∧ t < r ∧ r ∣ n)).card ≤
    ((Finset.Ico z (z+(N:ℤ))).filter (fun x : ℤ ↦ (∀ q : ℕ, q.Prime → clr q = c → q < t → ¬ (q:ℤ) ∣ x) ∧ ¬ (p:ℤ) ∣ x)).card := by
  have htp : 0 < t := ht.elim (fun h => by omega) (fun h => h.1.pos)
  obtain ⟨s,ep,hs,hprev⟩ := previous clr c htp
  refine le_trans (card_le_card ?_) ((tiny_cut clr bal c (N := N) z ep hs
    (ht.imp_right And.left) hp hpp).trans (card_le_card ?_))
  · intro n hn
    simp only [A, src, mem_filter] at hn ⊢
    obtain ⟨hn,hq,hnp,r,hr,htr,hd⟩ := hn
    exact ⟨⟨⟨hn,fun q hq' hc hqs => hq q hq' hc ((hprev q hq' hc).mpr hqs)⟩, hnp⟩,
      fun h => htr.not_ge (h r hr hd)⟩
  intro x hx
  simp only [B, tgt, mem_filter] at hx ⊢
  obtain ⟨⟨hx,hq⟩,hxp⟩ := hx
  exact ⟨hx, fun q hq' hc hqt => hq q hq' hc ((hprev q hq' hc).mp hqt), hxp⟩
end
end Erdos708.Double.PDisc
end

-- DoubleRoughOnly.lean
section
namespace Erdos708.Double
open Finset
theorem canonical_color_comparison : Problem.ColorComparison primeColor := by
  intro c t p N z ht hp hpp
  exact PDisc.exactBound primeColor paired_color c t p N z ht hp hpp
theorem erdos708_of_sieve (hrough : Problem.RoughComparison)
    (A : Finset ℕ) (h : A.Nonempty) (hA : ∀ a ∈ A, 2 ≤ a) (z : ℤ) :
    ∃ B ⊆ Finset.Ico z (z+(A.max' h:ℤ)), B.card ≤ 2*A.card ∧
      ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ b ∈ B, b :=
  erdos708_of_comparisons hrough canonical_color_comparison A h hA z
end Erdos708.Double
end

-- DeepMind708Bridge.lean
section
namespace Erdos708
open Finset Filter
theorem formalConjectures_cover_of_sieve (hrough : Double.Problem.RoughComparison)
    (A : Finset ℕ) (hA : ∀ a ∈ A, 2 ≤ a) (start : ℕ) :
    HasProductCover A start (2*A.card) := by
  let W := A.sup id
  have hW : ∀ a ∈ A, 0 < a ∧ a ≤ W :=
    fun a ha ↦ ⟨by have := hA a ha; omega, Finset.le_sup (f := id) ha⟩
  obtain ⟨B,hB,hcard,hdiv⟩ := Double.factorTwo_of_comparisons hrough
    Double.canonical_color_comparison A ((start:ℤ)+1) W hW
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h ↦ Int.ofNat_inj.mp h⟩
  let C := (window start W).filter fun x ↦ e x ∈ B
  have hmap : C.map e = B := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hx).2
    · intro hy
      have hh := mem_Ico.mp (hB hy)
      have hy0 : 0 ≤ y := by omega
      have hf : e y.toNat = y := Int.toNat_of_nonneg hy0
      refine mem_map.mpr ⟨y.toNat,mem_filter.mpr ⟨?_,hf.symm ▸ hy⟩,hf⟩
      apply mem_Icc.mpr
      constructor <;> omega
  have hcardC : C.card ≤ 2 * A.card := by simpa [← hmap] using hcard
  refine ⟨C,filter_subset _ _,hcardC,?_⟩
  rw [← hmap,Finset.prod_map] at hdiv
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod] at hdiv
  rw [Nat.cast_prod, Nat.cast_prod]
  exact hdiv
theorem formalConjectures_two_n_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ n : ℕ, g n ≤ 2 * n := by
  intro n
  apply Nat.sInf_le
  intro A hn hA start
  simpa only [hn] using formalConjectures_cover_of_sieve hrough A hA start
theorem formalConjectures_main_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (2 + ε) * (n : ℝ) := by
  intro ε hε
  filter_upwards [] with n
  have h : (g n : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast formalConjectures_two_n_of_sieve hrough n
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]
end Erdos708
end

-- DeepMind4388Bridge.lean
section
namespace Erdos708.FC4388Draft
def HasCoveringSize (n k : ℕ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ m : ℕ, 0 < m →
      ∃ B ⊆ Finset.Ico m (m + A.sup id), B.card ≤ k ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b
def IsMinCoveringSize (g : ℕ → ℕ) : Prop :=
  ∀ n, IsLeast {k | HasCoveringSize n k} (g n)
theorem window_eq_Ico (start length : ℕ) :
    Erdos708.window start length = Finset.Ico (start + 1) (start + 1 + length) := by
  ext x
  simp only [Erdos708.window, Finset.mem_Icc, Finset.mem_Ico]
  omega
theorem coveringSize_iff (n k : ℕ) :
    HasCoveringSize n k ↔ Erdos708.HasCoveringSize n k := by
  constructor
  · intro h A hcard hA start
    rw [Erdos708.HasProductCover, window_eq_Ico]
    exact h A hcard hA (start+1) (Nat.succ_pos _)
  · intro h A hcard hA m hm
    obtain ⟨B,hB,hcardB,hdiv⟩ := h A hcard hA (m-1)
    have hwin : Erdos708.window (m-1) (A.sup id) = Finset.Ico m (m+A.sup id) := by
      rw [window_eq_Ico, show m - 1 + 1 = m by omega]
    exact ⟨B,hwin ▸ hB,hcardB,hdiv⟩
theorem g_isMinCoveringSize_of_sieve (hrough : Double.Problem.RoughComparison) :
    IsMinCoveringSize Erdos708.g := by
  intro n
  let S : Set ℕ := {k : ℕ | Erdos708.HasCoveringSize n k}
  have htop : 2*n ∈ S := by
    intro A hcard hA start
    simpa only [hcard] using formalConjectures_cover_of_sieve hrough A hA start
  refine ⟨(coveringSize_iff n _).mpr (Nat.sInf_mem ⟨2*n, htop⟩), ?_⟩
  intro k hk
  exact Nat.sInf_le ((coveringSize_iff n k).mp hk)
theorem parts_ii_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∀ n, g n ≤ 2 * n := by
  intro g hg n
  apply (hg n).2
  apply (coveringSize_iff n _).mpr
  intro A hcard hA start
  simpa only [hcard] using formalConjectures_cover_of_sieve hrough A hA start
end Erdos708.FC4388Draft
end

-- DeepMind4388Asymptotic.lean
section
namespace Erdos708.FC4388Draft
open Filter
open scoped Asymptotics
theorem parts_i_of_sieve (hrough : Double.Problem.RoughComparison) :
    ∀ g : ℕ → ℕ, IsMinCoveringSize g →
    ∃ E : ℕ → ℝ, E =o[atTop] (fun _ => (1 : ℝ)) ∧
      ∀ n, (g n : ℝ) ≤ (2 + E n) * n := by
  intro g hg
  refine ⟨fun _ ↦ 0,Asymptotics.isLittleO_zero _ _,?_⟩
  intro n
  simp only [add_zero]
  exact_mod_cast parts_ii_of_sieve hrough g hg n
end Erdos708.FC4388Draft
end
