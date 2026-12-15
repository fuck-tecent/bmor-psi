import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ProbeCalculus.Series
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι}
structure Series (u : Ultrafilter ι) where
  lab : ι → PriceModel
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationSamples
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
open scoped Classical
variable {ι : Type} {Tag : Type 1}
inductive Address (Args : Tag → ι → Type)
  | root
  | fresh (r : ℕ) (tag : Tag) (n : ℕ) (f : ∀ i, (Fin n → ℕ) → Args tag i)
      (children : Fin n → Address Args)
abbrev Sample (Args : Tag → ι → Type) := Address Args → ℕ
variable {Args : Tag → ι → Type}
def Address.nonce : Address Args → ℕ
  | .root => 0
  | .fresh r _ _ _ _ => r
def Address.request : Address Args → Option (Σ tag, ∀ i, Sample Args → Args tag i)
  | .root => none
  | .fresh _ tag _ f children => some ⟨tag, fun i ω => f i (ω ∘ children)⟩
structure Projection (Args : Tag → ι → Type) (C : ι → Type) where
  map : ∀ i, Sample Args → C i
  surj : ∀ i, Function.Surjective (map i)
  supp : Finset (Address Args)
  dep : ∀ i ⦃ω ω'⦄, Set.EqOn ω ω' supp → map i ω = map i ω'
variable {C : ι → Type} (p : Projection Args C)
theorem Projection.exists_address (tag : Tag) (x : ∀ i, C i → Args tag i) :
    ∃ a ∉ p.supp, a.request = some ⟨tag, fun i ω => x i (p.map i ω)⟩ := by
  obtain ⟨r,hr⟩ := Infinite.exists_notMem_finset (p.supp.image Address.nonce)
  let n := Fintype.card p.supp
  let e : Fin n ≃ p.supp := (Fintype.equivFin p.supp).symm
  let c := Subtype.val ∘ e
  have hc := Subtype.val_injective.comp e.injective
  refine ⟨Address.fresh r tag n (fun i y => x i (p.map i (Function.extend c y 0))) c,
    fun h => hr (Finset.mem_image_of_mem _ h), ?_⟩
  rw [Address.request]
  congr 2
  funext i ω
  apply congrArg (x i)
  apply p.dep
  intro a ha
  obtain ⟨k,rfl⟩ : ∃ k, c k = a := ⟨e.symm ⟨a,ha⟩, by simp [c]⟩
  exact hc.extend_apply _ _ _
variable (Y : ι → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
def letter (a : Address Args) (i : ι) (ω : Sample Args) : Y i :=
  (exists_surjective_nat (Y i)).choose (ω a)
def Projection.root : Projection Args Y where
  map := letter Y .root
  surj i y := by
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec y
    exact ⟨fun _ => r, hr⟩
  supp := {.root}
  dep i _ _ e := congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_singleton_self _)
def Projection.fresh (a : Address Args) (ha : a ∉ p.supp) :
    Projection Args (fun i => C i × Y i) where
  map i ω := (p.map i ω, letter Y a i ω)
  surj i z := by
    obtain ⟨ω,hω⟩ := p.surj i z.1
    obtain ⟨r,hr⟩ := (exists_surjective_nat (Y i)).choose_spec z.2
    refine ⟨Function.update ω a r, Prod.ext ((p.dep i ?_).trans hω) ?_⟩
    · exact fun _ hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
    · simpa only [letter, Function.update_self] using hr
  supp := insert a p.supp
  dep i _ _ e := Prod.ext (p.dep i (fun _ h => e (Finset.mem_insert_of_mem h)))
    (congrArg (exists_surjective_nat (Y i)).choose (e <| Finset.mem_insert_self ..))
end OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Validity
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι}
structure Good {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    (b : Body K X) (ε : ℝ) : Prop where
  sep : b.Sep
  taps : ∃ s, b ≤ Body.taps K s id
  neg : (b.comap (fun x => -x)).FrameLE b ε
  shear :
    (b.comap Prod.fst + b.comap (fun p : X × X => p.1 + p.2)).FrameLE
      (b.comap Prod.fst + b.comap Prod.snd) ε
def Valid (L : Series u) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, Good (b i) ε
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SeriesProducts
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}
abbrev Series.pack (L : ι → Series v) : Series (tensor u v) :=
  ⟨fun z => (L z.1).lab z.2⟩
variable {L : ι → Series v}
variable {X : ι → κ → Type}
theorem valid_pack {u : Ultrafilter ι}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    Valid (Series.pack u L) (fun z => b z.1 z.2) := by
  intro ε hε
  exact (h.mono fun _ hi => hi ε hε : ∀ᶠ i in u, ∀ᶠ j in v, Good (b i j) ε)
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Sector
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Sector
def Apart (I J : Sector) : Prop :=
  I.hi ≤ J.lo ∨ J.hi ≤ I.lo
def Split (I J K : Sector) : Prop :=
  I.lo = J.lo ∧ J.hi = K.lo ∧ K.hi = I.hi
structure Partition (I : Sector) (p : Finset Sector) : Prop where
  le : ∀ ⦃J⦄, J ∈ p → J ≤ I
  apart : ∀ ⦃J⦄, J ∈ p → ∀ ⦃K⦄, K ∈ p → J ≠ K → J.Apart K
  cover : ∀ r ∈ I, ∃ J ∈ p, r ∈ J
variable {I J K : Sector}
theorem Apart.symm (h : I.Apart J) : J.Apart I := or_comm.mp h
theorem Split.left_le (h : I.Split J K) : J ≤ I :=
  le_iff.mpr ⟨h.1.le, h.2.1.le.trans (K.lt.le.trans h.2.2.le)⟩
theorem Split.right_le (h : I.Split J K) : K ≤ I :=
  le_iff.mpr ⟨h.1.le.trans (J.lt.le.trans h.2.1.le), h.2.2.le⟩
theorem Split.apart (h : I.Split J K) : J.Apart K := .inl h.2.1.le
end OAI.NumberTheory.Beal.Cone.Sector
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Partition
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Sector
variable {I J K I' J' : Sector} {p q : Finset Sector}
theorem Apart.mono (h : I.Apart J) (hi : I' ≤ I) (hj : J' ≤ J) :
    I'.Apart J' := by
  rw [le_iff] at hi hj
  exact h.imp (fun l => hi.2.trans (l.trans hj.1)) (fun l => hj.2.trans (l.trans hi.1))
theorem not_apart_self (I : Sector) : ¬I.Apart I := by
  simp [Apart, I.lt]
theorem Apart.not_le (h : I.Apart J) : ¬ I ≤ J :=
  fun hij => not_apart_self I (h.mono le_rfl hij)
theorem Apart.ne (h : I.Apart J) : I ≠ J :=
  fun e => h.not_le e.le
theorem Split.left_ne (h : I.Split J K) : J ≠ I :=
  fun e => h.apart.symm.not_le (h.right_le.trans e.ge)
theorem Split.right_ne (h : I.Split J K) : K ≠ I :=
  fun e => h.apart.not_le (h.left_le.trans e.ge)
theorem Split.mem (h : I.Split J K) (r : ℝ) :
    r ∈ I ↔ r ∈ J ∨ r ∈ K := by
  refine ⟨fun hr => ?_, fun e => e.elim (fun a => h.left_le a) (fun a => h.right_le a)⟩
  rcases le_total r J.hi with h' | h'
  · exact .inl ⟨h.1.ge.trans hr.1, h'⟩
  · exact .inr ⟨h.2.1.ge.trans h', hr.2.trans h.2.2.ge⟩
theorem Split.eq_sup (h : I.Split J K) : I = J ⊔ K := by
  refine le_antisymm ?_ (sup_le h.left_le h.right_le)
  intro r hr
  exact ((h.mem r).mp hr).elim (fun a => (le_sup_left (a := J) (b := K)) a)
    (fun a => (le_sup_right (a := J) (b := K)) a)
theorem split_sup (h : J.hi = K.lo) : (J ⊔ K).Split J K :=
  ⟨min_eq_left (J.lt.le.trans h.le), h, (max_eq_right (h.le.trans K.lt.le)).symm⟩
theorem split_of_left (hl : I.lo = J.lo) (hh : J.hi < I.hi) :
    ∃ K, I.Split J K :=
  ⟨⟨_,_,hh⟩, hl, rfl, rfl⟩
theorem split_of_right (hl : I.lo < K.lo) (hh : K.hi = I.hi) :
    ∃ J, I.Split J K :=
  ⟨⟨_,_,hl⟩, rfl, rfl, hh⟩
def Bisect (I J K : Sector) : Prop :=
  I.Split J K ∨ I.Split K J
theorem Split.bisect (h : I.Split J K) : I.Bisect J K := .inl h
theorem Bisect.symm (h : I.Bisect J K) : I.Bisect K J := or_comm.mp h
theorem Bisect.left_le (h : I.Bisect J K) : J ≤ I :=
  h.elim Split.left_le Split.right_le
theorem Bisect.right_le (h : I.Bisect J K) : K ≤ I :=
  h.symm.left_le
theorem Bisect.apart (h : I.Bisect J K) : J.Apart K :=
  h.elim Split.apart fun e => e.apart.symm
theorem Bisect.mem (h : I.Bisect J K) (r : ℝ) :
    r ∈ I ↔ r ∈ J ∨ r ∈ K :=
  h.elim (fun e => e.mem r) fun e => (e.mem r).trans or_comm
theorem subsector_induction {motive : ∀ I : Sector, J ≤ I → Prop} (h : J ≤ I)
    (self : motive J le_rfl)
    (split : ∀ {I I' K : Sector} (s : I.Bisect I' K) (h : J ≤ I'),
      (∀ U ≤ I, J.Apart U → U ≤ I' ∨ U ≤ K) →
      motive I' h → motive I (h.trans s.left_le)) :
    motive I h := by
  have left : ∀ {I : Sector} (h : J ≤ I), J.hi = I.hi → motive I h := by
    intro I h hh
    rcases (le_iff.mp h).1.eq_or_lt with hl | hl
    · obtain rfl : I = J := Sector.ext hl hh.symm
      exact self
    obtain ⟨K,s⟩ := split_of_right hl hh
    refine split (.inr s) le_rfl ?_ self
    intro U hu ha
    right
    refine le_iff.mpr ⟨s.1.ge.trans (le_iff.mp hu).1, ?_⟩
    rw [s.2.1]
    exact ha.resolve_left (not_le.mpr
      (U.lt.trans_le ((le_iff.mp hu).2.trans hh.ge)))
  rcases (le_iff.mp h).2.eq_or_lt with hh | hh
  · exact left h hh
  let I' : Sector := ⟨I.lo, J.hi, lt_of_le_of_lt (le_iff.mp h).1 J.lt⟩
  have h' : J ≤ I' := le_iff.mpr ⟨(le_iff.mp h).1,le_rfl⟩
  obtain ⟨K,s⟩ := split_of_left (I := I) (J := I') rfl hh
  refine split (.inl s) h' ?_ (left h' rfl)
  intro U hu ha
  rcases ha with a | a
  · exact .inr <| le_iff.mpr ⟨s.2.1.ge.trans a, (le_iff.mp hu).2.trans s.2.2.ge⟩
  · exact .inl <| le_iff.mpr ⟨(le_iff.mp hu).1, a.trans J.lt.le⟩
theorem partition_singleton (I : Sector) : I.Partition {I} where
  le := by simp
  apart := by simp
  cover := by simp
theorem Partition.nonempty (h : I.Partition p) : p.Nonempty := by
  obtain ⟨_,hj,_⟩ := h.cover _ I.lo_mem
  exact ⟨_,hj⟩
theorem Partition.disjoint (hp : I.Partition p) (hq : J.Partition q)
    (h : I.Apart J) : Disjoint p q :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    not_apart_self _ (h.mono (hp.le hi) (hq.le hj))
theorem Partition.eq_singleton (hp : I.Partition p) (hi : I ∈ p) :
    p = {I} := by
  ext J
  rw [Finset.mem_singleton]
  refine ⟨fun hj => ?_, fun e => e.symm ▸ hi⟩
  by_contra ne
  exact (hp.apart hj hi ne).not_le (hp.le hj)
section
variable [DecidableEq Sector]
theorem Bisect.union (h : I.Bisect J K) (hp : J.Partition p) (hq : K.Partition q) :
    I.Partition (p ∪ q) where
  le _ hm :=
    (Finset.mem_union.mp hm).elim
      (fun a => (hp.le a).trans h.left_le)
      (fun a => (hq.le a).trans h.right_le)
  apart := by
    intro _ hm _ hn ne
    rcases Finset.mem_union.mp hm with a | a <;>
      rcases Finset.mem_union.mp hn with b | b
    · exact hp.apart a b ne
    · exact h.apart.mono (hp.le a) (hq.le b)
    · exact h.apart.symm.mono (hq.le a) (hp.le b)
    · exact hq.apart a b ne
  cover := by
    intro r hr
    rcases (h.mem r).mp hr with a | a
    · obtain ⟨_,hJ,e⟩ := hp.cover r a
      exact ⟨_, Finset.mem_union.mpr (.inl hJ), e⟩
    · obtain ⟨_,hK,e⟩ := hq.cover r a
      exact ⟨_, Finset.mem_union.mpr (.inr hK), e⟩
theorem Bisect.insert (h : I.Bisect J K) (hp : K.Partition p) :
    I.Partition (insert J p) := by
  simpa using h.union (partition_singleton J) hp
theorem Bisect.pair (h : I.Bisect J K) : I.Partition {J,K} :=
  h.insert (partition_singleton K)
theorem Split.pair (h : I.Split J K) : I.Partition {J,K} :=
  h.bisect.pair
theorem Partition.split_off (hp : I.Partition p) (s : I.Split J K)
    (hj : J ∈ p) : K.Partition (p.erase J) := by
  constructor
  · intro U hU
    obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hU
    obtain ⟨h₁,h₂⟩ := le_iff.mp (hp.le hu)
    have lo := (hp.apart hu hj ne).resolve_left
      (not_le.mpr (lt_of_le_of_lt (s.1.ge.trans h₁) U.lt))
    exact le_iff.mpr ⟨s.2.1.ge.trans lo, h₂.trans s.2.2.ge⟩
  · exact fun _ hu _ hv => hp.apart (Finset.mem_of_mem_erase hu) (Finset.mem_of_mem_erase hv)
  · have hcl : IsClosed (⋃ U ∈ p.erase J, (U : Set ℝ)) :=
      (p.erase J).finite_toSet.isClosed_biUnion fun U _ => U.isClosed
    have hin : Set.Ioc K.lo K.hi ⊆ ⋃ U ∈ p.erase J, (U : Set ℝ) := by
      intro r hr
      have hrk : r ∈ K := ⟨hr.1.le, hr.2⟩
      obtain ⟨U,hu,hru⟩ := hp.cover r (s.right_le hrk)
      have ne : U ≠ J := by
        rintro rfl
        exact hr.1.not_ge (hru.2.trans s.2.1.le)
      exact Set.mem_iUnion₂.mpr ⟨U, Finset.mem_erase.mpr ⟨ne,hu⟩, hru⟩
    have hcov := closure_minimal hin hcl
    rw [closure_Ioc K.lt.ne] at hcov
    intro r hr
    obtain ⟨U,hU,e⟩ := Set.mem_iUnion₂.mp (hcov hr)
    exact ⟨U,hU,e⟩
theorem Partition.induction
    {motive : ∀ I p, Partition I p → Prop} (h : I.Partition p)
    (singleton : ∀ I, motive I {I} (partition_singleton I))
    (split : ∀ {I J K p} (s : Split I J K) (hp : Partition K p),
      J ∉ p → motive K p hp →
      motive I (insert J p) (s.bisect.insert hp)) :
    motive I p h := by
  induction p using Finset.strongInductionOn generalizing I with
  | _ p ih =>
    obtain ⟨J,hj,e⟩ := h.cover _ I.lo_mem
    obtain ⟨hl,hh⟩ := le_iff.mp (h.le hj)
    have lo := hl.antisymm e.1
    rcases hh.eq_or_lt with eq | lt
    · obtain rfl := Sector.ext lo eq.symm
      obtain rfl := h.eq_singleton hj
      exact singleton _
    obtain ⟨K,s⟩ := split_of_left lo lt
    have hc := split s (h.split_off s hj) (Finset.notMem_erase _ _)
      (ih _ (Finset.erase_ssubset hj) _)
    simpa only [Finset.insert_erase hj] using hc
end
theorem Partition.sum {α : Type*} [AddCommMonoid α] (hp : I.Partition p)
    (f : Sector → α)
    (hf : ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K) :
    f I = ∑ J ∈ p, f J := by
  classical
  induction hp using Partition.induction with
  | singleton => simp
  | split s _ hn ih => rw [hf s, ih, Finset.sum_insert hn]
theorem Split.mass (h : I.Split J K) : I.mass = J.mass + K.mass := by
  rw [h.eq_sup]
  exact mass_add h.2.1
theorem Split.width (h : I.Split J K) (f : ℝ → ℝ)
    (hf : Continuous f := by fun_prop) :
    I.width f = J.width f + K.width f := by
  rw [h.eq_sup]
  exact width_split J h.2.1 hf
theorem Split.dot (h : I.Split J K) (a : Plane) :
    I.dot a = J.dot a + K.dot a :=
  h.width _ (continuous_temp a)
theorem Split.w (h : I.Split J K) (S : Finset Plane) :
    I.w S = J.w S + K.w S :=
  h.width _ (continuous_topTemp S)
theorem Partition.mass (h : I.Partition p) :
    I.mass = ∑ J ∈ p, J.mass :=
  h.sum _ fun _ _ _ s => s.mass
theorem Partition.width (h : I.Partition p) (f : ℝ → ℝ)
    (hf : Continuous f := by fun_prop) :
    I.width f = ∑ J ∈ p, J.width f :=
  h.sum (·.width f) fun _ _ _ s => s.width f hf
theorem Partition.dot (h : I.Partition p) (a : Plane) :
    I.dot a = ∑ J ∈ p, J.dot a :=
  h.width _ (continuous_temp a)
theorem Partition.w (h : I.Partition p) (S : Finset Plane) :
    I.w S = ∑ J ∈ p, J.w S :=
  h.width _ (continuous_topTemp S)
end OAI.NumberTheory.Beal.Cone.Sector
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.RawProbes
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
structure Ctx (L : Series u) (C : ι → Type)
    [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] where
  A : ∀ i, Env (C i)
  b : ∀ i, Body (L.lab i) (C i)
  sep : ∀ᶠ i in u, (b i).Sep
namespace Ctx
theorem ext {Γ Δ : Ctx L C} (hA : Γ.A = Δ.A) (hb : Γ.b = Δ.b) : Γ = Δ := by
  cases Γ
  cases Δ
  congr
def price (Γ : Ctx L C) : Asymptotic u :=
  Asymptotic.mk u fun i => (Γ.b i).cost (Γ.A i)
def prod (Γ : Ctx L C) (Δ : Ctx L D) : Ctx L (fun i => C i × D i) where
  A i := (Γ.A i).prod (Δ.A i)
  b i := (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd
  sep := by
    filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd
def more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Ctx L C where
  A := Γ.A
  b i := Γ.b i + b i
  sep := Γ.sep.mono fun _ h => h.add_right _
def shift (Γ : Ctx L C) (s : ι → Plane) : Ctx L C where
  A := Γ.A
  b i := (Γ.b i).shift (s i)
  sep := Γ.sep.mono fun _ h => h.shift _
@[simp] theorem prod_A (Γ : Ctx L C) (Δ : Ctx L D) (i : ι) :
    (Γ.prod Δ).A i = (Γ.A i).prod (Δ.A i) := rfl
@[simp] theorem prod_b (Γ : Ctx L C) (Δ : Ctx L D) (i : ι) :
    (Γ.prod Δ).b i = (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd := rfl
@[simp] theorem more_A (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    (Γ.more b).A = Γ.A := rfl
@[simp] theorem more_b (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (i : ι) :
    (Γ.more b).b i = Γ.b i + b i := rfl
@[simp] theorem shift_A (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).A = Γ.A := rfl
@[simp] theorem shift_b (Γ : Ctx L C) (s : ι → Plane) (i : ι) :
    (Γ.shift s).b i = (Γ.b i).shift (s i) := rfl
def Typed (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Typed I (x i)
def Local (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Local (A i) (x i)
structure Ext (Γ : Ctx L C) (Δ : Ctx L D) (f : ∀ i, D i → C i) : Prop where
  local' : Δ.Local Γ.A f
  more : ∀ᶠ i in u, ∃ b', Δ.b i = (Γ.b i).comap (f i) + b'
structure Iso (Γ : Ctx L C) (Δ : Ctx L D) (e : ∀ i, D i ≃ C i) : Prop where
  env : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i)
  body : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (e i)
def Free (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    (Δ.more (fun i => (b i).comap (f i))).price = Δ.price
def At (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) : Prop :=
  Γ.Free (fun i => Body.tap (L.lab i) (s i) (x i))
def Assigns (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  Γ.Local A x ∧ Γ.At 0 x
end Ctx
structure AdditiveEnv {X : Type} [AddCommGroup X] (A : Env X) : Prop where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I (x + y) (x' + y')
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')
structure Raw (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  B : ∀ i, Env (Y i)
  addB : ∀ i, AdditiveEnv (B i)
  b : ∀ i, Body (L.lab i) (X i × Y i)
  valid : Valid L b
instance [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (P : Raw L X) (i : ι) : Finite (P.Y i) := P.fin i
instance [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (P : Raw L X) (i : ι) : AddCommGroup (P.Y i) := P.grp i
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
theorem valid_sep {b : ∀ i, Body (L.lab i) (X i)}
    (h : Valid L b) : ∀ᶠ i in u, (b i).Sep :=
  (h _ one_pos).mono fun _ g => g.sep
theorem Raw.sep (P : Raw L X) : ∀ᶠ i in u, (P.b i).Sep :=
  valid_sep P.valid
def Raw.seed (P : Raw L X) : Ctx L P.Y where
  A := P.B
  b i := (P.b i).comap fun y => (0, y)
  sep := P.sep.mono fun _ h => h.comap (fun _ _ e => congrArg Prod.snd e)
@[simp] theorem Raw.seed_A (P : Raw L X) : P.seed.A = P.B := rfl
@[simp] theorem Raw.seed_b (P : Raw L X) (i : ι) :
    P.seed.b i = (P.b i).comap (fun y => (0, y)) := rfl
namespace Ctx
def att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Ctx L (fun i => C i × P.Y i) where
  A i := (Γ.A i).prod (P.B i)
  b i := (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2))
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    have h : ((P.b i).comap (fun p => (x i p.1, p.2))).Encodes Prod.snd :=
      (hp.encodes_comap _).mono fun _ _ e => (Prod.mk.inj e).2
    exact ((hg.encodes_comap _).add_right _).pair (h.add_left _)
@[simp] theorem att_A (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (i : ι) :
    (Γ.att P x).A i = (Γ.A i).prod (P.B i) := rfl
@[simp] theorem att_b (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (i : ι) :
    (Γ.att P x).b i =
      (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2)) := rfl
def inc (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Asymptotic u :=
  (Γ.att P x).price - Γ.price - P.seed.price
def Supplies (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    Δ.inc P (fun i d => x i (f i d)) = 0
def Occurs (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∃ y : ∀ i, C i → P.Y i, Γ.Local P.B y ∧
    Γ.Free (fun i => (P.b i).comap fun c => (x i c, y i c))
end Ctx
namespace Raw
variable {κ : Type} {v : Ultrafilter κ}
abbrev pack (u : Ultrafilter ι) {L : ι → Series v} {X : ι → κ → Type}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    (P : ∀ i, Raw (L i) (X i)) :
    Raw (Series.pack u L) (fun z => X z.1 z.2) where
  Y z := (P z.1).Y z.2
  B z := (P z.1).B z.2
  addB z := (P z.1).addB z.2
  b z := (P z.1).b z.2
  valid := valid_pack (Eventually.of_forall fun i => (P i).valid)
end Raw
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationChart
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
namespace Saturation
structure Tag (L : Series u) where
  X : ι → Type
  [fin : ∀ i, Finite (X i)]
  [grp : ∀ i, AddCommGroup (X i)]
  probe : Raw L X
instance (T : Tag L) (i : ι) : Finite (T.X i) := T.fin i
instance (T : Tag L) (i : ι) : AddCommGroup (T.X i) := T.grp i
abbrev Args (L : Series u) : Tag L → ι → Type := Tag.X
end Saturation
abbrev Samples (L : Series u) := Saturation.Sample (Saturation.Args L)
namespace Saturation
structure Chart (L : Series u) where
  C : ι → Type
  [fin : ∀ i, Finite (C i)]
  [ne : ∀ i, Nonempty (C i)]
  ctx : Ctx L C
  proj : Projection (Args L) C
instance (T : Chart L) (i : ι) : Finite (T.C i) := T.fin i
instance (T : Chart L) (i : ι) : Nonempty (T.C i) := T.ne i
def Chart.root (Γ : Ctx L C) : Chart L where
  C := C
  ctx := Γ
  proj := Projection.root C
structure Edge (c : Chart L) where
  tag : Tag L
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  addr : Address (Args L)
  fresh : addr ∉ c.proj.supp
  request : addr.request = some ⟨tag, fun i ω => x i (c.proj.map i ω)⟩
variable {c d e : Chart L}
theorem Edge.addr_injective : Function.Injective (Edge.addr (c := c)) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst (Option.some.inj (hx.symm.trans hx'))
  have hmap := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun (congrFun hmap i) ω
  rfl
def Edge.target (f : Edge c) : Chart L where
  C i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh
structure Iso (c d : Chart L) where
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp
inductive Step (c : Chart L) : Chart L → Prop where
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target
instance : Preorder (Chart L) where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
theorem Step.le (h : Step c d) : c ≤ d :=
  Relation.ReflTransGen.single h
theorem exists_att [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i)
    (h : c.ctx.Supplies P x) :
    ∃ p : Projection (Args L) (fun i => c.C i × P.Y i),
      c ≤ (⟨_, c.ctx.att P x, p⟩ : Chart L) ∧
      ∀ i ω, (p.map i ω).1 = c.proj.map i ω := by
  let t : Tag L := ⟨_, P⟩
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address t x
  exact ⟨_, (Step.edge ⟨t,x,h,a,ha,hr⟩).le, fun _ _ => rfl⟩
end Saturation
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationWorld
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
open Saturation
namespace Saturation.Chart
def sectionMap (c : Chart L) (i : ι) (t : c.C i) : Samples L :=
  (c.proj.surj i t).choose
@[simp] theorem map_sectionMap (c : Chart L) (i : ι) (t : c.C i) :
    c.proj.map i (c.sectionMap i t) = t :=
  (c.proj.surj i t).choose_spec
def eval (c : Chart L) (x : ∀ i, Samples L → X i) (i : ι) (t : c.C i) : X i :=
  x i (c.sectionMap i t)
def Recovers (c : Chart L) (x : ∀ i, Samples L → X i) : Prop :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map i ω) = x i ω
def lift (c : Chart L) (x : ∀ i, c.C i → X i) (i : ι) (ω : Samples L) : X i :=
  x i (c.proj.map i ω)
theorem eval_lift (c : Chart L) (x : ∀ i, c.C i → X i) :
    c.eval (c.lift x) = x := by funext; simp [eval, lift]
theorem recovers_lift (c : Chart L) (x : ∀ i, c.C i → X i) :
    c.Recovers (c.lift x) := by
  unfold Recovers
  rw [eval_lift]
  exact .of_forall fun _ _ => rfl
end Saturation.Chart
structure World (L : Series u) where
  root : Chart L
  offset : ι → Plane
namespace World
def ofCtx (Γ : Ctx L C) : World L :=
  ⟨Chart.root Γ, 0⟩
def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  ⟨W.root, W.offset + s⟩
def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)
abbrev Ω (_W : World L) := Samples L
abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i
def generic (Γ : Ctx L C) : (ofCtx Γ).Val C :=
  (ofCtx Γ).root.proj.map
def charts (W : World L) : Filter (Chart L) :=
  map (Subtype.val : Set.Ici W.root → _) atTop
def ctx (W : World L) (c : Chart L) : Ctx L c.C :=
  c.ctx.shift W.offset
def Adm (W : World L) (x : W.Val X) : Prop :=
  ∀ᶠ c in W.charts, c.Recovers x
def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Typed I (c.eval x)
def Local (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval x)
def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).At s (c.eval x)
def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x
def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A (c.eval x)
def Supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Raw L X) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P (c.eval x)
def Free (W : World L) (b : ∀ i, Body (L.lab i) (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free (fun i => (b i).comap (c.eval x i))
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Context
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
namespace Ctx
theorem ext_refl (Γ : Ctx L C) : Γ.Ext Γ (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun _ => ⟨0, by simp⟩⟩
theorem Ext.trans (h : Γ.Ext Δ f) {g : ∀ i, E i → D i} (k : Δ.Ext Θ g) :
    Γ.Ext Θ (fun i c => f i (g i c)) where
  local' := by
    filter_upwards [h.local', k.local'] with i hi ki using hi.comp ki
  more := by
    filter_upwards [h.more, k.more] with i hi ki
    obtain ⟨b,hb⟩ := hi
    obtain ⟨c,hc⟩ := ki
    exact ⟨b.comap (g i) + c, by rw [hc, hb, Body.comap_add, Body.comap_comap, add_assoc]; rfl⟩
theorem Ext.congr (h : Γ.Ext Δ f) {f' : ∀ i, D i → C i}
    (k : ∀ᶠ i in u, f i = f' i) : Γ.Ext Δ f' where
  local' := by
    filter_upwards [h.local', k] with i hi ki using ki ▸ hi
  more := by
    filter_upwards [h.more, k] with i hi ki using ki ▸ hi
theorem iso_refl (Γ : Ctx L C) : Γ.Iso Γ (fun i => Equiv.refl (C i)) :=
  ⟨Eventually.of_forall fun _ _ _ _ => Iff.rfl, Eventually.of_forall fun _ => by simp⟩
theorem Iso.trans (h : Γ.Iso Δ e) {d : ∀ i, E i ≃ D i} (k : Δ.Iso Θ d) :
    Γ.Iso Θ (fun i => (d i).trans (e i)) where
  env := by
    filter_upwards [k.env, h.env] with i ki hi using ki.trans hi
  body := by
    filter_upwards [k.body, h.body] with i ki hi
    rw [ki, hi, Body.comap_comap]; rfl
theorem Iso.symm (h : Γ.Iso Δ e) : Δ.Iso Γ (fun i => (e i).symm) where
  env := h.env.mono fun _ hi => hi.symm
  body := by
    filter_upwards [h.body] with i hi
    simp [hi]
theorem Iso.ext (h : Γ.Iso Δ e) : Γ.Ext Δ (fun i => e i) :=
  ⟨h.env.mono fun _ hi => hi.local,
    h.body.mono fun _ hi => ⟨0, by rw [add_zero]; exact hi⟩⟩
theorem prod_ext_left (Γ : Ctx L C) (Δ : Ctx L D) :
    Γ.Ext (Γ.prod Δ) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst, Eventually.of_forall fun _ => ⟨_, rfl⟩⟩
theorem prod_ext_right (Γ : Ctx L C) (Δ : Ctx L D) :
    Δ.Ext (Γ.prod Δ) (fun _ => Prod.snd) :=
  ⟨Eventually.of_forall fun _ => Env.local_snd,
    Eventually.of_forall fun _ => ⟨_, (add_comm _ _)⟩⟩
theorem iso_swap (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).Iso (Δ.prod Γ) (fun _ => Equiv.prodComm ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_comm
  body := Eventually.of_forall fun _ => by
    simp only [prod_b, Body.comap_add, Body.comap_comap]
    exact add_comm ..
theorem more_ext (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.Ext (Γ.more b) (fun _ => id) :=
  ⟨Eventually.of_forall fun _ => Env.local_id,
    Eventually.of_forall fun i => ⟨b i, by simp⟩⟩
@[simp] theorem shift_zero (Γ : Ctx L C) : Γ.shift 0 = Γ :=
  Ctx.ext rfl (funext fun _ => by simp)
theorem shift_shift (Γ : Ctx L C) (s t : ι → Plane) :
    (Γ.shift s).shift t = Γ.shift (s+t) :=
  Ctx.ext rfl (funext fun _ => by simp)
theorem shift_prod (Γ : Ctx L C) (Δ : Ctx L D) (s : ι → Plane) :
    (Γ.prod Δ).shift s = (Γ.shift s).prod (Δ.shift s) :=
  Ctx.ext rfl (funext fun _ => by simp)
theorem Ext.shift (h : Γ.Ext Δ f) (s : ι → Plane) :
    (Γ.shift s).Ext (Δ.shift s) f where
  local' := h.local'
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    exact ⟨b.shift (s i), by simp [hb]⟩
theorem Iso.shift (h : Γ.Iso Δ e) (s : ι → Plane) :
    (Γ.shift s).Iso (Δ.shift s) e where
  env := h.env
  body := h.body.mono fun _ hi => by simp [hi]
theorem Typed.ext (h : Γ.Typed I x) (k : Γ.Ext Δ f) :
    Δ.Typed I (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki
theorem Local.ext (h : Γ.Local A x) (k : Γ.Ext Δ f) :
    Δ.Local A (fun i d => x i (f i d)) := by
  filter_upwards [h, k.local'] with i hi ki using hi.comp ki
theorem Local.congr (h : Γ.Local A x) (k : ∀ᶠ i in u, x i = x' i) : Γ.Local A x' := by
  filter_upwards [h, k] with i hi ki using ki ▸ hi
theorem local_const (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, X i) :
    Γ.Local A (fun i _ => x i) :=
  Eventually.of_forall fun _ _ _ _ _ => Env.rel_refl
variable [Costs]
theorem price_iso_of_eventually
    (h : ∀ᶠ i in u, ∃ e : D i ≃ C i, (Δ.A i).IsIso (Γ.A i) e ∧
      Δ.b i = (Γ.b i).comap e) :
    Δ.price = Γ.price := by
  apply Asymptotic.mk_congr
  filter_upwards [h, Γ.sep] with i hi hs
  obtain ⟨e,hA,hb⟩ := hi
  rw [hb]
  exact Costs.cost_iso hA hs
theorem Iso.price (h : Γ.Iso Δ e) : Δ.price = Γ.price := by
  apply price_iso_of_eventually
  filter_upwards [h.env, h.body] with i hi hb using ⟨_,hi,hb⟩
theorem price_prod (Γ : Ctx L C) (Δ : Ctx L D) :
    (Γ.prod Δ).price = Γ.price + Δ.price := by
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep] with i hg hd using Costs.cost_prod _ _ hg hd
theorem price_shift (Γ : Ctx L C) (s : ι → Plane) :
    (Γ.shift s).price = Γ.price + Asymptotic.mk u (fun i => (Γ.A i).drift (s i)) := by
  unfold price
  rw [← Asymptotic.mk_add]
  exact Asymptotic.mk_congr (Γ.sep.mono fun _ h => Costs.cost_shift _ h _)
end Ctx
section
variable [Costs]
  (K : PriceModel)
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
include K
theorem drift_prod (A : Env X) (B : Env Y) (a : Plane) :
    (A.prod B).drift a = A.drift a + B.drift a := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨S,rfl⟩ := B.rows_exists
  rw [← Rows.env_prod, Costs.drift K, Costs.drift K, Costs.drift K]
  exact Fintype.sum_sum_type (fun x : R.ι ⊕ S.ι => (Sum.elim R.tag S.tag x).dot a *
    Real.log (Nat.card (Sum.elim R.α S.α x)))
theorem drift_atom (I : Sector) (a : Plane) :
    (Env.atom I X).drift a = I.dot a * Real.log (Nat.card X) := by
  rw [← Rows.env_atom, Costs.drift K]
  simp [Rows.drift, Rows.atom]
  convert one_mul _ using 2
  exact_mod_cast Fintype.card_unique (α := Unit)
end
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.FreeProbes
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
theorem tap_pi {κ : Type} [Fintype κ] (K : PriceModel)
    {X : Type} [Finite X] {Y : κ → Type} (a : Plane)
    (f : X → ∀ j, Y j) :
    Body.tap K a f = ∑ j, Body.tap K a (fun x => f x j) := by
  unfold Body.tap
  rw [← Body.view_join]
  refine congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun b x y => ?_)
  exact ⟨fun h j e => congrFun (h e) j, fun h e => funext fun j => h j e⟩
theorem env_i_exists (A : ∀ i, Env (X i)) :
    ∃ I : ι → Sector, ∀ i, (A i).Typed (I i) id :=
  Classical.axiomOfChoice fun i => (A i).typed_exists
namespace Ctx
variable {b c : ∀ i, Body (L.lab i) (C i)}
theorem price_congr {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i = Δ.b i) :
    Γ.price = Δ.price :=
  Asymptotic.mk_congr <| h.mono fun _ hi => by simp only [e,hi]
theorem more_more (Γ : Ctx L C) (b c : ∀ i, Body (L.lab i) (C i)) :
    (Γ.more b).more c = Γ.more (fun i => b i + c i) :=
  Ctx.ext rfl (funext fun _ => add_assoc ..)
theorem shift_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) (s : ι → Plane) :
    (Γ.more b).shift s = (Γ.shift s).more (fun i => (b i).shift (s i)) :=
  Ctx.ext rfl (funext fun _ => Body.add_shift ..)
theorem Free.ext (h : Γ.Free b) (k : Γ.Ext Δ f) :
    Δ.Free (fun i => (b i).comap (f i)) := by
  intro E _ _ Θ g k'
  simpa only [Body.comap_comap, Function.comp_def] using h (k.trans k')
theorem Free.price (h : Γ.Free b) :
    (Γ.more b).price = Γ.price := by
  simpa only [Body.comap_id] using h (ext_refl Γ)
theorem Free.congr (h : Γ.Free b) (k : ∀ᶠ i in u, b i = c i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine Eq.trans ?_ (h e)
  exact price_congr rfl (k.mono fun _ hi => by simp only [more_b,hi])
theorem free_zero (Γ : Ctx L C) : Γ.Free (fun _ => 0) := by
  intro D _ _ Δ f e
  exact price_congr rfl (Eventually.of_forall fun _ => by simp)
theorem Free.add (h : Γ.Free b) (k : Γ.Free c) :
    Γ.Free (fun i => b i + c i) := by
  intro D _ _ Δ f e
  have eq := k (e.trans (Δ.more_ext (fun i => (b i).comap (f i))))
  simpa only [Body.comap_add, more_more,id_eq] using eq.trans (h e)
theorem At.ext (h : Γ.At s x) (k : Γ.Ext Δ f) :
    Δ.At s (fun i d => x i (f i d)) := by
  unfold At at *
  simpa only [Body.comap_tap, Function.comp_def] using h.ext k
theorem At.congr (h : Γ.At s x) (k : ∀ᶠ i in u, x i = x' i) : Γ.At s x' :=
  Free.congr h <| k.mono fun _ hi => by rw [hi]
theorem Assigns.ext (h : Γ.Assigns A x) (k : Γ.Ext Δ f) :
    Δ.Assigns A (fun i d => x i (f i d)) :=
  ⟨h.1.ext k, h.2.ext k⟩
theorem Assigns.congr (h : Γ.Assigns A x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Assigns A x' :=
  ⟨h.1.congr k, h.2.congr k⟩
theorem at_const (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, X i) :
    Γ.At s (fun i _ => x i) := by
  simpa only [At,Body.tap_const] using free_zero Γ
variable [Costs]
theorem price_mono {Δ : Ctx L C} (e : Γ.A = Δ.A) (h : ∀ᶠ i in u, Γ.b i ≤ Δ.b i) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_mono
  filter_upwards [h, Γ.sep, Δ.sep] with i hi hg hd
  rw [e]
  exact Costs.cost_mono _ hg hd hi
theorem price_le_more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) :
    Γ.price ≤ (Γ.more b).price :=
  price_mono rfl (Eventually.of_forall fun _ => Body.le_add ..)
theorem price_more_mono (Γ : Ctx L C) (h : ∀ᶠ i in u, b i ≤ c i) :
    (Γ.more b).price ≤ (Γ.more c).price :=
  price_mono rfl (h.mono fun _ hi => add_le_add le_rfl hi)
theorem Free.mono (h : Γ.Free b) (k : ∀ᶠ i in u, c i ≤ b i) : Γ.Free c := by
  intro D _ _ Δ f e
  refine le_antisymm (le_trans ?_ (h e).le) (price_le_more _ _)
  exact price_more_mono _ (k.mono fun _ hi => Body.comap_mono hi _)
theorem free_add : Γ.Free (fun i => b i + c i) ↔ Γ.Free b ∧ Γ.Free c := by
  refine ⟨fun h => ⟨h.mono ?_, h.mono ?_⟩, fun h => h.1.add h.2⟩
  · exact Eventually.of_forall fun _ => Body.le_add ..
  · exact Eventually.of_forall fun _ => le_add_of_nonneg_left (Body.nonneg _)
theorem free_sum {κ : Type*} {p : Finset κ} {b : κ → ∀ i, Body (L.lab i) (C i)} :
    Γ.Free (fun i => ∑ j ∈ p, b j i) ↔ ∀ j ∈ p, Γ.Free (b j) := by
  classical
  induction p using Finset.induction with
  | empty => simp [free_zero]
  | @insert j p hj ih => simp [hj, free_add, ih]
private theorem free_shift_imp (h : (Γ.shift s).Free (fun i => (b i).shift (s i))) :
    Γ.Free b := by
  intro D _ _ Δ f e
  have eq := h (e.shift s)
  simp only [Body.comap_shift, ← shift_more, price_shift, more_A] at eq
  exact add_right_cancel eq
theorem free_shift :
    (Γ.shift s).Free (fun i => (b i).shift (s i)) ↔ Γ.Free b := by
  refine ⟨free_shift_imp, fun h => free_shift_imp (s := -s) ?_⟩
  simpa [shift_shift]
theorem at_shift :
    (Γ.shift t).At s x ↔ Γ.At (s-t) x := by
  unfold At
  rw [← free_shift (Γ := Γ) (s := t)]
  simp
theorem At.of_factors (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ a b, x i a = x i b → y i a = y i b) :
    Γ.At s y :=
  Free.mono hx <| h.mono fun _ hi => Body.tap_mono _ _ hi
theorem At.map (hx : Γ.At s x) (f : ∀ i, X i → Y i) :
    Γ.At s (fun i c => f i (x i c)) :=
  hx.of_factors (Eventually.of_forall fun _ _ _ h => congrArg _ h)
theorem At.pair (hx : Γ.At s x) (hy : Γ.At s y) :
    Γ.At s (fun i c => (x i c, y i c)) := by
  simpa only [At, Body.tap_pair, free_add] using And.intro hx hy
theorem at_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : ∀ i, C i → ∀ j, X j i} :
    Γ.At s x ↔ ∀ j, Γ.At s (fun i c => x i c j) := by
  let := Fintype.ofFinite κ
  simp_rw [At, tap_pi _ _ (x _)]
  rw [free_sum]
  simp
theorem free_taps_of_at (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i)) {T : ι → Finset Plane}
    (h : ∀ᶠ i in u, ∀ r ∈ I i, ∀ a ∈ T i, temp r a ≤ temp r (s i)) :
    Γ.Free (fun i => Body.taps (L.lab i) (T i) (x i)) := by
  intro D _ _ Δ f e
  let y i := x i ∘ f i
  let b i := Body.tap (L.lab i) (s i) (y i)
  let c i := Body.taps (L.lab i) (T i) (y i)
  simp only [Body.comap_taps]
  change (Δ.more c).price = Δ.price
  refine le_antisymm ?_ (price_le_more _ _)
  calc
    (Δ.more c).price ≤ ((Δ.more b).more c).price :=
      price_mono rfl (Eventually.of_forall fun _ => add_le_add (Body.le_add ..) le_rfl)
    _ = (Δ.more b).price := by
      apply Asymptotic.mk_congr
      filter_upwards [(Δ.more b).sep, hi, h, e.local'] with i hd hi h he
      apply Costs.cost_taps_eq hd (hi.comp he) (Finset.singleton_nonempty (s i))
      · change Δ.b i + b i + Body.taps _ _ (y i) ≤ _
        simp [b, add_assoc]
      · simpa using h
    _ = Δ.price := Free.price (hx.ext e)
theorem At.cool_typed (hx : Γ.At s x) {I : ι → Sector}
    (hi : ∀ᶠ i in u, (Γ.A i).Typed (I i) (x i))
    (h : ∀ᶠ i in u, ∀ r ∈ I i, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  have k := free_taps_of_at hx hi (T := fun i => {t i}) <| h.mono fun i hi => by
    simpa using hi
  simpa only [At, Body.taps_singleton] using k
theorem At.cool_on (hx : Γ.At s x) (hi : Γ.Typed I x)
    (h : ∀ᶠ i in u, ∀ r ∈ I, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x :=
  hx.cool_typed (I := fun _ => I) hi h
theorem At.cool (hx : Γ.At s x)
    (h : ∀ᶠ i in u, ∀ r, temp r (t i) ≤ temp r (s i)) :
    Γ.At t x := by
  obtain ⟨I,hi⟩ := env_i_exists Γ.A
  exact hx.cool_typed (Eventually.of_forall fun i => (hi i).post (x i))
    (h.mono fun _ hi r _ => hi r)
theorem at_body (h : ∀ᶠ i in u, Γ.b i + Body.tap (L.lab i) (s i) (x i) ≤ Γ.b i) :
    Γ.At s x := by
  intro D _ _ Δ f e
  refine le_antisymm (price_mono rfl ?_) (price_le_more _ _)
  filter_upwards [h, e.more] with i hi hm
  obtain ⟨b,hb⟩ := hm
  rw [more_b,hb,add_right_comm,← Body.comap_add]
  exact add_le_add (Body.comap_mono hi _) le_rfl
theorem exists_at (Γ : Ctx L C) :
    ∃ t : ι → ℝ, Γ.At (fun i => up (t i)) (fun _ => id) := by
  classical
  obtain ⟨I,hI⟩ := env_i_exists Γ.A
  let t i := if hs : (Γ.b i).Sep then (Costs.free_low hs (I i)).choose else 0
  refine ⟨t, ?_⟩
  intro D _ _ Δ f e
  apply Asymptotic.mk_congr
  filter_upwards [Γ.sep, Δ.sep, e.more, e.local'] with i hg hd hm he
  obtain ⟨c,hc⟩ := hm
  rw [add_comm] at hc
  rw [hc] at hd
  rw [more_A,more_b,hc,Body.comap_tap,Function.id_comp,
      ← Body.taps_singleton]
  apply (Costs.free_low hg (I i)).choose_spec ((hI i).comp he) _ hd
  simp [t,hg]
end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Frames
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : ι → Type}
variable {b c d b' c' : ∀ i, Body (L.lab i) (X i)}
def FLE (L : Series u) (b c : ∀ i, Body (L.lab i) (X i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, (b i).FrameLE (c i) ε
theorem fle_eq (h : ∀ᶠ i in u, b i = c i) : FLE L b c := by
  intro ε hε
  filter_upwards [h] with i hi
  rw [hi]
  exact fun _ _ _ _ _ _ => le_add_of_nonneg_right hε.le
theorem FLE.trans (h : FLE L b c) (k : FLE L c d) : FLE L b d := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  simpa only [add_halves] using hi.trans ki
theorem FLE.add (h : FLE L b c) (k : FLE L b' c') :
    FLE L (fun i => b i + b' i) (fun i => c i + c' i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hi ki
  simpa only [add_halves] using hi.add ki
theorem FLE.comap (h : FLE L b c) (f : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (f i)) (fun i => (c i).comap (f i)) :=
  fun ε hε => (h ε hε).mono fun _ hi => hi.comap _
theorem FLE.add_right (h : FLE L b c) (d : ∀ i, Body (L.lab i) (X i)) :
    FLE L (fun i => b i + d i) (fun i => c i + d i) :=
  h.add (fle_eq (Eventually.of_forall fun _ => rfl))
theorem FLE.add_left (h : FLE L b c) (d : ∀ i, Body (L.lab i) (X i)) :
    FLE L (fun i => d i + b i) (fun i => d i + c i) :=
  (fle_eq (Eventually.of_forall fun _ => rfl)).add h
theorem FLE.shift [Costs] (h : FLE L b c) (s : ι → Plane) :
    FLE L (fun i => (b i).shift (s i)) (fun i => (c i).shift (s i)) :=
  fun ε hε => (h ε hε).mono fun _ hi => hi.shift _
theorem Ctx.price_le_of_fle [Costs]
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {Γ Δ : Ctx L X}
    (he : Γ.A = Δ.A) (h : FLE L Γ.b Δ.b) :
    Γ.price ≤ Δ.price := by
  apply Asymptotic.mk_le.mpr
  intro ε hε
  filter_upwards [h ε hε, Γ.sep, Δ.sep] with i hi hg hd
  rw [he]
  exact hi.cost _ hg hd
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
structure Weak (L : Series u) (b : ∀ i, Body (L.lab i) (X i)) : Prop where
  taps : ∀ᶠ i in u, ∃ s, b i ≤ Body.taps (L.lab i) s id
  neg : FLE L (fun i => (b i).comap (fun x => -x)) b
  shear :
    FLE L (fun i => (b i).comap Prod.fst + (b i).comap (fun p => p.1 + p.2))
      (fun i => (b i).comap Prod.fst + (b i).comap Prod.snd)
theorem weak (h : Valid L b) : Weak L b where
  taps := (h 1 one_pos).mono fun _ hi => hi.taps
  neg ε hε := (h ε hε).mono fun _ hi => hi.neg
  shear ε hε := (h ε hε).mono fun _ hi => hi.shear
theorem Weak.valid (h : Weak L b) (hs : ∀ᶠ i in u, (b i).Sep) : Valid L b := by
  intro ε hε
  filter_upwards [hs, h.taps, h.neg ε hε, h.shear ε hε] with i hs ht hn he
  exact ⟨hs,ht,hn,he⟩
theorem Weak.neg_fst (h : Weak L b) (x : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (fun c => -x i c)) (fun i => (b i).comap (x i)) := by
  simpa only [Body.comap_comap, Function.comp_def] using h.neg.comap x
theorem Weak.neg_snd (h : Weak L b) (x : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i)) (fun i => (b i).comap (fun c => -x i c)) := by
  simpa only [neg_neg] using h.neg_fst (fun i c => -x i c)
theorem Weak.shear_fst (h : Weak L b) (x y : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i) + (b i).comap (fun c => x i c + y i c))
      (fun i => (b i).comap (x i) + (b i).comap (y i)) := by
  simpa only [Body.comap_add, Body.comap_comap, Function.comp_def] using
    h.shear.comap (fun i c => (x i c, y i c))
theorem Weak.shear_snd (h : Weak L b) (x y : ∀ i, Y i → X i) :
    FLE L (fun i => (b i).comap (x i) + (b i).comap (y i))
      (fun i => (b i).comap (x i) + (b i).comap (fun c => x i c + y i c)) := by
  have k := h.shear_fst (fun i c => -x i c) (fun i c => x i c + y i c)
  simp only [neg_add_cancel_left] at k
  exact ((h.neg_snd x).add_right _).trans (k.trans ((h.neg_fst x).add_right _))
theorem taps_const {K : PriceModel} {X Y : Type} [Finite X]
    (s : Finset Plane) (y : Y) :
    Body.taps K s (fun _ : X => y) = 0 := by
  unfold Body.taps
  rw [← Body.view_bot]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext fun _ _ _ => by simp)
theorem Weak.const (h : Weak L b) [∀ i, Finite (Y i)] (x : ∀ i, X i) :
    ∀ᶠ i in u, (b i).comap (fun _ : Y i => x i) = 0 := by
  filter_upwards [h.taps] with i hi
  obtain ⟨s,hs⟩ := hi
  refine le_antisymm ((Body.comap_mono hs _).trans ?_) (Body.nonneg _)
  rw [Body.comap_taps, Function.id_comp, taps_const]
theorem Weak.idem (h : Weak L b) : FLE L (fun i => b i + b i) b := by
  have k := h.shear_fst (fun _ => id) (fun _ _ => 0)
  simp only [add_zero, Body.comap_id] at k
  refine k.trans (fle_eq ?_)
  filter_upwards [h.const (Y := X) (fun _ => 0)] with i hi
  rw [hi, add_zero]
theorem Weak.comap (h : Weak L b) [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    {f : ∀ i, Y i → X i} (hf : ∀ i x y, f i (x+y) = f i x + f i y) :
    Weak L (fun i => (b i).comap (f i)) where
  taps := by
    filter_upwards [h.taps] with i hi
    obtain ⟨s,hs⟩ := hi
    refine ⟨s, (Body.comap_mono hs _).trans ?_⟩
    rw [Body.comap_taps]
    exact Body.taps_mono _ (by rfl) (fun x y (e : x = y) => by rw [e])
  neg := by
    have neg (i) (y) : f i (-y) = - f i y := by
      have hz : f i 0 = 0 := by simpa using (hf i 0 0).symm
      exact eq_neg_of_add_eq_zero_left (by rw [← hf, neg_add_cancel, hz])
    simp only [Body.comap_comap, Function.comp_def, neg]
    exact h.neg_fst f
  shear := by
    simp only [Body.comap_comap, Function.comp_def, hf]
    exact h.shear_fst _ _
theorem Weak.add (h : Weak L b) (k : Weak L c) :
    Weak L (fun i => b i + c i) where
  taps := by
    classical
    filter_upwards [h.taps, k.taps] with i hi ki
    obtain ⟨s,hs⟩ := hi
    obtain ⟨t,ht⟩ := ki
    refine ⟨s ∪ t, ?_⟩
    rw [Body.taps_union]
    exact add_le_add hs ht
  neg := by
    simp only [Body.comap_add]
    exact h.neg.add k.neg
  shear := by
    simp only [Body.comap_add]
    convert h.shear.add k.shear using 1 <;> funext i <;> exact add_add_add_comm ..
theorem weak_zero : Weak L (fun i => (0 : Body (L.lab i) (X i))) where
  taps := Eventually.of_forall fun _ => ⟨∅, Body.nonneg _⟩
  neg := fle_eq (Eventually.of_forall fun _ => by simp)
  shear := fle_eq (Eventually.of_forall fun _ => by simp)
theorem weak_sum {κ : Type*} (p : Finset κ) {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j, Weak L (b j)) : Weak L (fun i => ∑ j ∈ p, b j i) := by
  classical
  induction p using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact weak_zero
  | @insert j p hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih
theorem Weak.shift [Costs] (h : Weak L b) (s : ι → Plane) :
    Weak L (fun i => (b i).shift (s i)) where
  taps := by
    filter_upwards [h.taps] with i hi
    obtain ⟨t,ht⟩ := hi
    have k := Body.shift_mono ht (s i)
    rw [Body.shift_taps] at k
    exact ⟨_,k⟩
  neg := by simpa only [Body.comap_shift] using h.neg.shift s
  shear := by simpa only [Body.comap_shift,Body.add_shift] using h.shear.shift s
theorem weak_tap (s : ι → Plane) :
    Weak L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) where
  taps := Eventually.of_forall fun i => ⟨{s i}, by simp⟩
  neg := by
    apply fle_eq
    apply Eventually.of_forall
    intro i
    rw [Body.comap_tap, Function.id_comp]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => congrArg Neg.neg h
    · exact fun _ _ h => neg_injective h
  shear := by
    apply fle_eq
    apply Eventually.of_forall
    intro i
    simp only [Body.comap_tap, Function.id_comp, ← Body.tap_pair]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun x y (h : x = y) => by rw [h]
    · intro x y h
      obtain ⟨h,k⟩ := Prod.mk.inj h
      rw [h] at k
      exact Prod.ext h (add_left_cancel k)
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Constructors
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {A : Env X} {B : Env Y}
theorem AdditiveEnv.prod (ha : AdditiveEnv A) (hb : AdditiveEnv B) :
    AdditiveEnv (A.prod B) where
  add _ _ _ _ _ hx hy := ⟨ha.add hx.1 hy.1, hb.add hx.2 hy.2⟩
  neg _ _ _ hx := ⟨ha.neg hx.1, hb.neg hx.2⟩
theorem additiveEnv_atom (I : Sector) : AdditiveEnv (Env.atom I X) where
  add _ _ _ _ _ hx hy h := congrArg₂ _ (hx h) (hy h)
  neg _ _ _ hx h := congrArg _ (hx h)
theorem additiveEnv_pi {κ : Type} [Finite κ] {X : κ → Type}
    [∀ j, AddCommGroup (X j)] {A : ∀ j, Env (X j)}
    (h : ∀ j, AdditiveEnv (A j)) :
    AdditiveEnv (Env.pi A) where
  add _ _ _ _ _ hx hy j := (h j).add (hx j) (hy j)
  neg _ _ _ hx j := (h j).neg (hx j)
end
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {b : ∀ i, Body (L.lab i) (X i)} {b' : ∀ i, Body (L.lab i) (Y i)}
theorem good_mono {K : PriceModel} {X : Type} [Finite X] [AddCommGroup X]
    {b : Body K X} {d e : ℝ} (h : Good b d) (k : d ≤ e) : Good b e :=
  ⟨h.sep,h.taps,h.neg.mono k,h.shear.mono k⟩
theorem valid_comap (hb : Valid L b) {f : ∀ i, Z i → X i}
    (add : ∀ i x y, f i (x+y) = f i x + f i y) (inj : ∀ i, Function.Injective (f i)) :
    Valid L (fun i => (b i).comap (f i)) :=
  ((weak hb).comap add).valid <| (valid_sep hb).mono fun _ hs => hs.comap (inj _)
theorem valid_pair (hb : Valid L b) (hb' : Valid L b')
    {f : ∀ i, Z i → X i} {g : ∀ i, Z i → Y i}
    (addf : ∀ i x y, f i (x+y) = f i x + f i y)
    (addg : ∀ i x y, g i (x+y) = g i x + g i y)
    (inj : ∀ i x y, f i x = f i y → g i x = g i y → x = y) :
    Valid L (fun i => (b i).comap (f i) + (b' i).comap (g i)) := by
  apply (((weak hb).comap addf).add ((weak hb').comap addg)).valid
  filter_upwards [valid_sep hb, valid_sep hb'] with i hs hs'
  exact (((hs.encodes_comap _).add_right _).pair ((hs'.encodes_comap _).add_left _)).mono
    (fun x y e => inj i x y (Prod.mk.inj e).1 (Prod.mk.inj e).2)
theorem valid_sum {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {b : ∀ j i, Body (L.lab i) (X j i)}
    (hb : ∀ j, Valid L (b j))
    {f : ∀ j i, Z i → X j i}
    (add : ∀ j i x y, f j i (x+y) = f j i x + f j i y)
    (inj : ∀ i x y, (∀ j, f j i x = f j i y) → x = y) :
    Valid L (fun i => ∑ j, (b j i).comap (f j i)) := by
  apply (weak_sum _ fun j => (weak (hb j)).comap (add j)).valid
  have hs : ∀ᶠ i in u, ∀ j, (b j i).Sep :=
    eventually_all.mpr fun j => valid_sep (hb j)
  filter_upwards [hs] with i hi
  let g (z : Z i) (j : κ) := f j i z
  have hg : Function.Injective g := fun x y e => inj i x y (congrFun e)
  simpa only [Body.comap_sum, Body.comap_comap, Function.comp_def, g] using (Body.sep_pi hi).comap hg
theorem valid_tap (s : ι → Plane) :
    Valid L (fun i => Body.tap (L.lab i) (s i) (id : X i → X i)) :=
  (weak_tap s).valid <| Eventually.of_forall fun _ => Body.sep_tap _
theorem valid_shift [Costs] (hb : Valid L b) (s : ι → Plane) :
    Valid L (fun i => (b i).shift (s i)) :=
  ((weak hb).shift s).valid <| (valid_sep hb).mono fun _ hs => hs.shift _
namespace Raw
abbrev ofBody (hb : Valid L b) : Raw L X where
  Y _ := Unit
  B _ := Env.atom default Unit
  addB _ := additiveEnv_atom _
  b i := (b i).comap Prod.fst
  valid := valid_comap hb (fun _ _ _ => rfl)
    (fun _ _ _ e => Prod.ext e (Subsingleton.elim ..))
abbrev tap (s : ι → Plane) : Raw L X :=
  ofBody (valid_tap s)
abbrev shift [Costs] (P : Raw L X) (s : ι → Plane) : Raw L X :=
  { P with b := fun i => (P.b i).shift (s i), valid := valid_shift P.valid s }
abbrev prod (P : Raw L X) (Q : Raw L Y) :
    Raw L (fun i => X i × Y i) where
  Y i := P.Y i × Q.Y i
  B i := (P.B i).prod (Q.B i)
  addB i := (P.addB i).prod (Q.addB i)
  b i := (P.b i).comap (fun p => (p.1.1,p.2.1)) + (Q.b i).comap (fun p => (p.1.2,p.2.2))
  valid := by
    apply valid_pair P.valid Q.valid
    · intros; rfl
    · intros; rfl
    · intro i x y h k
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      obtain ⟨k₁,k₂⟩ := Prod.mk.inj k
      exact Prod.ext (Prod.ext h₁ k₁) (Prod.ext h₂ k₂)
abbrev pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    Raw L (fun i => ∀ j, X j i) where
  Y i := ∀ j, (P j).Y i
  B i := Env.pi (fun j => (P j).B i)
  addB _ := additiveEnv_pi (fun j => (P j).addB _)
  b i := ∑ j, ((P j).b i).comap (fun p => (p.1 j, p.2 j))
  valid := by
    apply valid_sum (fun j => (P j).valid)
    · intros; rfl
    · intro i x y h
      exact Prod.ext (funext fun j => (Prod.mk.inj (h j)).1)
        (funext fun j => (Prod.mk.inj (h j)).2)
end Raw
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.Attachment
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]
variable {Γ : Ctx L C} {Δ : Ctx L D} {Θ : Ctx L E}
variable {I J : Sector} {s t : ι → Plane}
variable {f : ∀ i, D i → C i} {e : ∀ i, D i ≃ C i}
variable {x x' : ∀ i, C i → X i} {y : ∀ i, C i → Y i}
def swap3 (A B C : Type) : (A × B) × C ≃ (A × C) × B where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun y := ((y.1.1,y.2),y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P : Raw L X} {Q : Raw L Y}
theorem Raw.shift_zero [Costs] (P : Raw L X) : P.shift 0 = P := by
  cases P
  simp [shift]
theorem Raw.shift_shift [Costs] (P : Raw L X) (s t : ι → Plane) :
    (P.shift s).shift t = P.shift (s+t) := by
  simp [shift]
theorem Raw.seed_shift [Costs] (P : Raw L X) (s : ι → Plane) :
    (P.shift s).seed = P.seed.shift s :=
  Ctx.ext rfl (funext fun _ => Body.comap_shift ..)
namespace Ctx
theorem att_ext (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Γ.Ext (Γ.att P x) (fun _ => Prod.fst) :=
  ⟨Eventually.of_forall fun _ => Env.local_fst,
    Eventually.of_forall fun _ => ⟨_,rfl⟩⟩
theorem Ext.att (h : Γ.Ext Δ f) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Ext (Δ.att P (fun i d => x i (f i d)))
      (fun i p => (f i p.1,p.2)) where
  local' := h.local'.mono fun _ hi _ _ _ e => ⟨hi e.1, e.2⟩
  more := by
    filter_upwards [h.more] with i hi
    obtain ⟨b,hb⟩ := hi
    refine ⟨b.comap Prod.fst, ?_⟩
    simp only [att_b,hb,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..
theorem Iso.att (h : Γ.Iso Δ e) (P : Raw L X) (x : ∀ i, C i → X i) :
    (Γ.att P x).Iso (Δ.att P (fun i d => x i (e i d)))
      (fun i => (e i).prodCongr (Equiv.refl _)) where
  env := h.env.mono fun _ hi _ _ _ => and_congr (hi ..) Iff.rfl
  body := h.body.mono fun _ hi => by
    simp only [att_b,hi,Body.comap_add,Body.comap_comap]
    rfl
theorem att_swap (Γ : Ctx L C)
    (P : Raw L X) (Q : Raw L Y) (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    ((Γ.att P x).att Q (fun i p => y i p.1)).Iso
      ((Γ.att Q y).att P (fun i p => x i p.1))
      (fun _ => swap3 ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_right_comm
  body := Eventually.of_forall fun _ => by
    simp only [att_b,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..
theorem inc_congr (Γ : Ctx L C) (P : Raw L X)
    (k : ∀ᶠ i in u, x i = x' i) :
    Γ.inc P x = Γ.inc P x' := by
  unfold inc
  have : (Γ.att P x).price = (Γ.att P x').price :=
    price_congr rfl (k.mono fun _ hi => by simp only [att_b,hi])
  rw [this]
theorem Supplies.inc (h : Γ.Supplies P x) : Γ.inc P x = 0 :=
  h (ext_refl Γ)
theorem Supplies.ext (h : Γ.Supplies P x) (k : Γ.Ext Δ f) :
    Δ.Supplies P (fun i d => x i (f i d)) :=
  fun _ _ _ _ _ e => h (k.trans e)
theorem Supplies.congr (h : Γ.Supplies P x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Supplies P x' := by
  intro D _ _ Δ f he
  exact (inc_congr _ _ (k.mono fun _ hi => by simp only [hi])).trans (h he)
theorem Occurs.ext (h : Γ.Occurs P x) (k : Γ.Ext Δ f) :
    Δ.Occurs P (fun i d => x i (f i d)) := by
  obtain ⟨y,hy,hf⟩ := h
  refine ⟨_,hy.ext k,?_⟩
  simpa only [Body.comap_comap, Function.comp_def] using hf.ext k
theorem Occurs.congr (h : Γ.Occurs P x) (k : ∀ᶠ i in u, x i = x' i) :
    Γ.Occurs P x' := by
  obtain ⟨y,hy,hf⟩ := h
  exact ⟨y,hy,hf.congr (k.mono fun _ hi => by rw [hi])⟩
theorem Iso.supplies (h : Γ.Iso Δ e) :
    Δ.Supplies P (fun i d => x i (e i d)) ↔ Γ.Supplies P x := by
  refine ⟨fun k => ?_, fun k => k.ext h.ext⟩
  simpa using k.ext h.symm.ext
theorem prod_att_left (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, C i → X i) :
    ((Γ.att P x).prod Δ).Iso ((Γ.prod Δ).att P (fun i p => x i p.1))
      (fun _ => swap3 ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_right_comm
  body := Eventually.of_forall fun _ => by
    simp only [att_b,prod_b,Body.comap_add,Body.comap_comap]
    exact add_right_comm ..
theorem prod_att_right (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, D i → X i) :
    (Γ.prod (Δ.att P x)).Iso ((Γ.prod Δ).att P (fun i p => x i p.2))
      (fun _ => Equiv.prodAssoc ..) where
  env := Eventually.of_forall fun _ _ _ _ => and_assoc
  body := Eventually.of_forall fun _ => by
    simp only [att_b,prod_b,Body.comap_add,Body.comap_comap]
    exact add_assoc ..
theorem att_zero (Γ : Ctx L C) (P : Raw L X) :
    Γ.att P 0 = Γ.prod P.seed := by
  refine Ctx.ext rfl ?_
  funext i
  simp only [att_b,prod_b,Raw.seed_b,Body.comap_comap]
  rfl
variable [Costs]
theorem shift_att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (s : ι → Plane) :
    (Γ.att P x).shift s = (Γ.shift s).att (P.shift s) x := by
  refine Ctx.ext rfl ?_
  funext i
  simp [Raw.shift]
theorem inc_shift (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) (s : ι → Plane) :
    (Γ.shift s).inc (P.shift s) x = Γ.inc P x := by
  have h :
      (fun i => ((Γ.att P x).A i).drift (s i)) =
      fun i => (Γ.A i).drift (s i) + (P.seed.A i).drift (s i) :=
    funext fun i => drift_prod (L.lab i) _ _ _
  unfold inc
  rw [← shift_att, Raw.seed_shift, price_shift, price_shift, price_shift,
    h, Asymptotic.mk_add]
  abel
theorem supplies_shift :
    (Γ.shift s).Supplies (P.shift s) x ↔ Γ.Supplies P x := by
  constructor
  · intro h D _ _ Δ f he
    rw [← inc_shift _ _ _ s]
    exact h (he.shift s)
  · intro h D _ _ Δ f he
    have he' : Γ.Ext (Δ.shift (-s)) f := by simpa [shift_shift] using he.shift (-s)
    rw [← inc_shift _ _ _ (-s), Raw.shift_shift, add_neg_cancel, Raw.shift_zero]
    exact h he'
theorem occurs_shift :
    (Γ.shift s).Occurs (P.shift s) x ↔ Γ.Occurs P x := by
  unfold Occurs
  refine exists_congr fun y => and_congr Iff.rfl ?_
  rw [← free_shift (Γ := Γ) (s := s)]
  simp [Raw.shift]
theorem Iso.inc (h : Γ.Iso Δ e) (P : Raw L X) (x : ∀ i, C i → X i) :
    Δ.inc P (fun i d => x i (e i d)) = Γ.inc P x := by
  unfold Ctx.inc
  rw [(h.att P x).price,h.price]
theorem inc_prod_left (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, C i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.1) = Γ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_left Δ P x).price, price_prod, price_prod]
  abel
theorem inc_prod_right (Γ : Ctx L C) (Δ : Ctx L D) (P : Raw L X)
    (x : ∀ i, D i → X i) :
    (Γ.prod Δ).inc P (fun i p => x i p.2) = Δ.inc P x := by
  unfold inc
  rw [(Γ.prod_att_right Δ P x).price, price_prod, price_prod]
  abel
theorem inc_zero (Γ : Ctx L C) (P : Raw L X) : Γ.inc P 0 = 0 := by
  rw [inc, att_zero, price_prod]
  abel
theorem inc_swap (Γ : Ctx L C)
    (P : Raw L X) (Q : Raw L Y) (x : ∀ i, C i → X i) (y : ∀ i, C i → Y i) :
    Γ.inc P x + (Γ.att P x).inc Q (fun i p => y i p.1) =
      Γ.inc Q y + (Γ.att Q y).inc P (fun i p => x i p.1) := by
  unfold inc
  rw [(Γ.att_swap P Q x y).price]
  abel
theorem Supplies.inc_att (h : Γ.Supplies P x) (Q : Raw L Y) (y : ∀ i, C i → Y i) :
    (Γ.att P x).inc Q (fun i p => y i p.1) = Γ.inc Q y := by
  have e := Γ.inc_swap P Q x y
  rwa [h.inc,zero_add,(h.ext (Γ.att_ext Q y)).inc,add_zero] at e
theorem Supplies.att (h : Γ.Supplies P x) :
    (Γ.att P x).Supplies Q (fun i p => y i p.1) ↔ Γ.Supplies Q y := by
  refine ⟨?_,fun k => k.ext (Γ.att_ext P x)⟩
  intro k D _ _ Δ f he
  have hh := k (he.att P x)
  exact ((h.ext he).inc_att Q (fun i d => y i (f i d))).symm.trans hh
end Ctx
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationDiamond
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation
namespace Saturation
variable {c d e : Chart L}
def Iso.symm (h : Iso c d) : Iso d c where
  e i := (h.e i).symm
  ctx := h.ctx.symm
  map i ω := (h.e i).symm_apply_eq.mpr (h.map i ω).symm
  supp := h.supp.symm
def Edge.transport (f : Edge c) (h : Iso c d) : Edge d where
  tag := f.tag
  x i t := f.x i (h.e i t)
  supplies := f.supplies.ext h.ctx.ext
  addr := f.addr
  fresh := h.supp ▸ f.fresh
  request := by simpa only [h.map] using f.request
def Edge.iso_transport (f : Edge c) (h : Iso c d) :
    Iso f.target (f.transport h).target where
  e i := (h.e i).prodCongr (Equiv.refl _)
  ctx := h.ctx.att _ _
  map i ω := Prod.ext (h.map i ω) rfl
  supp := congrArg (insert f.addr) h.supp
def Edge.after (f g : Edge c) (h : f.addr ≠ g.addr) : Edge g.target where
  tag := f.tag
  x i p := f.x i p.1
  supplies := f.supplies.ext (c.ctx.att_ext ..)
  addr := f.addr
  fresh := fun m => f.fresh ((Finset.mem_insert.mp m).resolve_left h)
  request := f.request
def Edge.swap (f g : Edge c) (h : f.addr ≠ g.addr) :
    Iso (g.after f (Ne.symm h)).target (f.after g h).target where
  e _ := swap3 ..
  ctx := c.ctx.att_swap ..
  map _ _ := rfl
  supp := Finset.insert_comm ..
theorem diamond (hd : c ≤ d) (he : c ≤ e) : ∃ k, d ≤ k ∧ e ≤ k := by
  refine Relation.church_rosser (r := Step) ?_ hd he
  rintro c d e hd (h | g)
  · exact ⟨d, .refl, .tail (.single (.iso h.symm)) hd⟩
  rcases hd with h | f
  · exact ⟨_, .single (.edge (g.transport h)), .single (.iso (g.iso_transport h))⟩
  by_cases h : f.addr = g.addr
  · obtain rfl := Edge.addr_injective h
    exact ⟨_, .refl, .refl⟩
  · exact ⟨_, .single (.edge (g.after f (Ne.symm h))),
        .tail (.single (.edge (f.after g h))) (.iso (g.swap f (Ne.symm h)))⟩
instance (c : Chart L) : IsDirectedOrder (Set.Ici c) := by
  constructor
  rintro ⟨_,hd⟩ ⟨_,he⟩
  obtain ⟨k,hdk,hek⟩ := diamond hd he
  exact ⟨⟨k,le_trans hd hdk⟩, hdk, hek⟩
end Saturation
namespace World
instance (W : World L) : W.charts.NeBot := by unfold charts; infer_instance
theorem eventually_ge {c : Chart L} (hc : W.root ≤ c) : ∀ᶠ d in W.charts, c ≤ d :=
  eventually_ge_atTop (⟨c,hc⟩ : Set.Ici W.root)
theorem eventually_root_le (W : World L) : ∀ᶠ c in W.charts, W.root ≤ c :=
  eventually_ge le_rfl
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationTyping
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation
namespace World
theorem adm_const (W : World L) (f : ∀ i, X i) :
    W.Adm (fun i _ => f i) :=
  .of_forall fun _ => .of_forall fun _ _ => rfl
theorem Adm.of_factors (hx : W.Adm x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Adm y :=
  hx.mono fun _ hc => (hc.and h).mono fun _ h ω => h.2 _ _ (h.1 ω)
theorem Adm.congr (hx : W.Adm x) (h : ∀ᶠ i in u, x i = x' i) : W.Adm x' :=
  hx.of_factors (h.mono fun i hi => by rw [hi]; simp)
theorem Adm.map (hx : W.Adm x) (f : ∀ i, X i → Y i) :
    W.Adm (fun i w => f i (x i w)) :=
  hx.of_factors (.of_forall fun i _ _ => congrArg (f i))
theorem Adm.pair (hx : W.Adm x) (hy : W.Adm y) :
    W.Adm (fun i w => (x i w, y i w)) :=
  (hx.and hy).mono fun _ hc => (hc.1.and hc.2).mono fun _ h ω => Prod.ext (h.1 ω) (h.2 ω)
theorem adm_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Adm x ↔ ∀ j, W.Adm (fun i w => x i w j) :=
  ⟨fun h j => h.map fun _ x => x j,
   fun h => (eventually_all.mpr h).mono fun _ hc =>
    (eventually_all.mpr hc).mono fun _ h ω => funext fun j => h j ω⟩
theorem local_const (W : World L) (A : ∀ i, Env (X i)) (f : ∀ i, X i) :
    W.Local A (fun i _ => f i) :=
  ⟨adm_const .., .of_forall fun _ => .of_forall fun _ _ _ _ _ => Env.rel_refl⟩
theorem Local.congr (hx : W.Local A x) (h : ∀ᶠ i in u, x i = x' i) : W.Local A x' :=
  ⟨hx.1.congr h, hx.2.mono fun _ hc => (hc.and h).mono fun i hi => by
    show Env.Local _ _ (fun _ => x' i _)
    rw [← hi.2]
    exact hi.1⟩
theorem Local.map (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Local (B i) (f i)) :
    W.Local B (fun i w => f i (x i w)) :=
  ⟨hx.1.map _, hx.2.mono fun _ hc => (hc.and hf).mono fun _ hi => hi.2.comp hi.1⟩
theorem local_prod {z : W.Val (fun i => X i × Y i)} :
    W.Local (fun i => (A i).prod (B i)) z ↔
      W.Local A (fun i w => (z i w).1) ∧ W.Local B (fun i w => (z i w).2) := by
  constructor
  · exact fun h => ⟨h.map (.of_forall fun _ => Env.local_fst),
                     h.map (.of_forall fun _ => Env.local_snd)⟩
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    exact ⟨hx.pair hy, (hx'.and hy').mono fun _ hc =>
      (hc.1.and hc.2).mono fun _ h _ _ _ r => ⟨h.1 r,h.2 r⟩⟩
theorem local_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {A : ∀ j i, Env (X j i)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Local (fun i => Env.pi (fun j => A j i)) x ↔
      ∀ j, W.Local (A j) (fun i w => x i w j) := by
  refine ⟨fun h j => h.map (.of_forall fun _ _ _ _ r => r j), ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ _ r j => hi j r⟩
theorem local_atom :
    W.Local (fun i => Env.atom I (X i)) x ↔ W.Typed I x := by
  simp [Local, Typed, Ctx.Local, Ctx.Typed]
theorem Local.typed (hx : W.Local A x) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    W.Typed I (fun i w => f i (x i w)) :=
  local_atom.mp (hx.map (hf.mono fun _ => Env.local_atom.mpr))
theorem Typed.mono (hx : W.Typed I x) (h : I ≤ J) : W.Typed J x :=
  ⟨hx.1, hx.2.mono fun _ hc => hc.mono fun _ hi => hi.mono h⟩
theorem typed_const (W : World L) (I : Sector) (f : ∀ i, X i) :
    W.Typed I (fun i _ => f i) :=
  local_atom.mp (local_const ..)
theorem Typed.of_factors (hx : W.Typed I x)
    (h : ∀ᶠ i in u, ∀ w v, x i w = x i v → y i w = y i v) :
    W.Typed I y :=
  ⟨hx.1.of_factors h, hx.2.mono fun _ hc =>
    (hc.and h).mono fun _ hi _ _ r => hi.2 _ _ (hi.1 r)⟩
theorem Typed.congr (hx : W.Typed I x) (h : ∀ᶠ i in u, x i = x' i) :
    W.Typed I x' :=
  local_atom.mp ((local_atom.mpr hx).congr h)
theorem Typed.map (hx : W.Typed I x) (f : ∀ i, X i → Y i) :
    W.Typed I (fun i w => f i (x i w)) :=
  (local_atom.mpr hx).typed (.of_forall fun _ => Env.typed_atom)
theorem Typed.pair (hx : W.Typed I x) (hy : W.Typed I y) :
    W.Typed I (fun i w => (x i w, y i w)) :=
  ⟨hx.1.pair hy.1, (hx.2.and hy.2).mono fun _ hc =>
    (hc.1.and hc.2).mono fun _ h _ _ r => Prod.ext (h.1 r) (h.2 r)⟩
theorem Typed.map₂ (hx : W.Typed I x) (hy : W.Typed I y)
    (f : ∀ i, X i → Y i → Z i) :
    W.Typed I (fun i w => f i (x i w) (y i w)) :=
  (hx.pair hy).map fun i z => f i z.1 z.2
theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) := by
  refine ⟨fun h j => h.map fun _ x => x j, ?_⟩
  intro h
  exact ⟨adm_pi.mpr fun j => (h j).1,
    (eventually_all.mpr fun j => (h j).2).mono fun _ hc =>
      (eventually_all.mpr hc).mono fun _ hi _ _ r => funext fun j => hi j r⟩
@[simp] theorem typed_zero [∀ i, Zero (X i)] : W.Typed I (0 : W.Val X) :=
  W.typed_const _ (fun _ => 0)
theorem Typed.neg [∀ i, Neg (X i)] (hx : W.Typed I x) : W.Typed I (-x) :=
  hx.map fun _ a => -a
theorem Typed.add [∀ i, Add (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x + x') :=
  hx.map₂ hx' fun _ a b => a + b
theorem Typed.sub [∀ i, Sub (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x - x') :=
  hx.map₂ hx' fun _ a b => a - b
theorem Typed.mul [∀ i, Mul (X i)] (hx : W.Typed I x) (hx' : W.Typed I x') :
    W.Typed I (x * x') :=
  hx.map₂ hx' fun _ a b => a * b
theorem typed_sum {κ : Type*} [∀ i, AddCommMonoid (X i)]
    {x : κ → W.Val X} {d : Finset κ}
    (h : ∀ j ∈ d, W.Typed I (x j)) :
    W.Typed I (∑ j ∈ d, x j) := by
  classical
  induction d using Finset.induction with
  | empty => simp
  | @insert j d hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun k hk => h k (by simp [hk]))
theorem shiftSeq_local :
    (W.shiftSeq s).Local A x ↔ W.Local A x := Iff.rfl
@[simp] theorem shiftSeq_zero (W : World L) : W.shiftSeq 0 = W := by simp [shiftSeq]
@[simp] theorem shift_zero (W : World L) : W.shift 0 = W := W.shiftSeq_zero
theorem shiftSeq_shiftSeq (W : World L) (s t : ι → Plane) :
    (W.shiftSeq s).shiftSeq t = W.shiftSeq (s+t) := by simp [shiftSeq, add_assoc]
theorem shift_shift (W : World L) (a b : Plane) :
    (W.shift a).shift b = W.shift (a+b) := shiftSeq_shiftSeq _ _ _
@[simp] theorem shiftSeq_typed : (W.shiftSeq s).Typed I x ↔ W.Typed I x := Iff.rfl
@[simp] theorem shift_typed : (W.shift a).Typed I x ↔ W.Typed I x := Iff.rfl
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

-- OAI.NumberTheory.Beal.ProbeCalculus.SaturationTransport
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
variable {W : World L} {a b : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
open Saturation
namespace World
variable {c d : Chart L}
structure Transition (c d : Chart L) where
  f : ∀ i, d.C i → c.C i
  map : ∀ i ω, f i (d.proj.map i ω) = c.proj.map i ω
  ext : c.ctx.Ext d.ctx f
  supplies {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i) :
    d.ctx.Supplies P (fun i t => x i (f i t)) ↔ c.ctx.Supplies P x
theorem transition [Costs] (h : c ≤ d) : Nonempty (Transition c d) := by
  change Relation.ReflTransGen Step c d at h
  induction h with
  | refl => exact ⟨fun _ => id, fun _ _ => rfl, Ctx.ext_refl _, fun _ _ => Iff.rfl⟩
  | @tail d e _ h ih =>
    obtain ⟨g⟩ := ih
    have : Nonempty (Transition d e) := by
      rcases h with h | f
      · exact ⟨_, h.map, h.ctx.ext, fun _ _ => h.ctx.supplies⟩
      · exact ⟨fun _ => Prod.fst, fun _ _ => rfl, Ctx.att_ext .., fun _ _ => f.supplies.att⟩
    obtain ⟨k⟩ := this
    refine ⟨fun i t => g.f i (k.f i t), fun i ω => ?_, g.ext.trans k.ext, ?_⟩
    · rw [k.map, g.map]
    · intro _ _ _ P x
      exact (k.supplies P (fun i t => x i (g.f i t))).trans (g.supplies P x)
theorem Transition.eval_lift (g : Transition c d) (x : ∀ i, c.C i → X i) :
    d.eval (c.lift x) = fun i t => x i (g.f i t) := by
  funext i t
  unfold Chart.eval Chart.lift
  rw [← g.map, Chart.map_sectionMap]
theorem Transition.ext_ctx (g : Transition c d) (W : World L) :
    (W.ctx c).Ext (W.ctx d) g.f :=
  g.ext.shift _
variable [Costs]
theorem lift_adm (hc : W.root ≤ c) (x : ∀ i, c.C i → X i) :
    W.Adm (c.lift x) := by
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  unfold Chart.Recovers
  rw [g.eval_lift]
  exact .of_forall fun i ω => congrArg _ (g.map i ω)
variable {x : ∀ i, c.C i → X i}
theorem lift_typed (hc : W.root ≤ c) (h : (W.ctx c).Typed I x) :
    W.Typed I (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)
theorem lift_local (hc : W.root ≤ c) (h : (W.ctx c).Local A x) :
    W.Local A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)
theorem lift_at (hc : W.root ≤ c) (h : (W.ctx c).At s x) :
    W.AtSeq s (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)
theorem lift_assigns (hc : W.root ≤ c) (h : (W.ctx c).Assigns A x) :
    W.Assigns A (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  exact h.ext (g.ext_ctx _)
theorem lift_free {b : ∀ i, Body (L.lab i) (X i)}
    (hc : W.root ≤ c) (h : (W.ctx c).Free (fun i => (b i).comap (x i))) :
    W.Free b (c.lift x) := by
  refine ⟨lift_adm hc _, (eventually_ge hc).mono fun d hd => ?_⟩
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift]
  simpa [Function.comp_def] using h.ext (g.ext_ctx W)
section
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X}
theorem ctx_supplies :
    (W.ctx c).Supplies P x ↔ c.ctx.Supplies (P.shift (-W.offset)) x := by
  rw [← Ctx.supplies_shift (s := -W.offset), ctx, Ctx.shift_shift, add_neg_cancel,
    Ctx.shift_zero]
theorem lift_supplies (hc : W.root ≤ c) :
    W.Supplies P (c.lift x) ↔ (W.ctx c).Supplies P x := by
  unfold Supplies
  rw [and_iff_right (lift_adm hc x)]
  refine Iff.trans ?_ (eventually_const (f := W.charts))
  apply eventually_congr
  refine (eventually_ge hc).mono fun d hd => ?_
  obtain ⟨g⟩ := transition hd
  rw [g.eval_lift, ctx_supplies, ctx_supplies, g.supplies]
end
omit [Costs] in
theorem ctx_ofCtx (Γ : Ctx L C) :
    (ofCtx Γ).ctx (ofCtx Γ).root = Γ :=
  Γ.shift_zero
variable {Γ : Ctx L C} {x : ∀ i, C i → X i}
theorem generic_typed (h : Γ.Typed I x) :
    (ofCtx Γ).Typed I (fun i ω => x i (generic Γ i ω)) :=
  lift_typed (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)
theorem generic_local (h : Γ.Local A x) :
    (ofCtx Γ).Local A (fun i ω => x i (generic Γ i ω)) :=
  lift_local (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)
theorem generic_at (h : Γ.At s x) :
    (ofCtx Γ).AtSeq s (fun i ω => x i (generic Γ i ω)) :=
  lift_at (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)
theorem generic_assigns (h : Γ.Assigns A x) :
    (ofCtx Γ).Assigns A (fun i ω => x i (generic Γ i ω)) :=
  lift_assigns (W := ofCtx Γ) (x := x) le_rfl (by rw [ctx_ofCtx]; exact h)
theorem generic_supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] {P : Raw L X} :
    (ofCtx Γ).Supplies P (fun i ω => x i (generic Γ i ω)) ↔ Γ.Supplies P x := by
  exact (lift_supplies (W := ofCtx Γ) (x := x) le_rfl).trans (by rw [ctx_ofCtx])
theorem supplies_iff_ctx
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {P : Raw L Y} {Q : Raw L Z}
    {f : ∀ i, X i → Y i} {g : ∀ i, X i → Z i} :
    (∀ (W : World L) (x : W.Val X), W.Assigns A x →
      W.Supplies P (fun i w => f i (x i w)) → W.Supplies Q (fun i w => g i (x i w))) ↔
    (∀ (C : ι → Type) [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
      (Γ : Ctx L C) (x : ∀ i, C i → X i), Γ.Assigns A x →
      Γ.Supplies P (fun i c => f i (x i c)) → Γ.Supplies Q (fun i c => g i (x i c))) := by
  constructor
  · intro h C _ _ Γ x hx hp
    exact generic_supplies.mp (h _ _ (generic_assigns hx)
      (generic_supplies (x := fun i c => f i (x i c)) |>.mpr hp))
  · intro h W x hx hp
    refine ⟨hx.1.map _, (hx.2.and hp.2).mono fun c hc => ?_⟩
    exact h _ _ _ hc.1 hc.2
end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end
