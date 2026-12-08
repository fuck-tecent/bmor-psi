import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Conjectures.Erdos.P1162.P10
import Conjectures.Erdos.P1162.P11
import Conjectures.Erdos.P1162.P12
import Conjectures.Erdos.P1162.P14
import Conjectures.Erdos.P1162.P16
import Conjectures.Erdos.P1162.P17
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M858
open Filter
open scoped Topology

namespace Erdos1162

def IsLargePrimeSubgroup {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ IsPGroup p H

noncomputable def largePrimeSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsLargePrimeSubgroup H}

private theorem largePrimeSubgroupCount_le_max (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ≤ n ∧
      largePrimeSubgroupCount n ≤ (n+1) * Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} := by
  classical
  let I := {p : Fin (n+1) // p.val.Prime ∧ 5 ≤ p.val}
  let G := Equiv.Perm (Fin n)
  let F (p : I) := {H : Subgroup G // IsPGroup p.1.val H}
  let A := {H : Subgroup G // ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ IsPGroup p H}
  let : Nonempty I := ⟨⟨⟨5, by omega⟩, (by decide : Nat.Prime 5), le_rfl⟩⟩
  let f (x : (p : I) × F p) : A := ⟨x.2.1, x.1.1.val, x.1.2.1, x.1.2.2, x.2.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨H, p, hp, hlarge, hP⟩
    by_cases h : H = ⊥
    · subst H
      exact ⟨⟨⟨⟨5, by omega⟩, (by decide : Nat.Prime 5), le_rfl⟩, ⟨⊥, IsPGroup.of_bot⟩⟩, rfl⟩
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, ha⟩ := hP.exists_card_eq
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact h (H.eq_bot_iff_card.mpr (by simpa using ha))
      have hdiv : p ∣ n.factorial := by
        have hG := H.card_subgroup_dvd_card
        rw [show Nat.card G = n.factorial by simp only [G, Nat.card_perm, Nat.card_fin], ha] at hG
        exact (dvd_pow_self p ha0).trans hG
      have hle := hp.dvd_factorial.mp hdiv
      exact ⟨⟨⟨⟨p, by omega⟩, hp, hlarge⟩, ⟨H, hP⟩⟩, rfl⟩
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : I => Nat.card (F p))
  refine ⟨p.1.val, p.2.1, p.2.2, by have := p.1.isLt; omega, ?_⟩
  calc
    _ ≤ Nat.card ((q : I) × F q) := Nat.card_le_card_of_surjective f hsurj
    _ = ∑ q : I, Nat.card (F q) := Nat.card_sigma
    _ ≤ ∑ _q : I, Nat.card (F p) := Finset.sum_le_sum (fun q _ => hp q)
    _ = Nat.card I * Nat.card (F p) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ (by simpa [I] using
      (Finite.card_subtype_le (fun p : Fin (n+1) => p.val.Prime ∧ 5 ≤ p.val)))

private theorem primeSubgroupCount_le_factorial (n p : ℕ) (hp : p.Prime) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // IsPGroup p H} ≤
      n.factorial * ((n / (p - 1) + 1) * p ^ ((n / (p - 1) + 1) ^ 2 / 4)) := by
  let : Fact p.Prime := ⟨hp⟩
  have horder (P : Sylow p (Equiv.Perm (Fin n))) : Nat.card P ≤ p ^ (n / (p - 1)) := by
    rw [P.card_eq_multiplicity, Nat.card_perm, Nat.card_fin]
    exact Nat.pow_le_pow_right hp.pos (Nat.factorization_factorial_le_div_pred hp n)
  simpa only [Nat.card_perm, Nat.card_fin] using primeSubgroupCount_quadratic_le p _ horder

theorem largePrimeSubgroupCount_le_sylow_bound (n : ℕ) (hn : 5 ≤ n) :
    ∃ p : ℕ, 5 ≤ p ∧ largePrimeSubgroupCount n ≤
      (n+1) * (n.factorial * ((n/(p-1) + 1) * p ^ ((n/(p-1) + 1)^2 / 4))) := by
  obtain ⟨p, hp, hlarge, _, hcount⟩ := largePrimeSubgroupCount_le_max n hn
  exact ⟨p, hlarge, hcount.trans (Nat.mul_le_mul_left _ (primeSubgroupCount_le_factorial n p hp))⟩

theorem largePrimeSubgroupCount_mul_pow_le :
    ∀ᶠ n : ℕ in atTop, largePrimeSubgroupCount n * 2 ^ n ≤
      Nat.card (LabelledConfiguration (n/2) (decide (n %2 = 1))) := by
  filter_upwards [eventually_ge_atTop 5, eventually_primeSubgroup_dimension_budget] with n hn hbudget
  obtain ⟨p, hlarge, hcount⟩ := largePrimeSubgroupCount_le_sylow_bound n hn
  calc
    _ ≤ ((n+1) * (n.factorial * ((n/(p-1) + 1) * p ^ ((n/(p-1) + 1)^2 / 4)))) * 2^n :=
      Nat.mul_le_mul_right _ hcount
    _ ≤ 2 ^ ((n/4)^2) := by simpa only [Nat.mul_assoc] using hbudget p hlarge
    _ ≤ _ := by simpa only [Nat.div_div_eq_div_mul] using
                  pow_le_configuration_card (n/2) (decide (n %2 = 1))

theorem largePrimeSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (largePrimeSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  exact subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le largePrimeSubgroupCount_mul_pow_le

end Erdos1162
end M858

section M861
open Filter
open scoped Topology

namespace Erdos1162

noncomputable def regularOddSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H}

noncomputable def abelianOddSubgroupCount (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ IsMulCommutative H}

open AbelianOrbit in
theorem regularOddSubgroupCount_le {n : ℕ} (hn : 0 < n) :
    regularOddSubgroupCount n ≤ n^n * n.factorial ^ (Nat.log 2 n) *
      ((n / 3 + 2) * 3 ^ ((n / 3 + 2)^2 / 4)) := by
  apply card_subgroups_of_cover
  rintro H ⟨hodd, hreg⟩
  obtain ⟨f, t, ho, hsize, h⟩ := exists_odd_cover hn H hreg hodd
  exact ⟨f, t, card_subgroups_odd_le (n/3+1) ho hsize, h⟩

theorem regularOddSubgroupCount_mul_pow_le :
    ∀ᶠ n : ℕ in atTop, regularOddSubgroupCount n * 2^n ≤
      Nat.card (LabelledConfiguration (n/2) (decide (n %2 = 1))) := by
  filter_upwards [eventually_ge_atTop 1, eventually_abelianThree_orbit_budget] with n hn hb
  exact ((Nat.mul_le_mul_right _ (regularOddSubgroupCount_le hn)).trans hb).trans (by
    simpa only [Nat.div_div_eq_div_mul] using pow_le_configuration_card (n/2) (decide (n %2 = 1)))

theorem abelianOddSubgroupCount_le_regularOdd (n : ℕ) :
    abelianOddSubgroupCount n ≤ regularOddSubgroupCount n := by
  let f (x : {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ IsMulCommutative H}) :
      {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H} := by
    let := x.property.2
    exact ⟨x.val, x.property.1, AbelianOrbit.regularOrbitImages_of_commutative x.val⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h => Subtype.ext (congrArg (fun y : {H : Subgroup (Equiv.Perm (Fin n)) // Odd (Nat.card H) ∧ AbelianOrbit.RegularOrbitImages H} => y.val) h))

theorem regularOddSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (regularOddSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) :=
  subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le regularOddSubgroupCount_mul_pow_le

theorem abelianOddSubgroupCount_div_benchmark_tendsto :
    Tendsto (fun n => (abelianOddSubgroupCount n : ℝ) / subgroupCountBenchmark n) atTop (𝓝 0) := by
  apply subgroupCount_div_benchmark_tendsto_of_mul_two_pow_le
  filter_upwards [regularOddSubgroupCount_mul_pow_le] with n hn
  exact (Nat.mul_le_mul_right _ (abelianOddSubgroupCount_le_regularOdd n)).trans hn

end Erdos1162
end M861

section M879
open Equiv MulAction
open scoped BigOperators

namespace Erdos1162

def FullSingleTripleProjection {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) : Prop :=
  Function.Surjective (fun s : S => s.val.2 0)

noncomputable def singleTripleCompressionHom (b : ℕ) :
    SymmetricTripleProduct b 1 →* Perm (Fin (b+2)) :=
  (realizeTripleSigns b 1).comp (tripleSignMap b 1)

noncomputable def singleTripleComparison {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) :
    Subgroup (Perm (Fin (b+2))) :=
  (S.map (tripleSignMap b 1)).map (realizeTripleSigns b 1)

theorem singleTripleComparison_eq_map {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) :
    singleTripleComparison S = S.map (singleTripleCompressionHom b) :=
  Subgroup.map_map _ _ _

theorem singleTripleComparison_isPGroup {b : ℕ} {S : Subgroup (SymmetricTripleProduct b 1)}
    (h : IsPGroup 2 (S.map (tripleSignMap b 1))) :
    IsPGroup 2 (singleTripleComparison S) :=
  h.map (realizeTripleSigns b 1)

noncomputable abbrev placeSingleTriple {b : ℕ} (u : Fin 3 ↪ Fin (b+3)) :
    SymmetricTripleProduct b 1 →* Perm (Fin (b+3)) :=
  placeSymmetricTriples (b := b) (t := 1) u

theorem singleTripleKernel_le_of_full {b : ℕ} {S : Subgroup (SymmetricTripleProduct b 1)}
    (hB : IsPGroup 2 (S.map (tripleSignMap b 1))) (hfull : FullSingleTripleProjection S) :
    (tripleSignMap b 1).ker ≤ S := by
  let f := tripleSignMap b 1
  let p : SymmetricTripleProduct b 1 →* symmetricBlock 3 :=
    (Pi.evalMonoidHom (fun _ : Fin 1 => symmetricBlock 3) 0).comp (MonoidHom.snd _ _)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hthree : 3 ∣ Nat.card S := by
    have hloc := Subgroup.card_dvd_of_surjective (f := p.domRestrict S) hfull
    have hc : Nat.card (symmetricBlock 3) = 6 := by
      rw [show symmetricBlock 3 = (⊤ : Subgroup (Perm (Fin 3))) from rfl,
        Subgroup.card_top, Nat.card_perm, Nat.card_fin]
      decide
    rw [hc] at hloc
    exact (by decide : 3 ∣ 6).trans hloc
  have hcardIntersection : Nat.card (f.ker.subgroupOf S) = Nat.card (S.subgroupOf f.ker) := by
    calc
      _ = Nat.card (f.ker ⊓ S : Subgroup (SymmetricTripleProduct b 1)) := by
        rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_subtype]
      _ = Nat.card (S ⊓ f.ker : Subgroup (SymmetricTripleProduct b 1)) := by rw [inf_comm]
      _ = _ := by rw [← Subgroup.subgroupOf_map_subtype, Subgroup.card_subtype]
  have horder : Nat.card (S.subgroupOf f.ker) * Nat.card (S.map f) = Nat.card S := by
    simpa only [MonoidHom.ker_domRestrict, hcardIntersection, MonoidHom.domRestrict_range] using
      Subgroup.card_ker_mul_card_range (f.domRestrict S)
  obtain ⟨k, hk⟩ := hB.exists_card_eq
  change Nat.card (S.map f) = 2^k at hk
  have hn : ¬ 3 ∣ Nat.card (S.map f) := by
    rw [hk]
    intro h
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.prime.dvd_of_dvd_pow h)
  have hd : 3 ∣ Nat.card (S.subgroupOf f.ker) :=
    ((Nat.prime_three.dvd_mul).mp (horder.symm ▸ hthree)).resolve_right hn
  have hker : Nat.card f.ker = 3 := by
    simpa only [f, pow_one] using card_tripleSignMap_ker b 1
  have hcard : Nat.card (S.subgroupOf f.ker) = Nat.card f.ker := by
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    simpa only [hker] using hd
  have htop : S.subgroupOf f.ker = ⊤ := Subgroup.eq_top_of_card_eq _ hcard
  intro x hx
  change x ∈ f.ker at hx
  have hx' : (⟨x, hx⟩ : f.ker) ∈ S.subgroupOf f.ker := by
    rw [htop]
    trivial
  exact hx'

noncomputable def restoreSingleTriple {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (J : Subgroup (Perm (Fin (b+2)))) : Subgroup (Perm (Fin (b+3))) :=
  ((J.comap (realizeTripleSigns b 1)).comap (tripleSignMap b 1)).map (placeSingleTriple u)

theorem restoreSingleTriple_comparison {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    {S : Subgroup (SymmetricTripleProduct b 1)}
    (hB : IsPGroup 2 (S.map (tripleSignMap b 1))) (hfull : FullSingleTripleProjection S) :
    restoreSingleTriple u (singleTripleComparison S) = S.map (placeSingleTriple u) := by
  rw [restoreSingleTriple, singleTripleComparison,
    Subgroup.comap_map_eq_self_of_injective (realizeTripleSigns_injective b 1),
    Subgroup.comap_map_eq_self (singleTripleKernel_le_of_full hB hfull)]

def HasFullSingleTripleComparison (b : ℕ) (P : Subgroup (Perm (Fin (b+2))) → Prop)
    (H : Subgroup (Perm (Fin (b+3)))) : Prop :=
  ∃ (u : Fin 3 ↪ Fin (b+3)) (S : Subgroup (SymmetricTripleProduct b 1)),
    IsPGroup 2 (S.map (tripleSignMap b 1)) ∧ FullSingleTripleProjection S ∧
      S.map (placeSingleTriple u) = H ∧ P (singleTripleComparison S)

theorem HasFullSingleTripleComparison.hasBinarySignTriplePacket {b : ℕ}
    {P : Subgroup (Perm (Fin (b+2))) → Prop} {H : Subgroup (Perm (Fin (b+3)))}
    (h : HasFullSingleTripleComparison b P H) : HasBinarySignTriplePacket b 1 H := by
  obtain ⟨u, S, hB, _, he, _⟩ := h
  exact ⟨u, S, hB, he⟩

theorem card_hasFullSingleTripleComparison_le (b : ℕ)
    (P : Subgroup (Perm (Fin (b+2))) → Prop) :
    Nat.card {H // HasFullSingleTripleComparison b P H} ≤
      (b+3).descFactorial 3 * Nat.card {J : Subgroup (Perm (Fin (b+2))) // IsPGroup 2 J ∧ P J} := by
  classical
  let A := {H // HasFullSingleTripleComparison b P H}
  let B := {J : Subgroup (Perm (Fin (b+2))) // IsPGroup 2 J ∧ P J}
  let Code := (Fin 3 ↪ Fin (b+3)) × B
  let recover (z : Code) := restoreSingleTriple z.1 z.2.val
  have hw (H : A) : ∃ z : Code, recover z = H.val := by
    obtain ⟨u, S, hB, hfull, he, hp⟩ := H.property
    exact ⟨(u, ⟨singleTripleComparison S, singleTripleComparison_isPGroup hB, hp⟩),
      (restoreSingleTriple_comparison u hB hfull).trans he⟩
  have hinj : Function.Injective (fun H : A => (hw H).choose) := fun H J he =>
    Subtype.ext ((hw H).choose_spec.symm.trans ((congrArg recover he).trans (hw J).choose_spec))
  apply (Nat.card_le_card_of_injective _ hinj).trans_eq
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3 ↪ Fin (b+3)),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

def singleTripleExterior (b : ℕ) (S : Subgroup (SymmetricTripleProduct b 1)) :
    Subgroup (Perm (Fin b)) :=
  S.map (MonoidHom.fst _ _)

noncomputable def singleTripleSourceExterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3)) :
    Fin b ↪ Fin (b+3) :=
  ⟨fun j => supportChart u (.inr j),
    fun _ _ h => Sum.inr.inj ((supportChart u).injective h)⟩

private def singleTripleComparatorLabel (b : ℕ) : Fin 2 ⊕ Fin b ≃ Fin (b+2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 b))

def singleTripleComparatorExterior (b : ℕ) : Fin b ↪ Fin (b+2) :=
  ⟨fun j => singleTripleComparatorLabel b (.inr j),
    fun _ _ h => Sum.inr.inj ((singleTripleComparatorLabel b).injective h)⟩

def singleTripleComparatorPair (b : ℕ) : Fin 2 ↪ Fin (b+2) :=
  ⟨fun i => singleTripleComparatorLabel b (.inl (equalBlockLabel 2 1 ⟨0, i⟩)),
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp ((equalBlockLabel 2 1).injective
      (Sum.inl.inj ((singleTripleComparatorLabel b).injective h)))).2⟩

private theorem placeSingleTriple_exterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (s : SymmetricTripleProduct b 1) (j : Fin b) :
    placeSingleTriple u s (singleTripleSourceExterior u j) =
      singleTripleSourceExterior u (s.1 j) :=
  supportAction_apply_exterior u (symmetricPacket 3 1).range
    (s.1, ⟨symmetricPacket 3 1 s.2, ⟨s.2, rfl⟩⟩) j

private theorem singleTripleCompression_exterior {b : ℕ} (s : SymmetricTripleProduct b 1)
    (j : Fin b) :
    singleTripleCompressionHom b s (singleTripleComparatorExterior b j) =
      singleTripleComparatorExterior b (s.1 j) := by
  let a (i : Fin 1) := signPairEquiv.symm (symmetricBlockSign 3 (s.2 i))
  let e := singleTripleComparatorLabel b
  change e ((sumCongr (symmetricPacket 2 1 a) s.1) (e.symm (e (.inr j)))) = e (.inr (s.1 j))
  rw [e.symm_apply_apply]
  rfl

private theorem singleTripleCompression_pair {b : ℕ} (s : SymmetricTripleProduct b 1)
    (i : Fin 2) :
    singleTripleCompressionHom b s (singleTripleComparatorPair b i) =
      singleTripleComparatorPair b ((signPairEquiv.symm (symmetricBlockSign 3 (s.2 0))).val i) := by
  let a (j : Fin 1) := signPairEquiv.symm (symmetricBlockSign 3 (s.2 j))
  let e := singleTripleComparatorLabel b
  let z := equalBlockLabel 2 1
  have hp : symmetricPacket 2 1 a (z ⟨0, i⟩) = z ⟨0, (a 0).val i⟩ :=
    labelledPermHom_apply_block z _ 0 i
  change e ((sumCongr (symmetricPacket 2 1 a) s.1) (e.symm (e (.inl (z ⟨0,i⟩))))) =
    e (.inl (z ⟨0, (a 0).val i⟩))
  rw [e.symm_apply_apply]
  exact congrArg (fun j => e (.inl j)) hp

theorem singleTripleSource_inducesExterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (S : Subgroup (SymmetricTripleProduct b 1)) :
    InducesLocalAction (S.map (placeSingleTriple u)) (singleTripleSourceExterior u)
      (singleTripleExterior b S) := by
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s.1, ⟨s, hs, rfl⟩⟩, placeSingleTriple_exterior u s⟩
  · intro j
    obtain ⟨s, hs, he⟩ := j.property
    change s.1 = j.val at he
    have hm : placeSingleTriple u s ∈ S.map (placeSingleTriple u) :=
      Subgroup.mem_map_of_mem _ hs
    refine ⟨placeSingleTriple u s, hm, fun i => ?_⟩
    rw [placeSingleTriple_exterior, he]

theorem singleTripleComparison_inducesExterior {b : ℕ} (S : Subgroup (SymmetricTripleProduct b 1)) :
    InducesLocalAction (singleTripleComparison S) (singleTripleComparatorExterior b)
      (singleTripleExterior b S) := by
  rw [singleTripleComparison_eq_map]
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨⟨s.1, ⟨s, hs, rfl⟩⟩, singleTripleCompression_exterior s⟩
  · intro j
    obtain ⟨s, hs, he⟩ := j.property
    change s.1 = j.val at he
    refine ⟨singleTripleCompressionHom b s, ⟨s, hs, rfl⟩, fun i => ?_⟩
    rw [singleTripleCompression_exterior, he]

theorem singleTripleComparison_inducesPair {b : ℕ} {S : Subgroup (SymmetricTripleProduct b 1)}
    (hfull : FullSingleTripleProjection S) :
    InducesLocalAction (singleTripleComparison S) (singleTripleComparatorPair b)
      (symmetricBlock 2) := by
  rw [singleTripleComparison_eq_map]
  constructor
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨signPairEquiv.symm (symmetricBlockSign 3 (s.2 0)), singleTripleCompression_pair s⟩
  · intro p
    obtain ⟨q, hq⟩ := symmetricBlockSign_surjective 3 (signPairEquiv p)
    obtain ⟨s, hs⟩ := hfull q
    change s.val.2 0 = q at hs
    refine ⟨singleTripleCompressionHom b s.val, ⟨s.val, s.property, rfl⟩, ?_⟩
    intro i
    rw [singleTripleCompression_pair, hs, hq, signPairEquiv.symm_apply_apply]

theorem singleTripleSourceExterior_notMem_marker {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (j : Fin b) : singleTripleSourceExterior u j ∉ Set.range u := by
  rintro ⟨i, hi⟩
  exact nomatch ((supportChart u).injective ((supportChart_inl u i).trans hi))

theorem singleTripleSource_marker_or_exterior {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (x : Fin (b+3)) :
    x ∈ Set.range u ∨ x ∈ Set.range (singleTripleSourceExterior u) := by
  obtain ⟨i | j, rfl⟩ := (supportChart u).surjective x
  · exact Or.inl ⟨i, (supportChart_inl u i).symm⟩
  · exact Or.inr ⟨j, rfl⟩

theorem singleTripleComparatorExterior_notMem_pair (b : ℕ) (j : Fin b) :
    singleTripleComparatorExterior b j ∉ Set.range (singleTripleComparatorPair b) := by
  rintro ⟨i, hi⟩
  exact nomatch ((singleTripleComparatorLabel b).injective hi)

theorem singleTripleComparator_pair_or_exterior (b : ℕ) (x : Fin (b+2)) :
    x ∈ Set.range (singleTripleComparatorPair b) ∨
      x ∈ Set.range (singleTripleComparatorExterior b) := by
  obtain ⟨i | j, rfl⟩ := (singleTripleComparatorLabel b).surjective x
  · obtain ⟨⟨c, k⟩, rfl⟩ := (equalBlockLabel 2 1).surjective i
    have hc : c = 0 := Subsingleton.elim _ _
    subst c
    exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

private theorem equalBlockLabel_three_one (i : Fin 3) :
    equalBlockLabel 3 1 ⟨0, i⟩ = i := by
  apply Fin.ext
  change i.val + 3 * 0 = i.val
  simp

private theorem symmetricPacket_single_const (p : symmetricBlock 3) :
    symmetricPacket 3 1 (fun _ => p) = p.val := by
  apply Equiv.ext
  intro i
  have h := labelledPermHom_apply_block (equalBlockLabel 3 1)
    (blockMap (fun _ : Fin 1 => (symmetricBlock 3).subtype) (fun _ => p)) 0 i
  change symmetricPacket 3 1 (fun _ => p) (equalBlockLabel 3 1 ⟨0,i⟩) =
    equalBlockLabel 3 1 ⟨0,p.val i⟩ at h
  simpa only [equalBlockLabel_three_one] using h

private theorem placeSingleTriple_const {b : ℕ} (u : Fin 3 ↪ Fin (b+3))
    (k : Perm (Fin b)) (p : symmetricBlock 3) :
    placeSingleTriple u (k, fun _ => p) = supportAction u (symmetricBlock 3) (k, p) := by
  change (supportChart u).permCongrHom
      (sumCongr (symmetricPacket 3 1 (fun _ => p)) k) =
    (supportChart u).permCongrHom (sumCongr p.val k)
  rw [symmetricPacket_single_const]

theorem exists_fullSingleTriple_of_marked {b : ℕ}
    (H : Subgroup (Perm (Fin (b+3)))) (u : Fin 3 ↪ Fin (b+3))
    (hu : InducesLocalAction H u (symmetricBlock 3)) :
    ∃ S : Subgroup (SymmetricTripleProduct b 1),
      FullSingleTripleProjection S ∧ S.map (placeSingleTriple u) = H := by
  let S := H.comap (placeSingleTriple u)
  refine ⟨S, ?_, ?_⟩
  · intro p
    obtain ⟨g, hg, hgp⟩ := hu.2 p
    obtain ⟨k, hk⟩ := exists_supportAction u (symmetricBlock 3) g p hgp
    have hplace : placeSingleTriple u (k, fun _ => p) ∈ H := by
      rw [placeSingleTriple_const, hk]
      exact hg
    exact ⟨⟨(k, fun _ => p), hplace⟩, rfl⟩
  · ext g
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro hg
      obtain ⟨p, hp⟩ := hu.1 g hg
      obtain ⟨k, hk⟩ := exists_supportAction u (symmetricBlock 3) g p hp
      have hplace := (placeSingleTriple_const u k p).trans hk
      exact ⟨(k, fun _ => p), show placeSingleTriple u (k, fun _ => p) ∈ H from
        hplace.symm ▸ hg, hplace⟩

theorem singleTripleExterior_isPGroup_of_binary_orbits {b : ℕ}
    {H : Subgroup (Perm (Fin (b+3)))} (u : Fin 3 ↪ Fin (b+3))
    (S : Subgroup (SymmetricTripleProduct b 1)) (he : S.map (placeSingleTriple u) = H)
    (hExterior : ∀ j : Fin b, IsPGroup 2 (transitiveConstituent H
      (Quotient.mk'' (singleTripleSourceExterior u j)))) :
    IsPGroup 2 (singleTripleExterior b S) := by
  classical
  intro q
  obtain ⟨s, hs, hq⟩ := q.property
  change s.1 = q.val at hq
  let g : H := ⟨placeSingleTriple u s, by rw [← he]; exact ⟨s, hs, rfl⟩⟩
  let o (j : Fin b) : orbitRel.Quotient H (Fin (b+3)) :=
    Quotient.mk'' (singleTripleSourceExterior u j)
  let ρ (j : Fin b) := toTransitiveConstituent H (o j)
  choose k hk using fun j : Fin b => hExterior j (ρ j g)
  let K := ∑ j : Fin b, k j
  refine ⟨K, Subtype.ext ?_⟩
  change q.val^(2^K) = 1
  rw [← hq]
  apply Equiv.ext
  intro j
  let x := singleTripleSourceExterior u j
  let y : (o j).orbit := ⟨x, orbitRel.Quotient.mem_orbit.mpr rfl⟩
  have hle : k j ≤ K := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ j)
  have hpow : ρ j g ^ (2^K) = 1 := by
    rw [(Nat.add_sub_of_le hle).symm, pow_add, pow_mul, hk j, one_pow]
  have hfix : (g.val^(2^K)) x = x := by
    have hh := (map_pow (ρ j) g (2^K)).trans hpow
    have h := congrArg (fun z : transitiveConstituent H (o j) => (z.val y).val) hh
    change (g^(2^K) : H).val x = x at h
    simpa only [Subgroup.coe_pow] using h
  have hplaced : (g.val^(2^K)) x = singleTripleSourceExterior u ((s.1^(2^K)) j) := by
    change (placeSingleTriple u s ^ (2^K)) _ = _
    rw [← map_pow]
    exact placeSingleTriple_exterior u (s^(2^K)) j
  exact (singleTripleSourceExterior u).injective (hplaced.symm.trans hfix)

private theorem singleTripleSign_square (v : Multiplicative (Fin 1 → ZMod 2)) : v^2 = 1 := by
  rw [pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (v.toAdd i)

theorem singleTripleSignImage_isPGroup_of_exterior {b : ℕ}
    (S : Subgroup (SymmetricTripleProduct b 1)) (hExterior : IsPGroup 2 (singleTripleExterior b S)) :
    IsPGroup 2 (S.map (tripleSignMap b 1)) := by
  intro q
  obtain ⟨s, hs, hq⟩ := q.property
  obtain ⟨k, hk⟩ := hExterior ⟨s.1, ⟨s, hs, rfl⟩⟩
  refine ⟨k+1, Subtype.ext ?_⟩
  change q.val^(2^(k+1)) = 1
  rw [← hq]
  apply Prod.ext
  · have h := congrArg Subtype.val hk
    change s.1^(2^k) = 1 at h
    change s.1^(2^(k+1)) = 1
    rw [show (2:ℕ)^(k+1) = 2^k * 2 from pow_succ _ _, pow_mul, h, one_pow]
  · funext i
    change (symmetricBlockSign 3 (s.2 i))^(2^(k+1)) = 1
    rw [show (2:ℕ)^(k+1) = 2 * 2^k from pow_succ' _ _, pow_mul, singleTripleSign_square, one_pow]

theorem exists_fullSingleTriple_of_marked_binaryExterior {b : ℕ}
    (H : Subgroup (Perm (Fin (b+3)))) (u : Fin 3 ↪ Fin (b+3))
    (hu : InducesLocalAction H u (symmetricBlock 3))
    (hExterior : ∀ j : Fin b, IsPGroup 2 (transitiveConstituent H
      (Quotient.mk'' (singleTripleSourceExterior u j)))) :
    ∃ S : Subgroup (SymmetricTripleProduct b 1), IsPGroup 2 (S.map (tripleSignMap b 1)) ∧
      FullSingleTripleProjection S ∧ S.map (placeSingleTriple u) = H := by
  obtain ⟨S, hfull, he⟩ := exists_fullSingleTriple_of_marked H u hu
  exact ⟨S, singleTripleSignImage_isPGroup_of_exterior S
    (singleTripleExterior_isPGroup_of_binary_orbits u S he hExterior), hfull, he⟩

end Erdos1162
end M879

section M886
open Equiv
open scoped commutatorElement

namespace Erdos1162

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem commutator_mem_firstDerived {G : Type*} [Group G] (a b : G) :
    ⁅a,b⁆ ∈ Subgroup.derivedSeries G 1 := by
  change ⁅a,b⁆ ∈ ⁅(⊤ : Subgroup G),⊤⁆
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem symmetric_three_even_commutator :
    ∀ a b : Perm (Fin 3), Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → ⁅a,b⁆ = 1 := by
  decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem symmetric_three_secondDerived_eq_bot :
    Subgroup.derivedSeries (Perm (Fin 3)) 2 = ⊥ := by
  have ha : Subgroup.derivedSeries (Perm (Fin 3)) 1 ≤ alternatingGroup (Fin 3) := by
    rw [Subgroup.derivedSeries_one]
    exact alternatingGroup.commutator_perm_le
  change ⁅Subgroup.derivedSeries (Perm (Fin 3)) 1,Subgroup.derivedSeries (Perm (Fin 3)) 1⁆ = ⊥
  rw [eq_bot_iff,Subgroup.commutator_le]
  intro a ha' b hb'
  exact Subgroup.mem_bot.mpr (symmetric_three_even_commutator a b
    (Equiv.Perm.mem_alternatingGroup.mp (ha ha'))
    (Equiv.Perm.mem_alternatingGroup.mp (ha hb')))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private abbrev fourSwap (i j : Fin 4) : Perm (Fin 4) := Equiv.swap i j

set_option maxRecDepth 2048 in
private def symmetricFourDerivedCycle : Perm (Fin 4) := ⁅fourSwap 0 1,fourSwap 0 2⁆

set_option maxHeartbeats 800000 in
private def symmetricFourDerivedDouble : Perm (Fin 4) :=
  ⁅symmetricFourDerivedCycle,⁅fourSwap 0 1,fourSwap 0 3⁆⁆

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem symmetric_four_secondDerived_eq_pairing_ker :
    Subgroup.derivedSeries (Perm (Fin 4)) 2 = quartetPairingOnFour.ker := by
  apply le_antisymm
  · intro x hx
    have h := map_derivedSeries_le_derivedSeries quartetPairingOnFour 2
      (Subgroup.mem_map_of_mem quartetPairingOnFour hx)
    rw [symmetric_three_secondDerived_eq_bot] at h
    exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp h)
  · haveI : (Subgroup.derivedSeries (Perm (Fin 4)) 2).Normal := Subgroup.derivedSeries_normal _ _
    apply quartetPairingOnFour_ker_le_of_ne_bot _ inferInstance
    intro hbot
    have h : symmetricFourDerivedDouble ∈ Subgroup.derivedSeries (Perm (Fin 4)) 2 :=
      Subgroup.commutator_mem_commutator
        (commutator_mem_firstDerived (fourSwap 0 1 : Perm (Fin 4)) (fourSwap 0 2))
        (commutator_mem_firstDerived (fourSwap 0 1 : Perm (Fin 4)) (fourSwap 0 3))
    rw [hbot] at h
    exact (by decide : symmetricFourDerivedDouble ≠ 1) (Subgroup.mem_bot.mp h)

variable {J : Type*} [Group J]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
def symmetricFourSecondDerivedMap (f : J →* Perm (Fin 4)) (hf : Function.Surjective f) :
    Subgroup.derivedSeries J 2 →* quartetPairingOnFour.ker :=
  (f.comp (Subgroup.derivedSeries J 2).subtype).codRestrict _ (fun x => by
    rw [← symmetric_four_secondDerived_eq_pairing_ker, ← map_derivedSeries_eq hf 2]
    exact Subgroup.mem_map_of_mem f x.property)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
@[simp] theorem symmetricFourSecondDerivedMap_apply
    (f : J →* Perm (Fin 4)) (hf : Function.Surjective f) (x : Subgroup.derivedSeries J 2) :
    (symmetricFourSecondDerivedMap f hf x).val = f x.val := rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem symmetricFourSecondDerivedMap_surjective
    (f : J →* Perm (Fin 4)) (hf : Function.Surjective f) :
    Function.Surjective (symmetricFourSecondDerivedMap f hf) := by
  intro z
  have hz : z.val ∈ (Subgroup.derivedSeries J 2).map f := by
    rw [map_derivedSeries_eq hf 2, symmetric_four_secondDerived_eq_pairing_ker]
    exact z.property
  obtain ⟨x,hx,he⟩ := hz
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem symmetric_four_derived_commutator_test :
    ∀ x : Perm (Fin 4),
      ⁅⁅x,fourSwap 2 3⁆,symmetricFourDerivedCycle⁆ = 1 →
      ⁅⁅x,fourSwap 1 2 * fourSwap 1 3⁆,symmetricFourDerivedCycle⁆ = 1 → x = 1 := by
  decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
private theorem symmetric_four_ker_le_of_inter_secondDerived_le
    (f g : J →* Perm (Fin 4)) (hg : Function.Surjective g)
    (h : f.ker ⊓ Subgroup.derivedSeries J 2 ≤ g.ker) : f.ker ≤ g.ker := by
  intro x hx
  obtain ⟨a,ha⟩ := hg (fourSwap 0 1)
  obtain ⟨b,hb⟩ := hg (fourSwap 0 2)
  have hcomm (y : J) : ⁅⁅g x,g y⁆,symmetricFourDerivedCycle⁆ = 1 := by
    have h₂ : ⁅⁅x,y⁆,⁅a,b⁆⁆ ∈ Subgroup.derivedSeries J 2 :=
      Subgroup.commutator_mem_commutator (commutator_mem_firstDerived x y)
        (commutator_mem_firstDerived a b)
    have h₁ : ⁅⁅x,y⁆,⁅a,b⁆⁆ ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_commutatorElement,map_commutatorElement,
        MonoidHom.mem_ker.mp hx]
      simp [commutatorElement_def]
    have hz := MonoidHom.mem_ker.mp (h ⟨h₁,h₂⟩)
    rw [map_commutatorElement,map_commutatorElement,map_commutatorElement,ha,hb] at hz
    exact hz
  obtain ⟨u,hu⟩ := hg (fourSwap 2 3)
  obtain ⟨v,hv⟩ := hg (fourSwap 1 2 * fourSwap 1 3)
  exact MonoidHom.mem_ker.mpr (symmetric_four_derived_commutator_test (g x)
    (by simpa only [hu] using hcomm u) (by simpa only [hv] using hcomm v))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem symmetric_four_ker_eq_of_inter_secondDerived_eq
    (f g : J →* Perm (Fin 4)) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker ⊓ Subgroup.derivedSeries J 2 = g.ker ⊓ Subgroup.derivedSeries J 2) : f.ker = g.ker := by
  exact le_antisymm
    (symmetric_four_ker_le_of_inter_secondDerived_le f g hg (h.le.trans inf_le_left))
    (symmetric_four_ker_le_of_inter_secondDerived_le g f hf (h.ge.trans inf_le_left))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
theorem symmetric_four_ker_eq_of_secondDerivedMap_ker_eq
    (f g : J →* Perm (Fin 4)) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : (symmetricFourSecondDerivedMap f hf).ker = (symmetricFourSecondDerivedMap g hg).ker) :
    f.ker = g.ker := by
  apply symmetric_four_ker_eq_of_inter_secondDerived_eq f g hf hg
  ext x
  change (x ∈ f.ker ∧ x ∈ Subgroup.derivedSeries J 2) ↔ (x ∈ g.ker ∧ x ∈ Subgroup.derivedSeries J 2)
  by_cases hx : x ∈ Subgroup.derivedSeries J 2
  · have mem_iff (p : J →* Perm (Fin 4)) (hp : Function.Surjective p) :
        x ∈ p.ker ↔ (⟨x,hx⟩ : Subgroup.derivedSeries J 2) ∈ (symmetricFourSecondDerivedMap p hp).ker := by
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
      constructor
      · exact fun h' => Subtype.ext h'
      · exact congrArg Subtype.val
    rw [mem_iff f hf,mem_iff g hg,h]
  · simp only [hx,and_false]

end Erdos1162
end M886

section M920
open MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

variable {A B Q I : Type} [Group A] [Group B] [Group Q] [MulAction Q I]

def cubicKernelClass (ρ : A →* WreathProduct B Q I) (f : B →* Equiv.Perm (Fin 3)) (i : I) :
    Set I :=
  {j | (quartetCubicCoordinate ρ f j).ker = (quartetCubicCoordinate ρ f i).ker}

@[simp]
theorem mem_cubicKernelClass {ρ : A →* WreathProduct B Q I} {f : B →* Equiv.Perm (Fin 3)}
    {i j : I} :
    j ∈ cubicKernelClass ρ f i ↔
      (quartetCubicCoordinate ρ f j).ker = (quartetCubicCoordinate ρ f i).ker :=
  Iff.rfl

variable {ρ : A →* WreathProduct B Q I} {f : B →* Equiv.Perm (Fin 3)}

private theorem conjNormal_mem_ker_quartetCubicCoordinate_smul_iff (x : A)
    (y : quartetCubicCore ρ f) (i : I) :
    MulAut.conjNormal x y ∈ (quartetCubicCoordinate ρ f ((ρ x).right • i)).ker ↔
      y ∈ (quartetCubicCoordinate ρ f i).ker := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, quartetCubicCoordinate_conj, conj_eq_one_iff]

private theorem ker_quartetCubicCoordinate_smul_eq (x : A) {i j : I}
    (h : (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker) :
    (quartetCubicCoordinate ρ f ((ρ x).right • i)).ker =
      (quartetCubicCoordinate ρ f ((ρ x).right • j)).ker := by
  ext z
  obtain ⟨y, rfl⟩ := (MulAut.conjNormal x).surjective z
  rw [conjNormal_mem_ker_quartetCubicCoordinate_smul_iff,
    conjNormal_mem_ker_quartetCubicCoordinate_smul_iff, h]

private theorem ker_quartetCubicCoordinate_smul_eq_iff (x : A) {i j : I} :
    (quartetCubicCoordinate ρ f ((ρ x).right • i)).ker =
        (quartetCubicCoordinate ρ f ((ρ x).right • j)).ker ↔
      (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker := by
  refine ⟨fun h => ?_, ker_quartetCubicCoordinate_smul_eq x⟩
  have h' := ker_quartetCubicCoordinate_smul_eq x⁻¹ h
  simpa only [map_inv, SemidirectProduct.inv_right, inv_smul_smul] using h'

theorem natCard_cubicKernelClass_le_two [Finite I] (hI : Nat.card I = 4)
    (htrans : ∀ i j : I, ∃ x : A, (ρ x).right • i = j)
    (hne : ∃ i j : I, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker)
    (k : I) : Nat.card (cubicKernelClass ρ f k) ≤ 2 := by

  let : MulAction A I := MulAction.compHom I (blockProjection.comp ρ)
  have : IsPretransitive A I := ⟨htrans⟩

  have hsmul (x : A) : x • cubicKernelClass ρ f k = cubicKernelClass ρ f ((ρ x).right • k) := by
    ext j
    have hj : (ρ x).right • (x⁻¹ • j) = j := by
      show (ρ x).right • (ρ x⁻¹).right • j = j
      rw [map_inv, SemidirectProduct.inv_right, smul_inv_smul]
    rw [Set.mem_smul_set_iff_inv_smul_mem, mem_cubicKernelClass, mem_cubicKernelClass,
      ← ker_quartetCubicCoordinate_smul_eq_iff x, hj]
  have hblock : IsBlock A (cubicKernelClass ρ f k) := by
    rw [isBlock_iff_smul_eq_of_nonempty]
    rintro x ⟨j, hjx, hjk⟩
    rw [hsmul x] at hjx ⊢
    ext l
    rw [mem_cubicKernelClass, mem_cubicKernelClass, ← mem_cubicKernelClass.mp hjx,
      mem_cubicKernelClass.mp hjk]
  have hprod := card_mul_card_blockSystem hblock ⟨k, mem_cubicKernelClass.mpr rfl⟩

  obtain ⟨j, hj⟩ : ∃ j, j ∉ cubicKernelClass ρ f k := by
    obtain ⟨i₁, i₂, h⟩ := hne
    by_cases h₁ : i₁ ∈ cubicKernelClass ρ f k
    · exact ⟨i₂, fun h₂ =>
        h ((mem_cubicKernelClass.mp h₁).trans (mem_cubicKernelClass.mp h₂).symm)⟩
    · exact ⟨i₁, h₁⟩
  obtain ⟨x, hx⟩ := htrans k j
  have htwo : 2 ≤ Nat.card (blockSystem A (cubicKernelClass ρ f k)) := by
    have hne' : (⟨_, mem_orbit_self _⟩ : blockSystem A (cubicKernelClass ρ f k)) ≠
        ⟨x • cubicKernelClass ρ f k, mem_orbit _ x⟩ := by
      intro h
      have hC : cubicKernelClass ρ f k = x • cubicKernelClass ρ f k := congrArg Subtype.val h
      have hjx : j ∈ x • cubicKernelClass ρ f k := by
        rw [hsmul x, hx]
        exact mem_cubicKernelClass.mpr rfl
      exact hj (by rw [hC]; exact hjx)
    exact Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨_, _, hne'⟩⟩
  rw [hI] at hprod
  have := Nat.mul_le_mul_left (Nat.card (cubicKernelClass ρ f k)) htwo
  omega

theorem exists_label_injOn_cubicKernelClass [Finite I] (hI : Nat.card I = 4)
    (htrans : ∀ i j : I, ∃ x : A, (ρ x).right • i = j)
    (hne : ∃ i j : I, (quartetCubicCoordinate ρ f i).ker ≠ (quartetCubicCoordinate ρ f j).ker) :
    ∃ χ : I → Fin 2, ∀ i j,
      (quartetCubicCoordinate ρ f i).ker = (quartetCubicCoordinate ρ f j).ker →
        χ i = χ j → i = j := by
  classical

  have hemb (H : Subgroup (quartetCubicCore ρ f)) :
      Nonempty ({j : I // (quartetCubicCoordinate ρ f j).ker = H} ↪ Fin 2) := by
    by_cases hH : ∃ i, (quartetCubicCoordinate ρ f i).ker = H
    · obtain ⟨i, rfl⟩ := hH
      let : Fintype (cubicKernelClass ρ f i) := Fintype.ofFinite _
      exact Function.Embedding.nonempty_of_card_le (α := cubicKernelClass ρ f i) (by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
        exact natCard_cubicKernelClass_le_two hI htrans hne i)
    · exact ⟨⟨fun j => absurd ⟨j.1, j.2⟩ hH, fun j => absurd ⟨j.1, j.2⟩ hH⟩⟩
  let emb (H : Subgroup (quartetCubicCore ρ f)) := Classical.choice (hemb H)
  refine ⟨fun j => emb _ ⟨j, rfl⟩, fun i j hij hχ => ?_⟩
  have hcast (H : Subgroup (quartetCubicCore ρ f))
      (hj : (quartetCubicCoordinate ρ f j).ker = H) : emb H ⟨j, hj⟩ = emb _ ⟨j, rfl⟩ := by
    subst hj
    rfl
  dsimp only at hχ
  rw [← hcast _ hij.symm] at hχ
  exact congrArg Subtype.val ((emb _).injective hχ)

end Erdos1162
end M920

section M951
open Equiv

namespace Erdos1162

abbrev ThreePairAlternatingProduct := alternatingGroup (Fin 4) × Multiplicative (ZMod 2)

abbrev threePairAlternatingCoreHom : ThreePairAlternatingProduct →* Perm (Fin 3) :=
  quartetPairingOnFour.comp ((alternatingGroup (Fin 4)).subtype.comp (MonoidHom.fst ..))

abbrev threePairAlternatingCore : Subgroup ThreePairAlternatingProduct :=
  threePairAlternatingCoreHom.ker

private def doubleSwapOne : Perm (Fin 4) := swap 0 1 * swap 2 3
private def doubleSwapTwo : Perm (Fin 4) := swap 0 2 * swap 1 3
private def ternaryCycle : Perm (Fin 4) := swap 0 1 * swap 1 2

private theorem doubleSwapOne_sign : Perm.sign doubleSwapOne = 1 := by decide +kernel
private theorem doubleSwapTwo_sign : Perm.sign doubleSwapTwo = 1 := by decide +kernel
private theorem ternaryCycle_sign : Perm.sign ternaryCycle = 1 := by decide +kernel

private theorem doubleSwapOne_pairing : quartetPairingOnFour doubleSwapOne = 1 := by decide +kernel
private theorem doubleSwapTwo_pairing : quartetPairingOnFour doubleSwapTwo = 1 := by decide +kernel

private theorem square_of_pairing_identity :
    ∀ g : Perm (Fin 4), quartetPairingOnFour g = 1 → g^2 = 1 := by
  decide +kernel

private theorem cube_pairing_of_even :
    ∀ g : Perm (Fin 4), Perm.sign g = 1 → quartetPairingOnFour (g^3) = 1 := by
  decide +kernel

private theorem pairing_of_centralizes_double_swaps :
    ∀ g : Perm (Fin 4), doubleSwapOne*g = g*doubleSwapOne →
      doubleSwapTwo*g = g*doubleSwapTwo → quartetPairingOnFour g = 1 := by
  decide +kernel

def threePairKleinBit (g : Perm (Fin 4)) : ZMod 2 :=
  if g 0 = 0 ∨ g 0 = 1 then 0 else 1

private theorem kleinBit_mul :
    ∀ g h : Perm (Fin 4), quartetPairingOnFour g = 1 → quartetPairingOnFour h = 1 →
      threePairKleinBit (g*h) = threePairKleinBit g + threePairKleinBit h := by
  decide +kernel

private theorem separates_three_cycle_at_zero :
    ∀ g : Perm (Fin 4), quartetPairingOnFour g = 1 → threePairKleinBit g = 0 →
      threePairKleinBit (ternaryCycle*g*ternaryCycle⁻¹) = 0 → g = 1 := by
  decide +kernel

private theorem excludes_three_cycle_at_one :
    ∀ g : Perm (Fin 4), quartetPairingOnFour g = 1 →
      threePairKleinBit g + 1 = 0 →
      threePairKleinBit (ternaryCycle*g*ternaryCycle⁻¹) + 1 = 0 →
      threePairKleinBit (ternaryCycle⁻¹*g*ternaryCycle) + 1 ≠ 0 := by
  decide +kernel

theorem threePairAlternatingCore_square (x : threePairAlternatingCore) : x^2 = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact square_of_pairing_identity x.val.1.val x.property
  · exact (show ∀ a : Multiplicative (ZMod 2), a^2 = 1 by decide +kernel) x.val.2

theorem threePairAlternatingCore_contains_cube (x : ThreePairAlternatingProduct) :
    x^3 ∈ threePairAlternatingCore :=
  cube_pairing_of_even x.1.val (Perm.mem_alternatingGroup.mp x.1.property)

theorem threePairAlternatingCore_centralizer_le :
    Subgroup.centralizer (threePairAlternatingCore : Set ThreePairAlternatingProduct) ≤
      threePairAlternatingCore := by
  let a : ThreePairAlternatingProduct :=
    (⟨doubleSwapOne, Perm.mem_alternatingGroup.mpr doubleSwapOne_sign⟩,1)
  let b : ThreePairAlternatingProduct :=
    (⟨doubleSwapTwo, Perm.mem_alternatingGroup.mpr doubleSwapTwo_sign⟩,1)
  intro g hg
  have ha := Subgroup.mem_centralizer_iff.mp hg a doubleSwapOne_pairing
  have hb := Subgroup.mem_centralizer_iff.mp hg b doubleSwapTwo_pairing
  exact pairing_of_centralizes_double_swaps g.1.val
    (congrArg (fun x : ThreePairAlternatingProduct => x.1.val) ha)
    (congrArg (fun x : ThreePairAlternatingProduct => x.1.val) hb)

def threePairAlternatingCharacter : threePairAlternatingCore →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (threePairKleinBit x.val.1.val + x.val.2.toAdd)
  map_one' := by decide +kernel
  map_mul' x y := congrArg Multiplicative.ofAdd (show
      threePairKleinBit (x.val.1.val*y.val.1.val) + (x.val.2.toAdd+y.val.2.toAdd) =
        (threePairKleinBit x.val.1.val+x.val.2.toAdd) + (threePairKleinBit y.val.1.val+y.val.2.toAdd) from by
    rw [kleinBit_mul x.val.1.val y.val.1.val x.property y.property]
    abel)

theorem threePairAlternatingCharacter_separates (x : threePairAlternatingCore)
    (hx : ∀ q : ThreePairAlternatingProduct,
      threePairAlternatingCharacter (MulAut.conjNormal q x) = 1) : x = 1 := by
  let t : ThreePairAlternatingProduct :=
    (⟨ternaryCycle,Perm.mem_alternatingGroup.mpr ternaryCycle_sign⟩,1)
  have h₀ := congrArg Multiplicative.toAdd (hx 1)
  have h₁ := congrArg Multiplicative.toAdd (hx t)
  have h₂ := congrArg Multiplicative.toAdd (hx t⁻¹)
  change threePairKleinBit (1*x.val.1.val*1⁻¹) +
    ((1:Multiplicative (ZMod 2))*x.val.2*1⁻¹).toAdd = 0 at h₀
  change threePairKleinBit (ternaryCycle*x.val.1.val*ternaryCycle⁻¹) +
    ((1:Multiplicative (ZMod 2))*x.val.2*1⁻¹).toAdd = 0 at h₁
  change threePairKleinBit (ternaryCycle⁻¹*x.val.1.val*(ternaryCycle⁻¹)⁻¹) +
    ((1:Multiplicative (ZMod 2))⁻¹*x.val.2*((1:Multiplicative (ZMod 2))⁻¹)⁻¹).toAdd = 0 at h₂
  simp only [inv_one,one_mul,mul_one,inv_inv] at h₀ h₁ h₂
  have hbit : x.val.2.toAdd = 0 ∨ x.val.2.toAdd = 1 := by
    obtain ⟨a,ha⟩ := (ZMod.finEquiv 2).surjective x.val.2.toAdd
    rw [← ha]
    fin_cases a <;> decide +kernel
  rcases hbit with hc | hc
  · have hK := separates_three_cycle_at_zero x.val.1.val x.property
      (by simpa only [hc,add_zero] using h₀) (by simpa only [hc,add_zero] using h₁)
    apply Subtype.ext
    apply Prod.ext (Subtype.ext hK)
    change x.val.2 = (1 : Multiplicative (ZMod 2))
    exact Multiplicative.toAdd.injective hc
  · rw [hc] at h₀ h₁ h₂
    exact (excludes_three_cycle_at_one x.val.1.val x.property h₀ h₁ h₂).elim

end Erdos1162
end M951

section M952
open scoped commutatorElement

namespace Erdos1162

theorem central_binary_product_quotient_cases {G Q : Type} [Group G] [Group Q] [Finite G]
    (π : G →* Q) (hπ : Function.Surjective π)
    (hminimal : ∀ M : Subgroup G, M.Normal → M ≠ ⊥ → π.ker ≤ M)
    (habsorb : π.ker ≤ ⁅(⊤ : Subgroup G), π.ker⁆)
    (N : Subgroup (G × Multiplicative (ZMod 2))) [N.Normal] :
    (∃ f : Q × Multiplicative (ZMod 2) →* ((G × Multiplicative (ZMod 2)) ⧸ N),
      Function.Surjective f) ∨
      Nonempty (((G × Multiplicative (ZMod 2)) ⧸ N) ≃* G) ∨
      Nonempty (((G × Multiplicative (ZMod 2)) ⧸ N) ≃* G × Multiplicative (ZMod 2)) := by
  classical
  let : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  let a := MonoidHom.fst G (Multiplicative (ZMod 2))
  let b := MonoidHom.snd G (Multiplicative (ZMod 2))
  let M := N.map a
  by_cases hM : M = ⊥
  · have hNC : N ≤ a.ker := by
      intro y hy
      have h : a y ∈ M := ⟨y,hy,rfl⟩
      rwa [hM,Subgroup.mem_bot] at h
    by_cases hN : N = ⊥
    · exact Or.inr (Or.inr ⟨(QuotientGroup.quotientMulEquivOfEq hN).trans
        QuotientGroup.quotientBot⟩)
    · let e : a.ker ≃ Multiplicative (ZMod 2) :=
        ⟨fun y => y.val.2,fun c => ⟨(1,c),rfl⟩,
          fun y => Subtype.ext (Prod.ext (MonoidHom.mem_ker.mp y.property).symm rfl),
          fun _ => rfl⟩
      have hc : Nat.card a.ker = 2 := (Nat.card_congr e).trans
        ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))
      have he : N = a.ker := Subgroup.eq_of_le_of_card_ge hNC (by
        rw [hc]
        exact Nat.succ_le_of_lt (N.one_lt_card_iff_ne_bot.mpr hN))
      exact Or.inr (Or.inl ⟨(QuotientGroup.quotientMulEquivOfEq he).trans
        (QuotientGroup.quotientKerEquivOfSurjective a Prod.fst_surjective)⟩)
  · left
    let X := (MonoidHom.inl G (Multiplicative (ZMod 2))).range
    have hXM : X.map a = ⊤ := by
      apply top_unique
      intro g _
      exact ⟨(g,1),⟨g,rfl⟩,rfl⟩
    have hXZ : X ≤ b.ker := by
      rintro _ ⟨g,rfl⟩
      rfl
    have hMap : π.ker ≤ (⁅X,N⁆ : Subgroup (G × Multiplicative (ZMod 2))).map a := by
      rw [Subgroup.map_commutator,hXM]
      exact habsorb.trans (Subgroup.commutator_mono le_rfl
        (hminimal M (Subgroup.Normal.map inferInstance a Prod.fst_surjective) hM))
    have hRight : ⁅X,N⁆ ≤ b.ker :=
      (Subgroup.commutator_mono hXZ le_rfl).trans (Subgroup.commutator_le_left b.ker N)
    let p := π.prodMap (MonoidHom.id (Multiplicative (ZMod 2)))
    have hp : Function.Surjective p := Function.Surjective.prodMap hπ Function.surjective_id
    have hker : p.ker ≤ N := by
      intro y hy
      have hyG : y.1 ∈ π.ker := congrArg Prod.fst (MonoidHom.mem_ker.mp hy)
      have hyC : y.2 = 1 := congrArg Prod.snd (MonoidHom.mem_ker.mp hy)
      obtain ⟨z,hz,he⟩ := hMap hyG
      have hzC : z.2 = 1 := hRight hz
      have hz' : z = y := Prod.ext he (hzC.trans hyC.symm)
      exact hz' ▸ Subgroup.commutator_le_right X N hz
    let q : ((G × Multiplicative (ZMod 2)) ⧸ p.ker) →* ((G × Multiplicative (ZMod 2)) ⧸ N) :=
      QuotientGroup.map p.ker N (MonoidHom.id _) hker
    have hq : Function.Surjective q :=
      QuotientGroup.map_surjective_of_surjective p.ker N (MonoidHom.id _)
        (QuotientGroup.mk'_surjective N) hker
    let e := QuotientGroup.quotientKerEquivOfSurjective p hp
    exact ⟨q.comp e.symm.toMonoidHom,hq.comp e.symm.surjective⟩

end Erdos1162
end M952

noncomputable section M955
open Equiv MulAction

namespace Erdos1162

private theorem natCard_threePairC2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

private def pairFlip : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

private theorem threePairC2_eq_one_or_flip :
    ∀ c : Multiplicative (ZMod 2), c = 1 ∨ c = pairFlip := by
  decide

private theorem fst_injective_or_eq_prod_top {K : Type*} [Group K]
    (H : Subgroup (K × Multiplicative (ZMod 2))) :
    Function.Injective ((MonoidHom.fst K (Multiplicative (ZMod 2))).comp H.subtype) ∨
      H = (H.map (MonoidHom.fst K (Multiplicative (ZMod 2)))).prod ⊤ := by
  by_cases hflip : ((1 : K), pairFlip) ∈ H
  · right
    have hvert : ∀ c : Multiplicative (ZMod 2), ((1 : K), c) ∈ H := by
      intro c
      rcases threePairC2_eq_one_or_flip c with rfl | rfl
      · exact H.one_mem
      · exact hflip
    ext ⟨k, c⟩
    constructor
    · intro hkc
      exact ⟨⟨(k, c), hkc, rfl⟩, Subgroup.mem_top c⟩
    · rintro ⟨⟨⟨k', c'⟩, hk', rfl⟩, -⟩
      simpa using H.mul_mem hk' (hvert (c'⁻¹ * c))
  · left
    intro a b hab
    have hfst : ((a * b⁻¹ : H) : K × Multiplicative (ZMod 2)).1 = 1 := by
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        MonoidHom.coe_fst] at hab
      simp [hab]
    rcases threePairC2_eq_one_or_flip ((a * b⁻¹ : H) : K × Multiplicative (ZMod 2)).2 with
      hsnd | hsnd
    · exact mul_inv_eq_one.mp (Subtype.ext (Prod.ext hfst hsnd))
    · refine absurd ?_ hflip
      have hmem := (a * b⁻¹).2
      rwa [show ((a * b⁻¹ : H) : K × Multiplicative (ZMod 2)) = (1, pairFlip) from
        Prod.ext hfst hsnd] at hmem

private theorem exists_fixed_of_pow_three : ∀ g : Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 →
    ∃ p, g p = p := by
  decide

private theorem fixed_eq_fixed_of_pow_three : ∀ g : Perm (Fin 4), g ^ 3 = 1 → g ≠ 1 →
    ∀ y z, g y = y → g z = z → y = z := by
  decide

private theorem card_ne_point_fin_four : ∀ p : Fin 4, Fintype.card {x : Fin 4 // x ≠ p} = 3 := by
  decide

private theorem exists_common_fixed_of_card_six (J : Subgroup (Perm (Fin 4)))
    (hJ : Nat.card J = 6) : ∃ p : Fin 4, ∀ h ∈ J, h p = p := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := J) 3 (by rw [hJ]; norm_num)
  have hg3 : (g : Perm (Fin 4)) ^ 3 = 1 := by
    rw [← Subgroup.coe_pow, ← hg, pow_orderOf_eq_one, Subgroup.coe_one]
  have hg1 : (g : Perm (Fin 4)) ≠ 1 := by
    intro h
    rw [show g = 1 from Subtype.ext h, orderOf_one] at hg
    norm_num at hg
  obtain ⟨p, hp⟩ := exists_fixed_of_pow_three _ hg3 hg1
  refine ⟨p, fun h hh => ?_⟩
  have hidx : (Subgroup.zpowers g).index = 2 := by
    have hmul := (Subgroup.zpowers g).card_mul_index
    rw [Nat.card_zpowers, hg, hJ] at hmul
    omega
  have hconj : (⟨h, hh⟩ : J)⁻¹ * g * ⟨h, hh⟩ ∈ Subgroup.zpowers g := by
    simpa using (Subgroup.normal_of_index_eq_two hidx).conj_mem g (Subgroup.mem_zpowers g)
      (⟨h, hh⟩ : J)⁻¹
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
  have hkp : ((g : Perm (Fin 4)) ^ k) p = p := Perm.zpow_apply_eq_self_of_apply_eq_self hp k
  rw [show (g : Perm (Fin 4)) ^ k = h⁻¹ * g * h by simpa using congrArg Subtype.val hk] at hkp
  have hgh : (g : Perm (Fin 4)) (h p) = h p := by
    simpa [Perm.mul_apply] using congrArg h hkp
  exact fixed_eq_fixed_of_pow_three _ hg3 hg1 _ _ hgh hp

private def restrictAway (J : Subgroup (Perm (Fin 4))) (p : Fin 4) (hp : ∀ h ∈ J, h p = p) :
    J →* Perm {x : Fin 4 // x ≠ p} where
  toFun h := (h : Perm (Fin 4)).subtypePerm fun x => by
    rw [not_iff_not]
    constructor
    · intro hx
      exact (h : Perm (Fin 4)).injective (hx.trans (hp h h.2).symm)
    · rintro rfl
      exact hp h h.2
  map_one' := by
    ext
    rfl
  map_mul' a b := by
    ext
    rfl

private theorem restrictAway_injective (J : Subgroup (Perm (Fin 4))) (p : Fin 4)
    (hp : ∀ h ∈ J, h p = p) : Function.Injective (restrictAway J p hp) := by
  intro a b hab
  refine Subtype.ext (Equiv.ext fun x => ?_)
  by_cases hx : x = p
  · subst hx
    rw [hp a a.2, hp b b.2]
  · simpa [restrictAway] using congrArg (fun σ => (σ ⟨x, hx⟩ : Fin 4)) hab

private theorem nonempty_mulEquiv_perm_three (J : Subgroup (Perm (Fin 4)))
    (hJ : Nat.card J = 6) : Nonempty (J ≃* Perm (Fin 3)) := by
  obtain ⟨p, hp⟩ := exists_common_fixed_of_card_six J hJ
  have hcard := card_ne_point_fin_four p
  have hbij : Function.Bijective (restrictAway J p hp) := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨restrictAway_injective J p hp, ?_⟩
    rw [hJ, Nat.card_perm, Nat.card_eq_fintype_card, hcard]
    rfl
  exact ⟨(MulEquiv.ofBijective _ hbij).trans (Fintype.equivFinOfCardEq hcard).permCongrHom⟩

def ThreePairSixClassification (V : Subgroup (Perm (Fin 6))) : Prop :=
  IsCyclic V ∨ (∃ ι : V →* Perm (Fin 4), Function.Injective ι) ∨
    Nonempty (V ≃* Perm (Fin 3) × Multiplicative (ZMod 2)) ∨
    Nonempty (V ≃* alternatingGroup (Fin 4) × Multiplicative (ZMod 2)) ∨
    Nonempty (V ≃* Perm (Fin 4) × Multiplicative (ZMod 2))

theorem threePairSixClassification_of_card_fibre_eq_two {U : Subgroup (Perm (Fin 6))}
    [IsPretransitive U (Fin 6)] {x₀ : Fin 6} {B : Set (Fin 6)} (blk : IsMinimalBlock U x₀ B)
    (hpair : Nat.card B = 2) : ThreePairSixClassification U := by
  obtain ⟨ι, hι⟩ := blk.exists_injective_permFourProd (Nat.card_fin 6) hpair
  have hthree : 3 ∣ Nat.card U := by
    have hdvd := (stabilizer U x₀).index_dvd_card
    rw [MulAction.index_stabilizer_of_transitive U x₀, Nat.card_fin] at hdvd
    exact (show 3 ∣ 6 by norm_num).trans hdvd
  let eU : U ≃* ι.range := MonoidHom.ofInjective hι
  rcases fst_injective_or_eq_prod_top ι.range with hinj | hprod
  · exact Or.inr (Or.inl ⟨((MonoidHom.fst _ _).comp ι.range.subtype).comp eU.toMonoidHom,
      hinj.comp eU.injective⟩)
  set J := ι.range.map (MonoidHom.fst (Perm (Fin 4)) (Multiplicative (ZMod 2)))
  let eJ : U ≃* J × Multiplicative (ZMod 2) := eU.trans ((MulEquiv.subgroupCongr hprod).trans
    ((Subgroup.prodEquiv J ⊤).trans (MulEquiv.prodCongr (MulEquiv.refl J) Subgroup.topEquiv)))
  have hcardU : Nat.card U = Nat.card J * 2 := by
    rw [Nat.card_congr eJ.toEquiv, Nat.card_prod, natCard_threePairC2]
  have hJ3 : 3 ∣ Nat.card J := by
    rw [hcardU] at hthree
    exact (Nat.Coprime.dvd_mul_right (by norm_num)).mp hthree
  have hJ24 : Nat.card J ∣ 24 := by
    have := J.card_subgroup_dvd_card
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hcases : Nat.card J = 3 ∨ Nat.card J = 6 ∨ Nat.card J = 12 ∨ Nat.card J = 24 := by
    have hle := Nat.le_of_dvd (by norm_num) hJ24
    generalize Nat.card J = n at hJ3 hJ24 hle ⊢
    interval_cases n <;> omega
  rcases hcases with h | h | h | h
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine Or.inl (eJ.isCyclic.mpr (Group.isCyclic_prod_iff.mpr ⟨isCyclic_of_prime_card h,
      isCyclic_of_prime_card natCard_threePairC2, ?_⟩))
    rw [h, natCard_threePairC2]
    norm_num
  · obtain ⟨e⟩ := nonempty_mulEquiv_perm_three J h
    exact Or.inr (Or.inr (Or.inl ⟨eJ.trans (MulEquiv.prodCongr e (MulEquiv.refl _))⟩))
  · have hidx : J.index = 2 := by
      have := J.card_mul_index
      rw [h, Nat.card_perm, Nat.card_fin] at this
      norm_num at this
      omega
    have hA := Perm.eq_alternatingGroup_of_index_eq_two hidx
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨eJ.trans (MulEquiv.prodCongr (MulEquiv.subgroupCongr hA) (MulEquiv.refl _))⟩)))
  · have htop : J = ⊤ :=
      Subgroup.eq_top_of_card_eq J (by rw [h, Nat.card_perm, Nat.card_fin]; rfl)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨eJ.trans (MulEquiv.prodCongr
      ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv) (MulEquiv.refl _))⟩)))

end Erdos1162
end M955

section M963
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

open WreathProduct

abbrev TwoTripleWreath := WreathProduct (Perm (Fin 3)) (Perm (Fin 2)) (Fin 2)

abbrev TwoTripleSignedWreath := WreathProduct ℤˣ (Perm (Fin 2)) (Fin 2)

structure TwoTripleWreathChart (U : Subgroup (Perm (Fin 6))) where
  ρ : U →* TwoTripleWreath
  injective : Function.Injective ρ
  swap_realized : ∃ g : U, (ρ g).right = Equiv.swap 0 1
  points : Fin 6 ≃ Fin 3 × Fin 2
  equivariant : ∀ g : U, ∀ x : Fin 6, points (g • x) = ρ g • points x

def twoTripleSubgroupWreathInclusion (R : Subgroup (Perm (Fin 3)))
    (Q : Subgroup (Perm (Fin 2))) :
    WreathProduct R Q (Fin 2) →* TwoTripleWreath where
  toFun w := ⟨fun i => (w.left i).val,w.right.val⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem twoTripleSubgroupWreathInclusion_injective
    (R : Subgroup (Perm (Fin 3))) (Q : Subgroup (Perm (Fin 2))) :
    Function.Injective (twoTripleSubgroupWreathInclusion R Q) := by
  intro a b h
  apply SemidirectProduct.ext
  · funext i
    exact Subtype.ext (congrArg (fun w : TwoTripleWreath => w.left i) h)
  · exact Subtype.ext (congrArg (fun w : TwoTripleWreath => w.right) h)

theorem twoTripleTop_eq_one_or_swap :
    ∀ p : Perm (Fin 2), p = 1 ∨ p = Equiv.swap 0 1 := by decide

noncomputable def IsMinimalBlock.twoTripleWreathChart
    {U : Subgroup (Perm (Fin 6))} [IsPretransitive U (Fin 6)]
    {x : Fin 6} {B : Set (Fin 6)} (hB : IsMinimalBlock U x B)
    (hf : Nat.card B = 3) (ht : Nat.card (blockSystem U B) = 2) :
    TwoTripleWreathChart U := by
  let S := hB.canonicalLabelling
  let t : Transversal U S.baseLabel := Classical.arbitrary _
  let eF := Finite.equivFinOfCardEq hf
  let eI := Finite.equivFinOfCardEq ht
  let eD := numberedGroupEquiv (inducedGroup (stabilizer U B) B) eF
  let eQ := numberedGroupEquiv (inducedGroup U (blockSystem U B)) eI
  have hF (d : inducedGroup (stabilizer U B) B) (y : B) : eF (d • y) = eD d • eF y :=
    (toNumberedGroup_smul d y).symm
  have hQ (q : inducedGroup U (blockSystem U B)) (i : blockSystem U B) :
      eI (q • i) = eQ q • eI i :=
    (toNumberedGroup_smul q i).symm
  let b := S.imprimitiveEmbedding t
  let r := WreathProduct.relabelEquiv eD eQ eI hQ
  let ι := twoTripleSubgroupWreathInclusion
    (numberedGroup (inducedGroup (stabilizer U B) B) eF)
    (numberedGroup (inducedGroup U (blockSystem U B)) eI)
  let ρ := ι.comp (r.toMonoidHom.comp b)
  let e := S.pointEquiv t
  refine ⟨ρ,(twoTripleSubgroupWreathInclusion_injective _ _).comp
      (r.injective.comp (S.imprimitiveEmbedding_injective t)),
    ?_,e.symm.trans (Equiv.prodCongr eF eI),?_⟩
  · obtain ⟨g,hg⟩ := exists_smul_eq U (eI.symm 0) (eI.symm 1)
    have hmove : (ρ g).right 0 = 1 := by
      have h := hQ (toInducedGroup U (blockSystem U B) g) (eI.symm 0)
      rw [eI.apply_symm_apply] at h
      change eI (g • eI.symm 0) = (ρ g).right 0 at h
      rw [hg,eI.apply_symm_apply] at h
      exact h.symm
    refine ⟨g,(twoTripleTop_eq_one_or_swap _).resolve_left ?_⟩
    intro he
    rw [he] at hmove
    exact (by decide : (0 : Fin 2) ≠ 1) hmove
  · intro g y
    have h : e.symm (g • y) = b g • e.symm y := by
      apply e.injective
      rw [e.apply_symm_apply, S.pointEquiv_imprimitiveEmbedding_smul,e.apply_symm_apply]
    change Equiv.prodCongr eF eI (e.symm (g • y)) =
      ι (r (b g)) • Equiv.prodCongr eF eI (e.symm y)
    rw [h]
    exact WreathProduct.prodCongr_smul_relabelEquiv eD eQ eI hQ eF hF _ _

namespace TwoTripleWreathChart

variable {U : Subgroup (Perm (Fin 6))} (B : TwoTripleWreathChart U)

def signed : U →* TwoTripleSignedWreath :=
  (WreathProduct.map Equiv.Perm.sign).comp B.ρ

abbrev rotations : Subgroup U := B.signed.ker

instance : B.rotations.Normal := MonoidHom.normal_ker _

def rotationCoordinates : B.rotations →* (Fin 2 → (Equiv.Perm.sign (α := Fin 3)).ker) :=
  MonoidHom.pi (WreathProduct.kernelCoordinate B.ρ Equiv.Perm.sign)

theorem rotationCoordinates_injective : Function.Injective B.rotationCoordinates :=
  WreathProduct.pi_kernelCoordinate_injective B.injective Equiv.Perm.sign

theorem rotations_top_eq_one (a : B.rotations) : (B.ρ a.val).right = 1 :=
  (WreathProduct.mem_ker_map_comp.mp a.property).1

private theorem card_ternary_sign_kernel :
    Nat.card (Equiv.Perm.sign (α := Fin 3)).ker = 3 := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (Equiv.Perm.sign_surjective (Fin 3))
  rw [Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_perm,Nat.card_fin] at h
  change Nat.card (Equiv.Perm.sign (α := Fin 3)).ker * 2 = 6 at h
  omega

theorem card_twoTripleSignedWreath : Nat.card TwoTripleSignedWreath = 8 := by
  let e : TwoTripleSignedWreath ≃ ((Fin 2 → ℤˣ) × Perm (Fin 2)) :=
    ⟨fun w => (w.left,w.right),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_perm,Nat.card_fin,
    Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int]
  decide

noncomputable def twoTripleSignedPermutation : TwoTripleSignedWreath →* Perm (Fin 4) :=
  let e : ℤˣ × Fin 2 ≃ Fin 4 := Finite.equivFinOfCardEq
    (by rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_fin])
  e.permCongrHom.toMonoidHom.comp
    (WreathProduct.toPerm ℤˣ (Perm (Fin 2)) (Fin 2) ℤˣ)

theorem twoTripleSignedPermutation_injective : Function.Injective twoTripleSignedPermutation :=
  (Finite.equivFinOfCardEq
    (by rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ℤˣ),Fintype.card_units_int,Nat.card_fin] :
      Nat.card (ℤˣ × Fin 2) = 4)).permCongrHom.injective.comp
    WreathProduct.toPerm_injective

theorem signed_range_card_le_eight : Nat.card B.signed.range ≤ 8 := by
  rw [← card_twoTripleSignedWreath]
  exact B.signed.range.card_le_card_group

noncomputable def signedRangePermutation : B.signed.range →* Perm (Fin 4) :=
  twoTripleSignedPermutation.comp B.signed.range.subtype

theorem signedRangePermutation_injective : Function.Injective B.signedRangePermutation :=
  twoTripleSignedPermutation_injective.comp Subtype.val_injective

theorem rotations_card [IsPretransitive U (Fin 6)] :
    Nat.card B.rotations = 3 ∨ Nat.card B.rotations = 9 := by
  let C := B.rotationCoordinates
  have hc := C.range.card_subgroup_dvd_card
  rw [← Nat.card_congr (MonoidHom.ofInjective B.rotationCoordinates_injective).toEquiv,
    Nat.card_fun,Nat.card_fin,card_ternary_sign_kernel] at hc
  have hR := B.signed.range.card_subgroup_dvd_card
  rw [card_twoTripleSignedWreath] at hR
  have hU := (MulAction.stabilizer U (0 : Fin 6)).index_dvd_card
  rw [MulAction.index_stabilizer_of_transitive,Nat.card_fin,← Subgroup.card_ker_mul_card_range B.signed] at hU
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hc
  interval_cases j
  · simp only [pow_zero] at he
    rw [he,one_mul] at hU
    exact ((by decide : ¬ 6 ∣ 8) (hU.trans hR)).elim
  · left
    exact he
  · right
    exact he

theorem rotations_exp_three (a : B.rotations) : a ^ 3 = 1 := by
  apply B.rotationCoordinates_injective
  rw [map_pow,map_one]
  funext i
  change B.rotationCoordinates a i ^ 3 = 1
  simpa only [card_ternary_sign_kernel] using (pow_card_eq_one' (x := B.rotationCoordinates a i))

theorem twoTripleSignedWreath_pow_four (q : TwoTripleSignedWreath) : q ^ 4 = 1 := by
  have hright : (q*q).right = 1 := by
    rw [SemidirectProduct.mul_right]
    have h := pow_card_eq_one' (x := q.right)
    rw [Nat.card_perm,Nat.card_fin,show (2 : ℕ).factorial = 2 by decide,pow_two] at h
    exact h
  have hsq : (q*q)*(q*q) = 1 := by
    apply SemidirectProduct.ext
    · funext i
      rw [WreathProduct.mul_left_apply,hright,inv_one,one_smul,WreathProduct.one_left_apply]
      have h := pow_card_eq_one' (x := (q*q).left i)
      rw [Nat.card_eq_fintype_card,Fintype.card_units_int,pow_two] at h
      exact h
    · rw [SemidirectProduct.mul_right,hright,mul_one,SemidirectProduct.one_right]
  simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,pow_two] using hsq

theorem fourth_power_mem_rotations (g : U) : g ^ 4 ∈ B.rotations := by
  rw [MonoidHom.mem_ker,map_pow]
  exact twoTripleSignedWreath_pow_four _

theorem signed_range_pow_four (q : B.signed.range) : q ^ 4 = 1 :=
  Subtype.ext (twoTripleSignedWreath_pow_four q.val)

theorem rotations_mul_comm (a b : B.rotations) : a*b=b*a := by
  let : IsCyclic (Equiv.Perm.sign (α := Fin 3)).ker := isCyclic_of_prime_card card_ternary_sign_kernel
  apply B.rotationCoordinates_injective
  rw [map_mul,map_mul]
  funext i
  exact mul_comm' _ _

theorem rotationCoordinates_surjective (h9 : Nat.card B.rotations = 9) :
    Function.Surjective B.rotationCoordinates := by
  classical
  let : Fintype B.rotations := Fintype.ofFinite _
  let : Fintype (Equiv.Perm.sign (α := Fin 3)).ker := Fintype.ofFinite _
  exact ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨B.rotationCoordinates_injective,by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_fun,Nat.card_fin,card_ternary_sign_kernel,h9]; decide⟩).2

theorem rotationCoordinates_conj_val (g : U) (a : B.rotations) (i : Fin 2) :
    (B.rotationCoordinates (MulAut.conjNormal g a) i).val =
      (B.ρ g).left i * (B.rotationCoordinates a ((B.ρ g).right⁻¹ • i)).val *
        ((B.ρ g).left i)⁻¹ := by
  change (B.ρ (g * a.val * g⁻¹)).left i = _
  simp only [map_mul,map_inv,WreathProduct.mul_left_apply,WreathProduct.inv_left_apply,
    SemidirectProduct.mul_right,rotations_top_eq_one,mul_one,smul_inv_smul]
  rfl

private theorem sign_of_commuting_rotation (p q : Perm (Fin 3))
    (h : q ≠ 1 ∧ Equiv.Perm.sign q = 1 ∧ p*q=q*p) : Equiv.Perm.sign p = 1 :=
  (show ∀ a : Perm (Fin 3) × Perm (Fin 3),
    a.2 ≠ 1 ∧ Equiv.Perm.sign a.2 = 1 ∧ a.1*a.2=a.2*a.1 → Equiv.Perm.sign a.1 = 1 from by decide)
    (p,q) h

theorem centralizer_rotations_le (h9 : Nat.card B.rotations = 9) :
    Subgroup.centralizer (B.rotations : Set U) ≤ B.rotations := by
  classical
  let : Nontrivial (Equiv.Perm.sign (α := Fin 3)).ker :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card_ternary_sign_kernel]; decide)
  intro g hg
  have hconj (a : B.rotations) : MulAut.conjNormal g a = a := by
    apply Subtype.ext
    change g * a.val * g⁻¹ = a.val
    rw [← Subgroup.mem_centralizer_iff.mp hg a.val a.property, mul_assoc, mul_inv_cancel, mul_one]
  have hright : (B.ρ g).right = 1 := by
    rcases twoTripleTop_eq_one_or_swap (B.ρ g).right with h | hs
    · exact h
    · obtain ⟨z,hz⟩ := exists_ne (1 : (Equiv.Perm.sign (α := Fin 3)).ker)
      let v : Fin 2 → (Equiv.Perm.sign (α := Fin 3)).ker := fun i => if i = 0 then 1 else z
      obtain ⟨a,ha⟩ := B.rotationCoordinates_surjective h9 v
      have h := B.rotationCoordinates_conj_val g a 0
      rw [hconj a,ha,hs] at h
      have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ • (0 : Fin 2) = 1 := by decide
      rw [hswap] at h
      have hzero : v 0 = 1 := by simp [v]
      have hone : v 1 = z := by simp [v]
      rw [hzero,hone] at h
      have hz1 : z.val = 1 := by
        have he := congrArg (fun x => ((B.ρ g).left 0)⁻¹ * x * (B.ρ g).left 0) h.symm
        simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using he
      exact (hz (Subtype.ext hz1)).elim
  apply WreathProduct.mem_ker_map_comp.mpr
  refine ⟨hright,fun i => ?_⟩
  obtain ⟨z,hz⟩ := exists_ne (1 : (Equiv.Perm.sign (α := Fin 3)).ker)
  obtain ⟨a,ha⟩ := B.rotationCoordinates_surjective h9 (fun _ => z)
  have h := B.rotationCoordinates_conj_val g a i
  rw [hconj a,ha,hright] at h
  change z.val = (B.ρ g).left i * z.val * ((B.ρ g).left i)⁻¹ at h
  have hc : (B.ρ g).left i * z.val = z.val * (B.ρ g).left i := by
    have he := congrArg (fun x => x * (B.ρ g).left i) h.symm
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using he
  exact sign_of_commuting_rotation _ _ ⟨fun he => hz (Subtype.ext he),z.property,hc⟩

theorem exists_separating_rotation_character :
    ∃ χ : B.rotations →* Multiplicative (ZMod 3),
      ∀ a : B.rotations, (∀ g : U, χ (MulAut.conjNormal g a) = 1) → a = 1 := by
  let K := (Equiv.Perm.sign (α := Fin 3)).ker
  have hC : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : K ≃* Multiplicative (ZMod 3) := mulEquivOfPrimeCardEq card_ternary_sign_kernel hC
  let χ := e.toMonoidHom.comp (WreathProduct.kernelCoordinate B.ρ Equiv.Perm.sign 0)
  refine ⟨χ,fun a ha => B.rotationCoordinates_injective ?_⟩
  rw [map_one]
  funext i
  fin_cases i
  · change B.rotationCoordinates a 0 = 1
    have hc := ha (1 : U)
    have hinv : MulAut.conjNormal (1 : U) a = a := by rw [map_one,MulAut.one_apply]
    rw [hinv] at hc
    exact e.injective (hc.trans e.map_one.symm)
  · change B.rotationCoordinates a 1 = 1
    obtain ⟨g,hg⟩ := B.swap_realized
    have h := B.rotationCoordinates_conj_val g a 0
    rw [hg] at h
    have hswap : (Equiv.swap (0 : Fin 2) 1)⁻¹ • (0 : Fin 2) = 1 := by decide
    rw [hswap] at h
    have hk : B.rotationCoordinates (MulAut.conjNormal g a) 0 = 1 := by
      apply e.injective
      rw [map_one]
      exact ha g
    rw [hk,Subgroup.coe_one] at h
    have hp := congrArg (fun x => ((B.ρ g).left 0)⁻¹ * x * (B.ρ g).left 0) h.symm
    apply Subtype.ext
    simpa only [Subgroup.coe_one,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using hp

end TwoTripleWreathChart
end Erdos1162
end M963

section M990
open Equiv MulAction
open scoped IsMulCommutative

namespace Erdos1162

open WreathProduct

theorem primitive_commutative_normal_is_minimal {G X : Type} [Group G] [MulAction G X]
    [FaithfulSMul G X] (hG : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] :
    ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  intro M hM hMN
  by_cases h : M = ⊥
  · exact Or.inl h
  let : IsMulCommutative M := isMulCommutative_iff.mpr (fun a b => by
    apply Subtype.ext
    exact congrArg (fun z : N => z.val) (mul_comm' (⟨a.val,hMN a.property⟩ : N) ⟨b.val,hMN b.property⟩))
  have hN : N ≠ ⊥ := fun he => h (le_bot_iff.mp (he ▸ hMN))
  right
  apply le_antisymm hMN
  intro n hn
  obtain ⟨m,hm⟩ := (primitive_commutative_normal_eval_equiv hG x M h).surjective (n • x)
  have he : (⟨m.val,hMN m.property⟩ : N) = ⟨n,hn⟩ :=
    (primitive_commutative_normal_eval_equiv hG x N hN).injective hm
  have hmval : m.val = n := congrArg Subtype.val he
  exact hmval ▸ m.property

theorem primitive_commutative_normal_pow_eq_one_of_prime_power {G X : Type}
    [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X] (hG : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    {p d : ℕ} (hp : p.Prime) (hcard : Nat.card X = p^d) : ∀ a : N, a^p = 1 := by
  obtain ⟨q,hq,hqdvd,hqpow⟩ := exists_prime_forall_pow_eq_one_of_minimal N hN
    (primitive_commutative_normal_is_minimal hG x N)
  rw [Nat.card_congr (primitive_commutative_normal_eval_equiv hG x N hN),hcard] at hqdvd
  have he := Nat.prime_dvd_prime_iff_eq hq hp |>.mp (hq.dvd_of_dvd_pow hqdvd)
  rw [he] at hqpow
  exact fun a => Subtype.ext (by simpa using hqpow a a.2)

def elementaryNormalQuotientRepresentation {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} (hpow : ∀ a : N, a^p = 1) :
    letI := zmodModule hpow
    Representation (ZMod p) (G ⧸ N) (Additive N) := by
  letI := zmodModule hpow
  apply QuotientGroup.lift N (conjRepresentation N p)
  intro a ha
  exact MonoidHom.mem_ker.mpr (conjRepresentation_eq_one_of_mem N p ha)

theorem elementaryNormalQuotientRepresentation_chart {G : Type} [Group G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] {p : ℕ} (hpow : ∀ a : N, a^p = 1) :
    letI := zmodModule hpow
    let E : (QuotientGroup.mk' N).ker ≃* N := MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)
    ∀ a k, Additive.ofMul (E (MulAut.conjNormal a k)) =
      elementaryNormalQuotientRepresentation N hpow (QuotientGroup.mk' N a) (Additive.ofMul (E k)) := by
  dsimp only
  intro a k
  rfl

theorem primitive_affine_inverse_pair_compression {G X : Type} [Group G] [Finite G]
    [MulAction G X] [FaithfulSMul G X] (hG : IsPreprimitive G X) (x : X)
    (N : Subgroup G) [N.Normal] [IsMulCommutative N] (hN : N ≠ ⊥)
    (hodd : Odd (Nat.card X)) :
    ∃ f : (G ⧸ N) →* Perm (Fin ((Nat.card X-1)/2)), Nat.card f.ker ≤ 2 := by
  let c := MulAut.conjNormal (H := N)
  have hker : c.ker = N := by
    apply Eq.trans _ (primitive_commutative_normal_centralizer_eq hG x N hN)
    ext g
    constructor
    · intro hg
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      have h := congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (⟨a,ha⟩ : N))
      change g*a*g⁻¹ = a at h
      have hh := congrArg (fun z : G => z*g) h
      simpa [mul_assoc] using hh.symm
    · intro hg
      apply MonoidHom.mem_ker.mpr
      apply MulEquiv.ext
      intro a
      apply Subtype.ext
      change g*a.val*g⁻¹ = a.val
      rw [← Subgroup.mem_centralizer_iff.mp hg a.val a.property,mul_assoc,mul_inv_cancel,mul_one]
  let e := QuotientGroup.lift N c hker.ge
  have he : Function.Injective e := (QuotientGroup.injective_lift_iff N c hker.ge).mpr hker.symm
  have hcard := Nat.card_congr (primitive_commutative_normal_eval_equiv hG x N hN)
  have h := InversePairComparison.exists_comparison e he (hcard.symm ▸ hodd)
  rwa [hcard] at h

theorem wreath_quotient_top_pretransitive {A D Q I L : Type} [Group A] [Group D]
    [Group Q] [MulAction Q I] [Group L] (ρ : A →* WreathProduct D Q I)
    (φ : D →* L) (hTop : ∀ i j : I, ∃ a : A, (ρ a).right • i = j) :
    ∀ i j : I, ∃ a : A ⧸ ((WreathProduct.map φ).comp ρ).ker,
      (QuotientGroup.kerLift ((WreathProduct.map φ).comp ρ) a).right • i = j := by
  intro i j
  obtain ⟨a,ha⟩ := hTop i j
  refine ⟨QuotientGroup.mk' _ a,?_⟩
  change (((WreathProduct.map φ).comp ρ) a).right • i = j
  exact ha

theorem wreath_faithful_comparator {A D Q I : Type} [Group A] [Group D] [Group Q]
    [Fintype I] [Nonempty I] [MulAction Q I] [FaithfulSMul Q I] {v : ℕ} [NeZero v]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ)
    (u : D →* Perm (Fin v)) (hu : Function.Injective u) :
    ∃ g : A →* Perm (Fin (v*Fintype.card I)), Function.Injective g := by
  let u' := (WreathProduct.map (Q := Q) (I := I) u).comp ρ
  have hu' : Function.Injective u' := by
    intro a b hab
    apply hρ
    apply SemidirectProduct.ext
    · funext i
      exact hu (congrArg (fun z => z.left i) hab)
    · exact congrArg (fun z => z.right) hab
  exact ⟨(toPermOfNumbering (Perm (Fin v)) Q v (Fintype.equivFin I)).comp u',
    (toPermOfNumbering_injective (B := Perm (Fin v)) (Q := Q) (Nat.pos_of_neZero v)
      (Fintype.equivFin I)).comp hu'⟩

end Erdos1162
end M990

section M20
open Equiv MulAction

namespace Erdos1162

noncomputable def semisimpleCoverWeight {K : Type} [Group K]
    (Q : Type) [Group Q] [Finite Q] (D : DirectPowerDecomposition K) (b : ℕ) : ℕ :=
  (Nat.card {N : Subgroup K // N.Normal} *
    (1 + Nat.card (MulAut D.T))^D.n *
    Nat.card K ^ Group.rank Q) * (b+1)^(2*D.n)

theorem orbitQuotientMap_le_semisimple_cover {b v : ℕ} {U : Type}
    [Group U] [Finite U] (J : Subgroup (Perm (Fin b)))
    (M : Subgroup U) [M.Normal] (D : DirectPowerDecomposition M)
    (C : Subgroup (Perm (Fin v))) (p : C →* U ⧸ M) (hp : Function.Surjective p) :
    Nat.card (OrbitQuotientMap J U) ≤
      semisimpleCoverWeight (U ⧸ M) D b * Nat.card (OrbitQuotientMap J C) := by
  let Q := U ⧸ M
  let q := QuotientGroup.mk' M
  let A := Nat.card (MulAut D.T)
  have hker : q.ker = M := QuotientGroup.ker_mk' M
  let e := (MulEquiv.subgroupCongr hker).trans D.equiv
  have h := card_orbitQuotientMap_le_of_ker_mulEquiv_pi J (π := q) (QuotientGroup.mk'_surjective M)
    e (A := A) (fun _ => le_rfl)
  have hnormal : Nat.card {N : Subgroup q.ker // N.Normal} =
      Nat.card {N : Subgroup M // N.Normal} :=
    congrArg (fun K : Subgroup U => Nat.card {N : Subgroup K // N.Normal}) hker
  have hq : Nat.card (OrbitQuotientMap J U) ≤
      (Nat.card {N : Subgroup M // N.Normal} * (1+b*(b+1)*A)^D.n *
        Nat.card M ^ Group.rank Q) * Nat.card (OrbitQuotientMap J Q) := by
    simpa only [hnormal,hker,Nat.card_fin] using h
  have hbase : 1+b*(b+1)*A ≤ (1+A)*(b+1)^2 := by
    have hR : b*(b+1) ≤ (b+1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right (b+1) (Nat.le_succ b)
    have hOne : 1 ≤ (b+1)^2 := Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos b))
    calc
      _ ≤ (b+1)^2 + (b+1)^2*A :=
        Nat.add_le_add hOne (Nat.mul_le_mul_right A hR)
      _ = _ := by ring
  have hweight : Nat.card {N : Subgroup M // N.Normal} *
      (1+b*(b+1)*A)^D.n * Nat.card M ^ Group.rank Q ≤
      semisimpleCoverWeight Q D b := by
    calc
      _ ≤ Nat.card {N : Subgroup M // N.Normal} * ((1+A)*(b+1)^2)^D.n *
          Nat.card M ^ Group.rank Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _))
      _ = _ := by
        dsimp only [semisimpleCoverWeight,A]
        rw [mul_pow,← pow_mul]
        ring
  exact (hq.trans (Nat.mul_le_mul_right _ hweight)).trans
    (Nat.mul_le_mul_left _ (orbitQuotientMap_card_le_of_surjective J p hp))

theorem primitive_nonabelian_normal_isPretransitive
    {w : ℕ} (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (M : Subgroup U) [M.Normal] (hnc : ¬ IsMulCommutative M) : IsPretransitive M (Fin w) := by
  let : IsPreprimitive U (Fin w) := hU
  have hfixed : fixedPoints M (Fin w) ≠ Set.univ := by
    intro h
    have hone (m : M) : m = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.ext
      intro x
      have hx : x ∈ fixedPoints M (Fin w) := by rw [h]; exact Set.mem_univ _
      exact (mem_fixedPoints.mp hx) m
    exact hnc ⟨⟨fun x y => by rw [hone x,one_mul,mul_one]⟩⟩
  exact IsQuasiPreprimitive.isPretransitive_of_normal hfixed

theorem primitive_nonabelian_minimal_normal_cover
    {w : ℕ} (hw : 0 < w) (U : Subgroup (Perm (Fin w))) (hU : IsPreprimitive U (Fin w))
    (M : Subgroup U) [M.Normal]
    (hmin : ∀ K : Subgroup U, K.Normal → K ≤ M → K = ⊥ ∨ K = M)
    (hnc : ¬ IsMulCommutative M) :
    ∃ (D : DirectPowerDecomposition M)
      (C : Subgroup (Perm (Fin (w-1)))) (p : C →* U ⧸ M), Function.Surjective p ∧
        ∀ (b : ℕ) (J : Subgroup (Perm (Fin b))),
          Nat.card (OrbitQuotientMap J U) ≤
            semisimpleCoverWeight (U ⧸ M) D b * Nat.card (OrbitQuotientMap J C) := by
  let : IsPretransitive M (Fin w) := primitive_nonabelian_normal_isPretransitive U hU M hnc
  let x : Fin w := ⟨0,hw⟩
  have hmatch (g : U) : ∃ m : M, ∀ y ∈ ({x} : Set (Fin w)), m • y = g • y := by
    obtain ⟨m,hm⟩ := MulAction.exists_smul_eq M x (g • x)
    refine ⟨m,?_⟩
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hm
  have hcover := quotient_has_fixing_comparator U M ({x} : Set (Fin w)) hmatch
  rw [Set.ncard_singleton] at hcover
  obtain ⟨C,p,hp⟩ := hcover
  obtain ⟨D⟩ := nonempty_directPowerDecomposition_of_minimal M hnc hmin
  exact ⟨D,C,p,hp,fun _ J => orbitQuotientMap_le_semisimple_cover J M D C p hp⟩

end Erdos1162
end M20

section M38
open Filter Equiv
open scoped Topology

namespace Erdos1162

theorem subgroupCountBenchmark_pos (n : ℕ) : 0 < subgroupCountBenchmark n := by
  rw [← card_configuration_eq_benchmark]
  exact_mod_cast Nat.card_pos

theorem eventually_shifted_pow_le_mul_two_rpow (s p : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b : ℕ in atTop, ((b+s:ℕ):ℝ)^p ≤ ((s+1:ℕ):ℝ)^p*(2:ℝ)^(c*b/2) := by
  let a : ℝ := Real.log 2 * (c/2)
  let K : ℝ := ((s+1:ℕ):ℝ)^p
  have ha : 0 < a := mul_pos (Real.log_pos (by norm_num)) (by positivity)
  have ht : Tendsto (fun b : ℕ => ((b+s:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat s)
  have hK : 0 < K*Real.exp (-(a*s)) := by dsimp only [K]; positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop p ha).bound hK
  filter_upwards [ht.eventually h] with b hb
  change ‖((b+s:ℕ):ℝ)^p‖ ≤ K*Real.exp (-(a*s))*‖Real.exp (a*((b+s:ℕ):ℝ))‖ at hb
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hb
  have harg : -(a*s)+a*((b+s:ℕ):ℝ) = Real.log 2 * (c*b/2) := by
    push_cast
    dsimp only [a]
    ring
  rwa [mul_assoc,← Real.exp_add,harg,← Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))] at hb

theorem strict_width_quadratic_expense (w d : ℕ) (D a ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*D*((b+1:ℕ):ℝ)^d*(2:ℝ)^(a*b) ≤
        (2:ℝ)^(ε*(b:ℝ)^2) := by
  let s := w+1
  let p := w+d
  let K : ℝ := ((s+1:ℕ):ℝ)^p
  have hpoly := eventually_shifted_pow_le_mul_two_rpow s p (c := 2) (by norm_num)
  filter_upwards [hpoly,eventually_ge_atTop ⌈D*K⌉₊,eventually_ge_atTop ⌈(a+2)/ε⌉₊]
    with b hp hb hq
  have hD' : D*K ≤ (2:ℝ)^(b:ℝ) := calc
    _ ≤ ((⌈D*K⌉₊:ℕ):ℝ) := Nat.le_ceil _
    _ ≤ (b:ℝ) := by exact_mod_cast hb
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast (b.lt_two_pow_self).le
  have hw : ((b+w).descFactorial w:ℝ) ≤ ((b+s:ℕ):ℝ)^w := by
    exact_mod_cast (Nat.descFactorial_le_pow (b+w) w).trans
      (Nat.pow_le_pow_left (by dsimp [s]; omega) w)
  have hd : ((b+1:ℕ):ℝ)^d ≤ ((b+s:ℕ):ℝ)^d := by
    exact_mod_cast Nat.pow_le_pow_left (by dsimp [s]; omega : b+1 ≤ b+s) d
  have hpolynomial : ((b+s:ℕ):ℝ)^p ≤ K*(2:ℝ)^(b:ℝ) := by
    rwa [mul_div_cancel_left₀ (b:ℝ) two_ne_zero] at hp
  have hlinear : a+2 ≤ ε*b := by
    rw [mul_comm ε]
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast hq)
  calc
    _ ≤ (D*((b+s:ℕ):ℝ)^p)*(2:ℝ)^(a*b) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (((b+s:ℕ):ℝ)^w*D)*((b+s:ℕ):ℝ)^d :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw hD) hd (by positivity) (by positivity)
        _ = _ := by dsimp [p]; rw [pow_add]; ring
    _ ≤ (D*(K*(2:ℝ)^(b:ℝ)))*(2:ℝ)^(a*b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpolynomial hD) (by positivity)
    _ = (D*K)*((2:ℝ)^(b:ℝ)*(2:ℝ)^(a*b)) := by ring
    _ ≤ (2:ℝ)^(b:ℝ)*((2:ℝ)^(b:ℝ)*(2:ℝ)^(a*b)) :=
      mul_le_mul_of_nonneg_right hD' (by positivity)
    _ = (2:ℝ)^((a+2)*b) := by
      rw [← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hlinear (Nat.cast_nonneg (α := ℝ) b)]

theorem strict_width_cold_budget (w : ℕ) (D a : ℝ) (hD : 0 ≤ D)
    (ha : a < ((w/2:ℕ):ℝ)/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop,
      ((b+w).descFactorial w:ℝ)*(D*(2:ℝ)^(a*b))*
          Nat.card (Subgroup (Perm (Fin b))) / subgroupCountBenchmark (b+w) ≤
        K*(2:ℝ)^(-((((w/2:ℕ):ℝ)/4-a)/2)*b)*
          ((Nat.card (Subgroup (Perm (Fin b))) : ℝ)/subgroupCountBenchmark b) := by
  let k : ℝ := ((w/2:ℕ):ℝ)/4
  let c := k-a
  let p := w+2
  let C := (4*(2:ℝ)^((((w/2:ℕ):ℝ)+1)/4))*D*2^p
  have hc : 0 < c := sub_pos.mpr ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C*((w+2:ℕ):ℝ)^p,by positivity,?_⟩
  filter_upwards [eventually_shifted_pow_le_mul_two_rpow (w+1) p hc] with b hb
  have hb' : ((b+(w+1):ℕ):ℝ)^p*(2:ℝ)^(-c*b) ≤ ((w+1+1:ℕ):ℝ)^p*(2:ℝ)^(-(c/2)*b) := by
    have h := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ (2:ℝ)^(-c*b))
    rwa [mul_assoc,← Real.rpow_add (by norm_num),show c*b/2+-c*b = -(c/2)*b by ring] at h
  let S : ℝ := (Nat.card (Subgroup (Perm (Fin b))) : ℝ)/subgroupCountBenchmark b
  let L : ℝ := ((b+w).descFactorial w:ℝ)*subgroupCountBenchmark b/subgroupCountBenchmark (b+w)
  have hS : 0 ≤ S := div_nonneg (Nat.cast_nonneg _) (subgroupCountBenchmark_pos b).le
  have hbase : ((b+w:ℕ):ℝ)+1 = ((b+(w+1):ℕ):ℝ) := by push_cast; ring
  have hpow : (2:ℝ)^(-k*b)*(2:ℝ)^(a*b) = (2:ℝ)^(-c*b) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    dsimp only [c]
    ring
  calc
    _ = L*(D*(2:ℝ)^(a*b))*S := by
      dsimp only [L,S]
      field_simp [(subgroupCountBenchmark_pos b).ne',(subgroupCountBenchmark_pos (b+w)).ne']
    _ ≤ ((4*(2:ℝ)^((((w/2:ℕ):ℝ)+1)/4))*
          (2*(((b+w:ℕ):ℝ)+1))^p*(2:ℝ)^(-k*b))*(D*(2:ℝ)^(a*b))*S :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (benchmark_pointing_le b w) (by positivity)) hS
    _ = (C*(((b+(w+1):ℕ):ℝ)^p*(2:ℝ)^(-c*b)))*S := by
      rw [hbase,mul_pow]
      calc
        _ = C*(((b+(w+1):ℕ):ℝ)^p*((2:ℝ)^(-k*b)*(2:ℝ)^(a*b)))*S := by dsimp only [C]; ring
        _ = _ := by rw [hpow]
    _ ≤ (C*(((w+1+1:ℕ):ℝ)^p*(2:ℝ)^(-(c/2)*b)))*S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb' hC) hS
    _ = _ := by dsimp only [S,c,k]; rw [show w+1+1 = w+2 by omega]; ring

end Erdos1162
end M38

section M52
namespace Erdos1162

variable {R : ℕ} {ε : Bool}
variable (M : ∀ i, BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
  (profileOrbitKernelCard i) (profileOrbitNormalizer i))

abbrev HasProfileCharts {p : ↥(profileFiber R ε)} (l : ProfileLayout ε p.val)
    (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat)))) :=
  ∀ b : ProfileBlock ε p.val,
    IsOrbitChart H (M b.1).group (fun x => profilePointLabel p l ⟨b,x⟩)

private theorem match_profile_charts {p q : ↥(profileFiber R ε)}
    (l : ProfileLayout ε p.val) (l' : ProfileLayout ε q.val)
    (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hp : HasProfileCharts M (p := p) l H) (hq : HasProfileCharts M (p := q) l' H) :
    ∃ σ : ProfileBlock ε p.val ≃ ProfileBlock ε q.val, ∀ i,
      ∃ c : Fin (profileOrbitDegree i.1) ≃ Fin (profileOrbitDegree (σ i).1),
        (∀ x, profilePointLabel p l ⟨i,x⟩ = profilePointLabel q l' ⟨σ i,c x⟩) ∧
        (M i.1).group.map c.permCongrHom.toMonoidHom = (M (σ i).1).group := by
  have hne (i : Fin 6) : Nonempty (Fin (profileOrbitDegree i)) := by
    have h : 0 < profileOrbitDegree i := by fin_cases i <;> decide
    exact ⟨⟨0, h⟩⟩
  let (i : ProfileBlock ε p.val) : Nonempty (Fin (profileOrbitDegree i.1)) := hne i.1
  let (i : ProfileBlock ε q.val) : Nonempty (Fin (profileOrbitDegree i.1)) := hne i.1
  exact orbit_layout_recovery (profilePointLabel p l) (profilePointLabel q l') H
    (fun i => (M i.1).group) (fun i => (M i.1).group) hp hq
    (fun i => (M i.1).transitive) (fun i => (M i.1).transitive)

private theorem profileMultiplicity_injective (ε : Bool) : Function.Injective (profileMultiplicity ε) := by
  rintro ⟨⟨⟨⟨b,v⟩,a⟩,e⟩,s⟩ ⟨⟨⟨⟨b',v'⟩,a'⟩,e'⟩,s'⟩ hm
  have h0 := congrFun hm 0
  have h1 := congrFun hm 1
  have h2 := congrFun hm 2
  have h3 := congrFun hm 3
  have h4 := congrFun hm 4
  cases s <;> cases s' <;> simp_all [profileMultiplicity]

theorem profile_eq_of_orbitCharts {p q : ↥(profileFiber R ε)}
    (l : ProfileLayout ε p.val) (l' : ProfileLayout ε q.val)
    (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hp : HasProfileCharts M (p := p) l H) (hq : HasProfileCharts M (p := q) l' H) : p = q := by
  obtain ⟨σ, hs⟩ := match_profile_charts M (p := p) (q := q) l l' H hp hq
  have hm := multiplicities_eq_of_matching σ (fun b => by
    obtain ⟨c, _, hc⟩ := hs b
    exact (block_type_eq_of_conjugate M c hc).symm)
  exact Subtype.ext (profileMultiplicity_injective ε hm)

private theorem profile_pointCharts_subset {p : ↥(profileFiber R ε)}
    (l l' : ProfileLayout ε p.val) (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hl : HasProfileCharts M (p := p) l H) (hl' : HasProfileCharts M (p := p) l' H) (i : Fin 6) :
    pointCharts _ _ profileOrbitNormalizer l.out i ⊆ pointCharts _ _ profileOrbitNormalizer l'.out i := by
  obtain ⟨σ, hs⟩ := match_profile_charts M (p := p) (q := p) l l' H hl hl'
  apply pointCharts_subset_of_copy_match
  intro t j
  have hm := hs ⟨t,j⟩
  generalize hb : σ ⟨t,j⟩ = b at hm
  obtain ⟨t', k⟩ := b
  obtain ⟨c, hpoint, hc⟩ := hm
  have htt : t = t' := block_type_eq_of_conjugate M c hc
  subst t'
  have hN : c ∈ profileOrbitNormalizer t := by
    rw [← (M t).normalizer_eq]
    exact chart_mem_normalizer _ c hc
  exact ⟨k, ⟨c, hN⟩, fun x => (profilePositionsLabel p).injective (hpoint x)⟩

theorem layout_eq_of_orbitCharts {p : ↥(profileFiber R ε)}
    (l l' : ProfileLayout ε p.val) (H : Subgroup (Equiv.Perm (Fin (2 * R + ε.toNat))))
    (hl : HasProfileCharts M (p := p) l H) (hl' : HasProfileCharts M (p := p) l' H) : l = l' := by
  have h := layout_eq_of_pointCharts_eq (profileMultiplicity ε p.val) profileOrbitDegree
    profileOrbitNormalizer (fun i => by fin_cases i <;> decide)
    (p := l.out) (q := l'.out) (funext fun i => Set.Subset.antisymm
      (profile_pointCharts_subset M (p := p) l l' H hl hl' i) (profile_pointCharts_subset M (p := p) l' l H hl' hl i))
  exact l.out_eq.symm.trans (h.trans l'.out_eq)

theorem hasProfileCharts_realize (x : LabelledConfiguration R ε) (hx : ConfigurationFull x) :
    HasProfileCharts M (p := x.1) x.2.1 (realizeProfileConfiguration M x) := fun b =>
  isOrbitChart_realizeBlockLift _ _ _ (fun i => (M i.1).quotient_surjective) _ b
    ((configurationQuotientSubgroup_full_iff x.1 x.2.2 b).mpr (hx b))

theorem realizeProfileConfiguration_injective_on_full :
    Function.Injective (fun c : {x : LabelledConfiguration R ε // ConfigurationFull x} =>
      realizeProfileConfiguration M c.1) := by
  rintro ⟨⟨p,l,U⟩, hU⟩ ⟨⟨q,l',V⟩, hV⟩ h
  change realizeProfileConfiguration M ⟨p,l,U⟩ = realizeProfileConfiguration M ⟨q,l',V⟩ at h
  have hleft := hasProfileCharts_realize M ⟨p,l,U⟩ hU
  rw [h] at hleft
  have hright := hasProfileCharts_realize M ⟨q,l',V⟩ hV
  obtain rfl := profile_eq_of_orbitCharts M (p := p) (q := q) l l' _ hleft hright
  obtain rfl := layout_eq_of_orbitCharts M (p := p) l l' _ hleft hright
  have hspace := realizeBlockLift_injective (fun i : ProfileBlock ε p.val => (M i.1).group)
    (profilePointLabel p l) (fun i => (M i.1).quotient) (fun i => (M i.1).quotient_surjective) h
  obtain rfl := configurationQuotientSubgroup_injective p hspace
  rfl

end Erdos1162
end M52

section M98
open Equiv

namespace Erdos1162

local instance finitePrimeCharacter {A B : Type} [Monoid A] [Monoid B] [Finite A] [Finite B] :
    Finite (A →* B) := Finite.of_injective (fun f : A →* B => (f : A → B)) DFunLike.coe_injective

theorem permutation_prime_character_card_le {b p : ℕ} (hp : p.Prime) (F : Subgroup (Perm (Fin b))) :
    Nat.card (F →* Multiplicative (ZMod p)) ≤ p^(b/p) := by
  let : Fact p.Prime := ⟨hp⟩
  let C := Multiplicative (ZMod p)
  let Χ := F →* C
  let eval : F →* (Χ → C) := MonoidHom.pi fun χ => χ
  let A := eval.range
  have hC : Nat.card C = p := by rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  let : IsCyclic C := isCyclic_of_prime_card hC
  have hA : IsPGroup p A := by
    intro a
    refine ⟨1,Subtype.ext (funext fun χ => ?_)⟩
    change a.val χ^(p^1) = 1
    simpa only [hC,pow_one] using (pow_card_eq_one' (x := a.val χ))
  let coordinate (χ : Χ) : A →* C :=
    { toFun := fun a => a.val χ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hinj : Function.Injective coordinate := by
    intro χ ψ h
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun h (eval.rangeRestrict x)
  have hchars : Nat.card Χ ≤ Nat.card A :=
    (Nat.card_le_card_of_injective coordinate hinj).trans card_hom_to_cyclic_le
  exact hchars.trans (by
    simpa only [Nat.card_fin] using
      card_le_pow_of_surjective_of_isPGroup (Y := Fin b) eval.rangeRestrict
        eval.rangeRestrict_surjective hA)

end Erdos1162
end M98

section M106
namespace Erdos1162

open Equiv

section Semisimple

variable {ι K : Type*} [Fintype ι] [Group K] {S : ι → Type*} [∀ i, Group (S i)]
  (e : K ≃* ∀ i, S i) (hsimple : ∀ i, IsSimpleGroup (S i))
  (hcenter : ∀ i, IsCenterless (S i))

include e hsimple hcenter

private theorem mem_semisimple_normal_iff (N : Subgroup K) [N.Normal] (x : K) :
    x ∈ N ↔ ∀ i, (∀ y ∈ N, e y i = 1) → e x i = 1 := by
  classical
  let A := N.map e.toMonoidHom
  have hA : A.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  have hx : e x ∈ A ↔ x ∈ N := by
    constructor
    · rintro ⟨a,ha,he⟩
      exact e.injective he ▸ ha
    · exact fun h => ⟨x,h,rfl⟩
  have hi (i : ι) : (∀ z ∈ A, z i = 1) ↔ ∀ y ∈ N, e y i = 1 := by
    constructor
    · exact fun h y hy => h (e y) ⟨y,hy,rfl⟩
    · rintro h z ⟨y,hy,rfl⟩
      exact h y hy
  have := hsimple
  have := hcenter
  rw [← hx,mem_iff_of_normal_pi A]
  simp only [hi]

theorem centerless_semisimple_quotient (N : Subgroup K) [N.Normal] :
    IsCenterless (K ⧸ N) := by
  classical
  refine isCenterless_iff.mpr fun a ha => ?_
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N a
  apply (QuotientGroup.eq_one_iff x).mpr
  apply (mem_semisimple_normal_iff e hsimple hcenter N x).mpr
  intro i hi
  let f := (Pi.evalMonoidHom S i).comp e.toMonoidHom
  let q : K ⧸ N →* S i := QuotientGroup.lift N f (fun y hy => hi y hy)
  apply isCenterless_iff.mp (hcenter i)
  intro y
  have he := congrArg q (ha (QuotientGroup.mk' N (e.symm (Pi.mulSingle i y)))).eq
  rw [map_mul,map_mul] at he
  change e x i * e (e.symm (Pi.mulSingle i y)) i = e (e.symm (Pi.mulSingle i y)) i * e x i at he
  simpa only [commute_iff_eq,MulEquiv.apply_symm_apply,Pi.mulSingle_eq_same] using he

theorem semisimple_normal_card_le [Finite K] :
    Nat.card {N : Subgroup K // N.Normal} ≤ 2^Fintype.card ι := by
  classical
  let code (N : {N : Subgroup K // N.Normal}) (i : ι) := decide (∀ y ∈ N.val, e y i = 1)
  have hi : Function.Injective code := by
    intro N M h
    let : N.val.Normal := N.property
    let : M.val.Normal := M.property
    apply Subtype.ext
    ext x
    rw [mem_semisimple_normal_iff e hsimple hcenter N.val x,
      mem_semisimple_normal_iff e hsimple hcenter M.val x]
    have he (i : ι) : (∀ y ∈ N.val, e y i = 1) ↔ (∀ y ∈ M.val, e y i = 1) := by
      simpa only [code,decide_eq_decide] using congrFun h i
    simp only [he]
  simpa [Nat.card_fun,Nat.card_eq_fintype_card (α := ι),
    Nat.card_eq_fintype_card (α := Bool)] using Nat.card_le_card_of_injective code hi

end Semisimple

private theorem log_card_perm_subgroup_le (b : ℕ) (F : Subgroup (Perm (Fin b))) :
    Nat.log 2 (Nat.card F) ≤ b*(b+1) := by
  have hF : Nat.card F ≤ b.factorial := by
    simpa only [Nat.card_perm,Nat.card_fin] using F.card_le_card_group
  have hb : b ≤ 2^(b+1) := (Nat.le_succ b).trans (Nat.lt_two_pow_self (n := b+1)).le
  have hf := (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left hb b)
  calc
    _ ≤ Nat.log 2 ((2^(b+1))^b) := Nat.log_mono_right (hF.trans hf)
    _ = b*(b+1) := by rw [← pow_mul,Nat.log_pow (by decide),Nat.mul_comm (b+1) b]

theorem orbitQuotientMap_le_semisimple_centerless_kernel {b : ℕ} {U Q : Type} {ι : Type*}
    [Group U] [Group Q] [Finite U] [Finite Q] [Fintype ι]
    (J : Subgroup (Perm (Fin b))) (π : U →* Q) (hπ : Function.Surjective π)
    (S : ι → Type*) [∀ i, Group (S i)] [∀ i, Finite (S i)]
    (e : π.ker ≃* ∀ i, S i) (hsimple : ∀ i, IsSimpleGroup (S i))
    (hcenter : ∀ i, IsCenterless (S i)) (A : ℕ) (hA : ∀ i, Nat.card (MulAut (S i)) ≤ A) :
    Nat.card (OrbitQuotientMap J U) ≤
      (2^Fintype.card ι * (1+b*(b+1)*A)^Fintype.card ι) * Nat.card (OrbitQuotientMap J Q) := by
  apply orbitQuotientMap_le_centerless_kernel J π hπ
  · exact centerless_semisimple_quotient e hsimple hcenter
  · intro F _
    have := hsimple
    have := hcenter
    have h := card_orbitQuotientMap_le_of_mulEquiv_pi e hA (log_card_perm_subgroup_le b F)
    rw [Nat.card_eq_fintype_card (α := ι)] at h
    exact h.trans (Nat.mul_le_mul_right _ (semisimple_normal_card_le e hsimple hcenter))

end Erdos1162
end M106

section M111
namespace Erdos1162

theorem separates_of_dual_generators {U Q L V : Type} [Group U] [Group Q] [Group L]
    [AddCommGroup V] (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (π : U →* Q) (e : π.ker ≃* Multiplicative V) (ρ : Representation (ZMod p) L V) (lift : L → U)
    (hact : ∀ g k, (e (MulAut.conjNormal (lift g) k)).toAdd = ρ g (e k).toAdd)
    {t : ℕ} (hgen : SubrepresentationsGeneratedByAtMost ρ.dual t) :
    OrbitFibre.SeparatesKernelQuotients π (Multiplicative (ZMod p)) t := by
  classical
  intro I
  let A := AddSubgroup.toZModSubmodule p (I.val.map e.toMonoidHom).toAddSubgroup'
  have mem (k : π.ker) : (e k).toAdd ∈ A ↔ k ∈ I.val := by
    change e k ∈ I.val.map e.toMonoidHom ↔ _
    constructor
    · rintro ⟨x,hx,he⟩
      exact e.injective he ▸ hx
    · exact fun h => ⟨k,h,rfl⟩
  have inv (g : L) (v : V) (hv : v ∈ A) : ρ g v ∈ A := by
    let k := e.symm (Multiplicative.ofAdd v)
    have he : (e k).toAdd = v := congrArg Multiplicative.toAdd (e.apply_symm_apply _)
    rw [← he,← hact]
    exact (mem _).mpr (I.property (lift g) k ((mem k).mp (he ▸ hv)))
  let W : Subrepresentation ρ.dual :=
    { toSubmodule := A.dualAnnihilator
      apply_mem_toSubmodule := by
        intro g f hf
        apply (A.mem_dualAnnihilator _).mpr
        intro x hx
        exact (A.mem_dualAnnihilator f).mp hf _ (inv g⁻¹ x hx) }
  obtain ⟨a,ha⟩ := hgen W
  let χ (j : Fin t) : π.ker →* Multiplicative (ZMod p) :=
    (a j).val.toAddMonoidHom.toMultiplicative.comp e.toMonoidHom
  refine ⟨χ,?_,?_⟩
  · intro j k hk
    exact (A.mem_dualAnnihilator _).mp (a j).property _ ((mem k).mpr hk)
  · intro k hk
    let v := (e k).toAdd
    let Z : Subrepresentation W.toRepresentation :=
      { toSubmodule :=
          { carrier := {f | ∀ g : L, f.val (ρ g v) = 0}
            zero_mem' := fun _ => rfl
            toAddSubmonoid.add_mem' := fun hx hy g => by
              change _ + _ = (0 : ZMod p)
              rw [hx g,hy g,add_zero]
            smul_mem' := fun c _ hx g => by
              change c * _ = 0
              rw [hx g,mul_zero] }
        apply_mem_toSubmodule := by
          intro g f hf u
          change f.val (ρ g⁻¹ (ρ u v)) = 0
          simpa only [map_mul,Module.End.mul_apply] using hf (g⁻¹*u) }
    have hZ : (⊤ : Submodule _ W.toRepresentation.asModule) ≤ Z.asSubmodule := by
      rw [← ha]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩ g
      have hh := hk (lift g) j
      change (a j).val (e (MulAut.conjNormal (lift g) k)).toAdd = 0 at hh
      rwa [hact] at hh
    apply (mem k).mp
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A v).mp
    intro f hf
    have h := hZ (show (⟨f,hf⟩ : W.toRepresentation.asModule) ∈ ⊤ from trivial)
    simpa only [map_one,Module.End.one_apply] using h (1 : L)

end Erdos1162
end M111

section M115
open Equiv

namespace Erdos1162

theorem exteriorKernel_index_le {G Q : Type} [Group G] [Group Q] [Finite Q]
    {J : Subgroup G} (T : OrbitFibre J Q) :
    T.exteriorKernel ≤ J ∧ T.exteriorKernel.relIndex J ≤ Nat.card Q := by
  obtain ⟨⟨N,f⟩,rfl⟩ := (orbitQuotientMapEquivFibre J).surjective T
  let := N.property
  let T := quotientFibre N.val f.val f.property
  change T.exteriorKernel ≤ J ∧ (T.exteriorKernel.subgroupOf J).index ≤ Nat.card Q
  refine ⟨fun x hx => ?_,?_⟩
  · change (x,1) ∈ T.val at hx
    exact hx.choose
  have he : T.exteriorKernel.subgroupOf J = f.val.ker := by
    ext x
    change (x.val,1) ∈ T.val ↔ f.val x = 1
    rw [mem_quotientFibre,map_one]
  rw [he,Subgroup.index_ker]
  exact f.val.range.card_le_card_group.trans
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N.val))

theorem quotient_maps_le_of_exterior_character_bound {G U Q C : Type}
    [Group G] [Finite G] [Group U] [Finite U] [Group Q] [Finite Q]
    [Group C] [Finite C] (π : U →* Q) (hπ : Function.Surjective π) [IsMulCommutative π.ker]
    (J : Subgroup G) {t M : ℕ} (hsep : OrbitFibre.SeparatesKernelQuotients π C t)
    (hchar : ∀ T : OrbitFibre J Q, Nat.card (T.exteriorKernel →* C) ≤ M) :
    Nat.card (OrbitQuotientMap J U) ≤
      Nat.card (OrbitFibre.InvariantKernelSubgroups π) * Nat.card π.ker ^ Group.rank Q * M^t *
        Nat.card (OrbitQuotientMap J Q) := by
  classical
  let : Fintype (OrbitFibre J Q) := Fintype.ofFinite _
  rw [card_orbitQuotientMap_eq_fibre,card_orbitQuotientMap_eq_fibre]
  let f := OrbitFibre.quotientImage (J := J) π hπ
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  have each (T : OrbitFibre J Q) : Nat.card {S : OrbitFibre J U // f S = T} ≤
      Nat.card (OrbitFibre.InvariantKernelSubgroups π) * M^t * Nat.card π.ker ^ Group.rank Q := by
    apply (OrbitFibre.card_quotientImage_fibre_le_range π hπ T).trans
    apply Nat.mul_le_mul_right
    apply (OrbitFibre.card_restrictions_le_characters π hπ T t hsep).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hchar T) t)
  apply (Finset.sum_le_sum (fun T _ => each T)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  simp only [Nat.cast_id, mul_comm, mul_left_comm]

end Erdos1162
end M115

section M126
open scoped BigOperators IsMulCommutative Polynomial

namespace Erdos1162

open WreathProduct

theorem wreath_vector_cycle_cover_uniform {k G D Q I V : Type} [Field k] [Group G]
    [Group D] [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {r : ℕ}
    (φ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (g : G) (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (φ g).right^n • (seeds j) = i) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation φ ℓ) (r*Module.finrank k V) := by
  let σ := wreathCoordinateRepresentation φ ℓ
  let E := Module.AEval'.of (σ g)
  let B := Module.finBasis k V
  let e : Fin r × Fin (Module.finrank k V) ≃ Fin (r*Module.finrank k V) := finProdFinEquiv
  let a (j : Fin (r*Module.finrank k V)) := E (Pi.single (seeds (e.symm j).1) (B (e.symm j).2))
  let S : Submodule k[X] (Module.AEval' (σ g)) := Submodule.span k[X] (Set.range a)
  let T : Submodule k (I → V) := (S.restrictScalars k).comap E.toLinearMap
  have hseed (j : Fin r) (v : V) : Pi.single (seeds j) v ∈ T := by
    let L : V →ₗ[k] (I → V) := LinearMap.single k (fun _ : I => V) (seeds j)
    have hle : Submodule.span k (Set.range B) ≤ T.comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨m,rfl⟩
      change E (Pi.single (seeds j) (B m)) ∈ S
      exact Submodule.subset_span ⟨e (j,m),by simp only [a,e.symm_apply_apply]⟩
    exact hle (by rw [B.span_eq]; exact Submodule.mem_top)
  have hsingle (i : I) (v : V) : Pi.single i v ∈ T := by
    obtain ⟨j,n,hn⟩ := hcover i
    have hright : (φ (g^n)).right • seeds j = i := by
      change ((blockProjection.comp φ) (g^n)) • seeds j = i
      rw [map_pow]
      exact hn
    let a₀ := (φ (g^n)).left i
    let v₀ := ℓ a₀⁻¹ v
    have hseed' : E (Pi.single (seeds j) v₀) ∈ S := hseed j v₀
    have hm := S.smul_mem (Polynomial.X^n : k[X]) hseed'
    change (Polynomial.X^n : k[X]) • E (Pi.single (seeds j) v₀) ∈ S at hm
    rw [Module.AEval'.X_pow_smul_of,← map_pow,Module.End.smul_def] at hm
    change E (wreathCoordinateRepresentation φ ℓ (g^n) (Pi.single (seeds j) v₀)) ∈ S at hm
    rw [wreathCoordinateRepresentation_single,hright] at hm
    have he : ℓ a₀ v₀ = v := by
      change ℓ a₀ (ℓ a₀⁻¹ v) = v
      rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
    change E (Pi.single i (ℓ a₀ v₀)) ∈ S at hm
    rwa [he] at hm
  apply SubrepresentationsGeneratedByAtMost.of_aeval_span_eq_top σ g (s := a)
  apply top_unique
  intro y _
  have hwhole (u : I → V) : u ∈ T := by
    rw [← LinearMap.sum_single_apply (fun _ : I => V) u]
    exact Submodule.sum_mem _ (fun i _ => hsingle i (u i))
  have hy : E (E.symm y) ∈ S := hwhole (E.symm y)
  simpa only [LinearEquiv.apply_symm_apply] using hy

theorem wreath_vector_dual_cycle_cover_uniform {k G D Q I V : Type} [Field k] [Group G]
    [Group D] [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {r : ℕ}
    (φ : G →* WreathProduct D Q I) (ℓ : Representation k D V)
    (g : G) (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (φ g).right^n • (seeds j) = i) :
    SubrepresentationsGeneratedByAtMost (wreathCoordinateRepresentation φ ℓ).dual (r*Module.finrank k V) := by
  let e := (wreathCoordinateDualEquiv φ ℓ).symm
  have h := wreath_vector_cycle_cover_uniform φ ℓ.dual g seeds hcover
  rw [Subspace.dual_finrank_eq] at h
  exact h.of_surjective_intertwining e.toIntertwiningMap e.toLinearEquiv.surjective

theorem elementary_compression_dual_uniform_of_cycle_cover {A D D' Q I : Type}
    [Group A] [Group D] [Group D'] [Group Q] [MulAction Q I] [Fintype I] [DecidableEq I]
    (ρ : A →* WreathProduct D Q I) (hρ : Function.Injective ρ) (φ : D →* D')
    [Finite φ.ker] [IsMulCommutative φ.ker] [IsMulCommutative ((WreathProduct.map φ).comp ρ).ker]
    {p r : ℕ} [Fact p.Prime] (hLocal : ∀ x : φ.ker, x^p = 1)
    (hKernel : ∀ x : ((WreathProduct.map φ).comp ρ).ker, x^p = 1) (g : A) (seeds : Fin r → I)
    (hcover : ∀ i, ∃ j : Fin r, ∃ n : ℕ, (ρ g).right^n • (seeds j) = i) :
    letI := zmodModule hLocal
    letI := zmodModule hKernel
    SubrepresentationsGeneratedByAtMost (conjRepresentation ((WreathProduct.map φ).comp ρ).ker p).dual
      (r*Module.finrank (ZMod p) (Additive φ.ker)) := by
  let := zmodModule hLocal
  let := zmodModule hKernel
  let : Finite (Additive φ.ker) := inferInstanceAs (Finite φ.ker)
  let : Module.Finite (ZMod p) (Additive φ.ker) := Module.Finite.of_finite
  let K := ((WreathProduct.map φ).comp ρ).ker
  let τ := conjRepresentation K p
  let ℓ := conjRepresentation φ.ker p
  let σ := wreathCoordinateRepresentation ρ ℓ
  let f : τ.IntertwiningMap σ :=
    { toLinearMap := LinearMap.pi (elementaryCompressionCoordinate ρ φ hLocal hKernel)
      isIntertwining' := by
        intro a
        apply LinearMap.ext
        intro x
        funext i
        apply Additive.toMul.injective
        apply Subtype.ext
        have htop : (ρ x.toMul.val).right = 1 :=
          (mem_ker_map_comp.mp x.toMul.property).1
        change (ρ (a*x.toMul.val*a⁻¹)).left i =
          (ρ a).left i * (ρ x.toMul.val).left ((ρ a).right⁻¹ • i) * ((ρ a).left i)⁻¹
        rw [map_mul,map_mul,map_inv,conj_eq_inl _ htop,SemidirectProduct.left_inl] }
  have hf : Function.Injective f.toLinearMap := by
    intro a b hab
    apply Additive.toMul.injective
    apply WreathProduct.pi_kernelCoordinate_injective hρ φ
    funext i
    exact congrArg (fun v : I → Additive φ.ker => (v i).toMul) hab
  exact (wreath_vector_dual_cycle_cover_uniform ρ ℓ g seeds hcover).of_surjective_intertwining
    (intertwiningTranspose f) (LinearMap.dualMap_surjective_of_injective hf)

end Erdos1162
end M126
