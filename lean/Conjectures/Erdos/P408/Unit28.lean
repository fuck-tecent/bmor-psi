import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit20
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit22
import Conjectures.Erdos.P408.Unit23
import Conjectures.Erdos.P408.Unit24
import Conjectures.Erdos.P408.Unit26
import Conjectures.Erdos.P408.Unit27
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

section
noncomputable section
namespace Erdos821.S2Hist
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m n: ℕ}
variable {A: Model F P J m} (H: Erdos821.S2Core.MemoryHistory A n)
theorem reconstructed_before_eq
    (hH : H.Valid) (S : LifespanAssignment P n)
    (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin (n + 1)) :
    (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).before i = H.before i := by
  change H.toResiduePath.stateBefore S (H.before 0).1 i = H.before i
  apply Prod.ext
  · exact (H.small_residue_translation hH i).symm
  · apply Prod.ext
    · rfl
    · funext g
      exact (hm i g).1
theorem reconstructed_after_eq
    (hH : H.Valid) (S : LifespanAssignment P n)
    (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin (n + 1)) :
    (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).after i = H.after i := by
  change H.toResiduePath.stateAfter S (H.before 0).1 i = H.after i
  apply Prod.ext
  · exact (H.small_residue_translation hH i).symm.trans (hH.2.2.1 i).1
  · apply Prod.ext
    · exact (hH.2.2.1 i).2.1
    · funext g
      exact (hm i g).2
theorem initial_small_compatible (hn: 0 < n) (hH: H.Valid) :
    H.toResiduePath.SmallCompatible (H.before 0).1 := by
  intro i
  have hs := H.smallPhysical_before hn hH i
  rw [H.small_residue_translation hH i] at hs
  simpa [Erdos821.S2Core.MemoryHistory.toResiduePath] using hs
def birthAddressBeforeVisit (i: Fin (n + 1)) :
    Erdos821.S2Core.BirthAddress P (J + F.ell) n H.birthBound → Prop
  | .inl _ => True
  | .inr (.inl (e, _, _)) => e.val < i.val
  | .inr (.inr (j, _, _)) => j.val < i.val
theorem birthAddressBeforeVisit_mono (i j: Fin (n + 1)) (hij: i.val ≤ j.val)
    (a : Erdos821.S2Core.BirthAddress P (J + F.ell) n H.birthBound)
    (ha : birthAddressBeforeVisit (H := H) i a) :
    birthAddressBeforeVisit (H := H) j a := by
  cases a with
  | inl x => trivial
  | inr a =>
    cases a with
    | inl x => exact lt_of_lt_of_le ha hij
    | inr x => exact lt_of_lt_of_le ha hij
theorem pendingPrime_mem_liveValues {M: ℕ} (s: P.MemoryState M)
    (g : P.BigGroup) (p : P.Prime g.val)
    (hp : p ∈ pendingPrimes (s.2.2 g)) : p.val ∈ liveValues s := by
  simp only [liveValues, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_map]
  refine ⟨g, p, ?_, rfl⟩
  simp only [groupLivePrimes, Multiset.mem_add]
  exact Or.inr hp
theorem liveValue_origin_before (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin (n + 1)) (p : ℕ) (hp : p ∈ liveValues (H.before i)) :
    ∃ a : Erdos821.S2Core.BirthAddress P (J + F.ell) n H.birthBound,
      H.addressPerformed H.birthBound a ∧ H.addressValue H.birthBound a = p ∧
        birthAddressBeforeVisit (H := H) i a := by
  classical
  have htr : H.Truncated H.birthBound := H.distinct_truncated hH hd
  revert p
  induction i using Fin.induction with
  | zero =>
      intro p hp
      rw [H.initial_liveValues hH] at hp
      simp only [Erdos821.S2Core.MemoryHistory.initialBirthValues, Multiset.mem_sum, Finset.mem_univ,
        true_and, Multiset.mem_sum, Finset.mem_univ, true_and,
        Multiset.mem_singleton] at hp
      obtain ⟨g, j, rfl⟩ := hp
      exact ⟨.inl (g, j), True.intro, rfl, True.intro⟩
  | succ i ih =>
      intro p hp
      have hbound : liveValues (H.before i.succ) ≤
          liveValues (H.before i.castSucc) + H.ghostBirthValues i.castSucc +
            H.freshBirthValues i := by
        calc
          _ ≤ liveValues (H.after i.castSucc) + H.freshBirthValues i :=
            H.edge_liveValues_le EdgeLiveConservationTask_proof hH i
          _ ≤ (liveValues (H.before i.castSucc) + H.ghostBirthValues i.castSucc) +
              H.freshBirthValues i := add_le_add (H.ghost_liveValues_le hH i.castSucc) (le_refl _)
      have hp' := Multiset.mem_of_le hbound hp
      rcases Multiset.mem_add.mp hp' with hpOld | hpFresh
      · rcases Multiset.mem_add.mp hpOld with hpOld | hpGhost
        · obtain ⟨a, hperf, hvalue, hbefore⟩ := ih p hpOld
          exact ⟨a, hperf, hvalue,
            birthAddressBeforeVisit_mono (H := H) i.castSucc i.succ (by simp) a hbefore⟩
        · simp only [Erdos821.S2Core.MemoryHistory.ghostBirthValues, Multiset.mem_sum, Finset.mem_univ,
            true_and, Multiset.mem_sum, Finset.mem_univ, true_and,
            Multiset.mem_singleton] at hpGhost
          obtain ⟨g, h, rfl⟩ := hpGhost
          let hB : Fin H.birthBound :=
            ⟨h.val, lt_of_lt_of_le h.isLt (H.ghostBatch_le H.birthBound htr i.castSucc g)⟩
          refine ⟨.inr (.inr (i.castSucc, g, hB)), ?_, ?_, ?_⟩
          · exact h.isLt
          · simp [Erdos821.S2Core.MemoryHistory.addressValue, hB]
          · simp [birthAddressBeforeVisit]
      · simp only [Erdos821.S2Core.MemoryHistory.freshBirthValues, Multiset.mem_sum, Finset.mem_univ,
          true_and, Multiset.mem_sum, Finset.mem_univ,
          true_and, Multiset.mem_singleton] at hpFresh
        obtain ⟨g, h, hh, rfl⟩ := hpFresh
        refine ⟨.inr (.inl (i, g, h)), hh, rfl, ?_⟩
        simp [birthAddressBeforeVisit]
theorem actual_ghost_birth_not_before (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) (h : Fin ((H.ghost i).2.1 g).val) :
    (H.ghost i).2.2 g h ∉ pendingPrimes ((H.before i).2.2 g) := by
  classical
  intro hmem
  have hpLive := pendingPrime_mem_liveValues (H.before i) g ((H.ghost i).2.2 g h) hmem
  obtain ⟨a, haPerf, haVal, haBefore⟩ :=
    liveValue_origin_before (H := H) hH hd i _ hpLive
  have htr := H.distinct_truncated hH hd
  let hB : Fin H.birthBound :=
    ⟨h.val, lt_of_lt_of_le h.isLt (H.ghostBatch_le H.birthBound htr i g)⟩
  let a' : Erdos821.S2Core.BirthAddress P (J + F.ell) n H.birthBound := .inr (.inr (i, g, hB))
  have ha'Perf : H.addressPerformed H.birthBound a' := h.isLt
  have ha'Val : H.addressValue H.birthBound a' = ((H.ghost i).2.2 g h).val := by
    simp [a', Erdos821.S2Core.MemoryHistory.addressValue, hB]
  have hinj := (H.distinctBirths_iff_addresses H.birthBound htr).mp hd
  have heq := hinj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haPerf⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'Perf⟩)
    (haVal.trans ha'Val.symm)
  have hbad : ¬ birthAddressBeforeVisit (H := H) i a' := by
    simp [a', birthAddressBeforeVisit]
  exact hbad (heq ▸ haBefore)
theorem memoryEntry_mem_delete_iff {g: P.Group} (z: P.Memory g)
    (B : Finset (Fin z.card)) (hz : (pendingPrimes z).Nodup)
    (i : Fin z.card) :
    Erdos821.S2Core.memoryEntry z i ∈ Erdos821.S2Core.deleteMemoryIndices z B ↔ i ∉ B := by
  rw [deleteMemoryIndices_eq_map]
  constructor
  · intro hi
    rcases Multiset.mem_map.mp hi with ⟨j, hj, hEntry⟩
    have hPrime : (Erdos821.S2Core.memoryEntry z j).1 = (Erdos821.S2Core.memoryEntry z i).1 :=
      congrArg (fun x : P.Particle g => x.1) hEntry
    have hji := memoryEntry_prime_injective z hz hPrime
    have hjVal : j ∈ (Finset.univ \ B).val := by
      simpa only [Finset.sdiff_val] using hj
    have hj' : j ∈ Finset.univ \ B := Finset.mem_val.mp hjVal
    intro hiB
    exact (Finset.mem_sdiff.mp hj').2 (hji ▸ hiB)
  · intro hi
    apply Multiset.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    have hiFin : i ∈ Finset.univ \ B :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
    have hiVal : i ∈ (Finset.univ \ B).val := Finset.mem_val.mpr hiFin
    simpa only [Finset.sdiff_val] using hiVal
theorem canonical_ghost_birth_not_before (Q: Erdos821.S2Core.ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (hp : p ∈ Q.ghostBirthPrimes S i g) :
    p ∉ pendingPrimes (Q.memoryBefore S i g) := by
  classical
  intro hmem
  rw [Q.pendingPrimes_memoryBefore] at hmem
  have hbefore : Q.pendingBefore g p (S g p) i := by
    have hfin : p ∈ Q.pendingBeforePrimes S i g := Finset.mem_val.mp hmem
    simpa [Erdos821.S2Core.ResiduePath.pendingBeforePrimes] using hfin
  have hborn : Q.ghostBirthAt g p (S g p) i :=
    (Finset.mem_filter.mp hp).2
  cases hs : S g p with
  | none =>
      simp [Erdos821.S2Core.ResiduePath.ghostBirthAt, hs] at hborn
  | some pair =>
      rcases pair with ⟨b, e⟩
      rw [hs] at hbefore hborn
      simp only [Erdos821.S2Core.ResiduePath.pendingBefore, Erdos821.S2Core.ResiduePath.ghostBirthAt] at hbefore hborn
      omega
theorem ghostChoice_selected_iff_not_target {M: ℕ}
    {s t : P.MemoryState M} (c : Erdos821.S2Core.GhostChoice s t)
    (hc : Erdos821.S2Core.ghostChoiceValid c) (g : P.BigGroup)
    (hsrc : (pendingPrimes (s.2.2 g)).Nodup)
    (hfresh : ∀ h : Fin (c.2.1 g).val,
      c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (i : Fin (s.2.2 g).card) :
    i ∈ c.1 g ↔ Erdos821.S2Core.memoryEntry (s.2.2 g) i ∉ t.2.2 g := by
  classical
  let z := Erdos821.S2Core.memoryEntry (s.2.2 g) i
  have hdelete := memoryEntry_mem_delete_iff (s.2.2 g) (c.1 g) hsrc i
  constructor
  · intro hi htarget
    have hleft : z ∈ Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (c.1 g) +
        Erdos821.S2Core.zeroBirthBatch (c.2.2 g) := by
      rw [(hc g).2]
      exact htarget
    rcases Multiset.mem_add.mp hleft with hdel | hbatch
    · exact (hdelete.mp hdel) hi
    · have hprime : z.1 ∈ pendingPrimes (Erdos821.S2Core.zeroBirthBatch (c.2.2 g)) :=
        Multiset.mem_map.mpr ⟨z, hbatch, rfl⟩
      rw [pendingPrimes_birthBatch] at hprime
      simp only [Multiset.mem_sum, Finset.mem_univ, true_and,
        Multiset.mem_singleton] at hprime
      obtain ⟨j, hj⟩ := hprime
      have hsrcMem : z.1 ∈ pendingPrimes (s.2.2 g) :=
        Multiset.mem_map.mpr ⟨z, memoryEntry_mem (s.2.2 g) i, rfl⟩
      exact hfresh j (hj ▸ hsrcMem)
  · intro hnotTarget
    by_contra hnotSelected
    have hdel := hdelete.mpr hnotSelected
    have hleft : z ∈ Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (c.1 g) +
        Erdos821.S2Core.zeroBirthBatch (c.2.2 g) := Multiset.mem_add.mpr (Or.inl hdel)
    rw [(hc g).2] at hleft
    exact hnotTarget hleft
theorem ghostChoice_deletions_eq {M: ℕ}
    {s t : P.MemoryState M} (c d : Erdos821.S2Core.GhostChoice s t)
    (hc : Erdos821.S2Core.ghostChoiceValid c) (hd : Erdos821.S2Core.ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s.2.2 g)) :
    c.1 = d.1 := by
  classical
  funext g
  apply Finset.ext
  intro i
  exact Iff.trans
    (ghostChoice_selected_iff_not_target c hc g (hsrc g) (hfc g) i)
    (ghostChoice_selected_iff_not_target d hd g (hsrc g) (hfd g) i).symm
theorem batch_perm_of_map_eq {α: Type*} {b₁ b₂: ℕ}
    (p : Fin b₁ → α) (q : Fin b₂ → α) (hcount : b₁ = b₂)
    (hrange : (Finset.univ : Finset (Fin b₁)).val.map p =
      (Finset.univ : Finset (Fin b₂)).val.map q)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ sigma : Equiv.Perm (Fin b₂),
      ∀ i, q (sigma i) = p (Fin.cast hcount.symm i) := by
  classical
  cases hcount
  have hmatch (i : Fin b₁) : ∃ j : Fin b₁, q j = p i := by
    have hi : p i ∈ (Finset.univ : Finset (Fin b₁)).val.map q := by
      rw [← hrange]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rcases Multiset.mem_map.mp hi with ⟨j, _, hqj⟩
    exact ⟨j, hqj⟩
  let f : Fin b₁ → Fin b₁ := fun i => Classical.choose (hmatch i)
  have hspec (i : Fin b₁) : q (f i) = p i := Classical.choose_spec (hmatch i)
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      apply hp
      calc
        p i = q (f i) := (hspec i).symm
        _ = q (f j) := congrArg q hij
        _ = p j := hspec j
    · intro j
      have hj : q j ∈ (Finset.univ : Finset (Fin b₁)).val.map p := by
        rw [hrange]
        exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      rcases Multiset.mem_map.mp hj with ⟨i, _, hpi⟩
      refine ⟨i, ?_⟩
      apply hq
      calc
        q (f i) = p i := hspec i
        _ = q j := hpi
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro i
  exact hspec i
theorem history_pending_prime_nodup (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    (pendingPrimes ((H.before i).2.2 g)).Nodup := by
  have hlive := H.liveValues_nodup_of_distinct hH hd i
  exact (big_live_structure (H.before i) hlive.1 g).2.1
theorem actual_ghost_batch_injective (hH: H.Valid) (hd: H.DistinctBirths)
    (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective ((H.ghost i).2.2 g) := by
  classical
  intro h k he
  have htr := H.distinct_truncated hH hd
  let embed (j : Fin ((H.ghost i).2.1 g).val) : Fin H.birthBound :=
    ⟨j.val, lt_of_lt_of_le j.isLt (H.ghostBatch_le H.birthBound htr i g)⟩
  let addr (j : Fin ((H.ghost i).2.1 g).val) :
      Erdos821.S2Core.BirthAddress P (J + F.ell) n H.birthBound := .inr (.inr (i, g, embed j))
  have hperf (j : Fin ((H.ghost i).2.1 g).val) :
      H.addressPerformed H.birthBound (addr j) := by
    change (embed j).val < ((H.ghost i).2.1 g).val
    simp [embed]
  have hval (j : Fin ((H.ghost i).2.1 g).val) :
      H.addressValue H.birthBound (addr j) = ((H.ghost i).2.2 g j).val := by
    simp [addr, embed, Erdos821.S2Core.MemoryHistory.addressValue]
  have hinj := (H.distinctBirths_iff_addresses H.birthBound htr).mp hd
  have haddr := hinj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf h⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperf k⟩)
    ((hval h).trans ((congrArg Subtype.val he).trans (hval k).symm))
  have hsum := Sum.inr.inj haddr
  have htuple := Sum.inr.inj hsum
  have hpair := congrArg Prod.snd htuple
  have hembed := congrArg Prod.snd hpair
  apply Fin.ext
  simpa [embed] using congrArg Fin.val hembed
theorem canonical_ghost_batch_injective (Q: Erdos821.S2Core.ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup) :
    Function.Injective (Q.ghostBatchLabels S i g) := by
  intro h k he
  have hlist := (Q.ghostBirthPrimes S i g).nodup_toList
  have hget : (Q.ghostBirthPrimes S i g).toList.get
      ⟨h.val, by simp⟩ = (Q.ghostBirthPrimes S i g).toList.get
      ⟨k.val, by simp⟩ := by
    simpa [Erdos821.S2Core.ResiduePath.ghostBatchLabels] using congrArg Subtype.val he
  have hidx := (hlist.get_inj_iff).mp hget
  apply Fin.ext
  have hvalEq := congrArg
    (fun j : Fin (Q.ghostBirthPrimes S i g).toList.length => j.val) hidx
  simpa using hvalEq
theorem ghostChoice_reorder {M: ℕ} {s t: P.MemoryState M}
    (c d : Erdos821.S2Core.GhostChoice s t) (hc : Erdos821.S2Core.ghostChoiceValid c) (hd : Erdos821.S2Core.ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hic : ∀ g, Function.Injective (c.2.2 g))
    (hid : ∀ g, Function.Injective (d.2.2 g)) :
    ∃ sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)),
      c = reorderGhostChoice d sigma := by
  classical
  have hdelete := ghostChoice_deletions_eq c d hc hd hsrc hfc hfd
  have hcount : c.2.1 = d.2.1 := by
    funext g
    apply Fin.ext
    have hcCard := ghostChoiceValid_memory_card c hc g
    have hdCard := ghostChoiceValid_memory_card d hd g
    rw [hdelete] at hcCard
    omega
  have hbatch (g : P.BigGroup) :
      Erdos821.S2Core.zeroBirthBatch (c.2.2 g) = Erdos821.S2Core.zeroBirthBatch (d.2.2 g) := by
    have hsum := (hc g).2.trans ((hd g).2).symm
    rw [hdelete] at hsum
    exact add_left_cancel hsum
  have hrange (g : P.BigGroup) :
      (Finset.univ : Finset (Fin ((c.2.1 g).val))).val.map (c.2.2 g) =
        (Finset.univ : Finset (Fin ((d.2.1 g).val))).val.map (d.2.2 g) := by
    calc
      _ = ∑ h : Fin ((c.2.1 g).val), ({c.2.2 g h} : Multiset (P.Prime g.val)) :=
        (sum_singletons_eq_map Finset.univ (c.2.2 g)).symm
      _ = pendingPrimes (Erdos821.S2Core.zeroBirthBatch (c.2.2 g)) :=
        (pendingPrimes_birthBatch (c.2.2 g)).symm
      _ = pendingPrimes (Erdos821.S2Core.zeroBirthBatch (d.2.2 g)) :=
        congrArg (pendingPrimes (P := P)) (hbatch g)
      _ = ∑ h : Fin ((d.2.1 g).val), ({d.2.2 g h} : Multiset (P.Prime g.val)) :=
        pendingPrimes_birthBatch (d.2.2 g)
      _ = _ := sum_singletons_eq_map Finset.univ (d.2.2 g)
  have hperm (g : P.BigGroup) :
      ∃ sigma : Equiv.Perm (Fin ((d.2.1 g).val)),
        ∀ i, d.2.2 g (sigma i) =
          c.2.2 g (Fin.cast (congrArg Fin.val (congrFun hcount g)).symm i) :=
    batch_perm_of_map_eq (c.2.2 g) (d.2.2 g)
      (congrArg Fin.val (congrFun hcount g)) (hrange g) (hic g) (hid g)
  let sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)) :=
    fun g => Classical.choose (hperm g)
  have hsigma (g : P.BigGroup) :
      ∀ i, d.2.2 g (sigma g i) =
        c.2.2 g (Fin.cast (congrArg Fin.val (congrFun hcount g)).symm i) :=
    Classical.choose_spec (hperm g)
  refine ⟨sigma, ?_⟩
  rcases c with ⟨cDel, ⟨cCount, cBatch⟩⟩
  rcases d with ⟨dDel, ⟨dCount, dBatch⟩⟩
  cases hcount
  unfold reorderGhostChoice
  apply Prod.ext
  · exact hdelete
  · apply Sigma.ext
    · rfl
    · have hbatchEq : cBatch = fun g i => dBatch g (sigma g i) := by
        funext g i
        exact (hsigma g i).symm
      exact heq_of_eq hbatchEq
theorem ghostChoice_reorder_heq {M: ℕ} {s s' t t' : P.MemoryState M}
    (hs : s = s') (ht : t = t')
    (c : Erdos821.S2Core.GhostChoice s t) (d : Erdos821.S2Core.GhostChoice s' t')
    (hc : Erdos821.S2Core.ghostChoiceValid c) (hd : Erdos821.S2Core.ghostChoiceValid d)
    (hsrc : ∀ g : P.BigGroup, (pendingPrimes (s.2.2 g)).Nodup)
    (hfc : ∀ g h, c.2.2 g h ∉ pendingPrimes (s.2.2 g))
    (hfd : ∀ g h, d.2.2 g h ∉ pendingPrimes (s'.2.2 g))
    (hic : ∀ g, Function.Injective (c.2.2 g))
    (hid : ∀ g, Function.Injective (d.2.2 g)) :
    ∃ sigma : (g : P.BigGroup) → Equiv.Perm (Fin ((d.2.1 g).val)),
      HEq c (reorderGhostChoice d sigma) := by
  cases hs
  cases ht
  obtain ⟨sigma, he⟩ := ghostChoice_reorder c d hc hd hsrc hfc hfd hic hid
  exact ⟨sigma, heq_of_eq he⟩
theorem reconstructed_ghost_reorder_exists (hH: H.Valid) (hd: H.DistinctBirths)
    (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g) :
    ∃ sigma : (H.toResiduePath.reconstructedHistory S hS (H.before 0).1).BatchOrders,
      ∀ i, HEq (H.ghost i)
        (reorderGhostChoice
          ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).ghost i) (sigma i)) := by
  classical
  let Q := H.toResiduePath
  let K := Q.reconstructedHistory S hS (H.before 0).1
  have hghost (i : Fin (n + 1)) :
      ∃ sigma : (g : P.BigGroup) →
          Equiv.Perm (Fin ((K.ghost i).2.1 g).val),
        HEq (H.ghost i) (reorderGhostChoice (K.ghost i) sigma) := by
    have hbefore := reconstructed_before_eq (H := H) hH S hS hm i
    have hafter := reconstructed_after_eq (H := H) hH S hS hm i
    have hsrc : ∀ g : P.BigGroup, (pendingPrimes ((H.before i).2.2 g)).Nodup :=
      fun g => history_pending_prime_nodup (H := H) hH hd i g
    have hfc : ∀ g h, (H.ghost i).2.2 g h ∉ pendingPrimes ((H.before i).2.2 g) :=
      fun g h => actual_ghost_birth_not_before (H := H) hH hd i g h
    have hfd : ∀ g h, (K.ghost i).2.2 g h ∉ pendingPrimes ((K.before i).2.2 g) := by
      intro g h
      have hpBirth : Q.ghostBatchLabels S i g h ∈ Q.ghostBirthPrimes S i g := by
        have hget : Q.ghostBatchLabels S i g h ∈
            List.ofFn (Q.ghostBatchLabels S i g) :=
          List.mem_ofFn.mpr ⟨h, rfl⟩
        rw [Q.ghostBatchLabels_enumeration] at hget
        exact Finset.mem_toList.mp hget
      change Q.ghostBatchLabels S i g h ∉ pendingPrimes (Q.memoryBefore S i g)
      exact canonical_ghost_birth_not_before Q S i g _ hpBirth
    obtain ⟨sigma, hEq⟩ := ghostChoice_reorder_heq hbefore.symm hafter.symm
      (H.ghost i) (K.ghost i)
      ((hH.2.2.1 i).2.2) (Q.reconstructedGhostChoice_valid S hS (H.before 0).1 i)
      hsrc hfc hfd
      (fun g => actual_ghost_batch_injective (H := H) hH hd i g)
      (fun g => canonical_ghost_batch_injective Q S i g)
    exact ⟨sigma, hEq⟩
  let sigma : K.BatchOrders := fun i => Classical.choose (hghost i)
  refine ⟨sigma, ?_⟩
  intro i
  exact Classical.choose_spec (hghost i)
theorem memoryHistory_eq_of_fields {H K: Erdos821.S2Core.MemoryHistory A n}
    (hbefore : H.before = K.before) (hafter : H.after = K.after)
    (hghost : ∀ i, HEq (H.ghost i) (K.ghost i))
    (hedge : ∀ i, HEq (H.edge i) (K.edge i)) : H = K := by
  cases H with
  | mk before after ghost edge =>
    cases K with
    | mk before' after' ghost' edge' =>
      have hbefore' : before = before' := hbefore
      have hafter' : after = after' := hafter
      subst before'
      subst after'
      have hghost' : ghost = ghost' := funext fun i => eq_of_heq (hghost i)
      subst ghost'
      have hedge' : edge = edge' := funext fun i => eq_of_heq (hedge i)
      subst edge'
      rfl
theorem pendingPrimes_delete_le {g: P.Group} (z: P.Memory g)
    (B : Finset (Fin z.card)) :
    pendingPrimes (Erdos821.S2Core.deleteMemoryIndices z B) ≤ pendingPrimes z := by
  calc
    _ ≤ pendingPrimes (Erdos821.S2Core.deleteMemoryIndices z B) +
        B.val.map (fun k => (Erdos821.S2Core.memoryEntry z k).1) := Multiset.le_add_right _ _
    _ = pendingPrimes z := (pendingPrimes_delete_add z B).symm
theorem activePrimes_mem_of_index {M: ℕ} (a: P.Labels M)
    (g : P.Group) (i : Fin M) : a g i ∈ activePrimes a g := by
  simp [activePrimes]
theorem slotPrimes_mem_iff {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) (p : P.Prime g) :
    p ∈ slotPrimes a B ↔ ∃ i, i ∈ B ∧ a i = p := by
  rw [slotPrimes_eq_val_map]
  simp only [Multiset.mem_map, Finset.mem_val]
theorem pendingBefore_iff_pendingPrimes (Q: Erdos821.S2Core.ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (z : P.Memory g.val)
    (hmem : Q.memoryBefore S i g = z) :
    Q.pendingBefore g p (S g p) i ↔ p ∈ pendingPrimes z := by
  constructor
  · intro hp
    have hpFin : p ∈ Q.pendingBeforePrimes S i g := by
      simpa [Erdos821.S2Core.ResiduePath.pendingBeforePrimes] using hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryBefore S i g) := by
      rw [Q.pendingPrimes_memoryBefore]
      exact Finset.mem_val.mpr hpFin
    rw [hmem] at hpCanon
    exact hpCanon
  · intro hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryBefore S i g) := by
      rw [hmem]
      exact hp
    rw [Q.pendingPrimes_memoryBefore] at hpCanon
    have hpFin := Finset.mem_val.mp hpCanon
    simpa [Erdos821.S2Core.ResiduePath.pendingBeforePrimes] using hpFin
theorem pendingAfter_iff_pendingPrimes (Q: Erdos821.S2Core.ResiduePath A n)
    (S : LifespanAssignment P n) (i : Fin (n + 1)) (g : P.BigGroup)
    (p : P.Prime g.val) (z : P.Memory g.val)
    (hmem : Q.memoryAfter S i g = z) :
    Q.pendingAfter g p (S g p) i ↔ p ∈ pendingPrimes z := by
  constructor
  · intro hp
    have hpFin : p ∈ Q.pendingAfterPrimes S i g := by
      simpa [Erdos821.S2Core.ResiduePath.pendingAfterPrimes] using hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryAfter S i g) := by
      rw [Q.pendingPrimes_memoryAfter]
      exact Finset.mem_val.mpr hpFin
    rw [hmem] at hpCanon
    exact hpCanon
  · intro hp
    have hpCanon : p ∈ pendingPrimes (Q.memoryAfter S i g) := by
      rw [hmem]
      exact hp
    rw [Q.pendingPrimes_memoryAfter] at hpCanon
    have hpFin := Finset.mem_val.mp hpCanon
    simpa [Erdos821.S2Core.ResiduePath.pendingAfterPrimes] using hpFin
theorem history_edge_pending_primes_eq (hH: H.Valid) (i: Fin n) (g: P.BigGroup) :
    pendingPrimes ((H.before i.succ).2.2 g) =
      pendingPrimes (Erdos821.S2Core.deleteMemoryIndices ((H.after i.castSucc).2.2 g)
        (Erdos821.S2Core.retrievedIndices (H.edge i).2.2.2.2 g)) +
        slotPrimes ((Erdos821.S2Core.permuteActive (H.edge i).1 (H.after i.castSucc)).2.1 g.val)
          ((H.edge i).2.2.2.2.1 g) := by
  have hraw : Erdos821.S2Core.rawEdgeValid A (A.pattern (H.edge i).2.2.1) (Erdos821.S2Core.edgeForward i)
      (H.edge i).2.2.2.1 (Erdos821.S2Core.permuteActive (H.edge i).1 (H.after i.castSucc))
      (Erdos821.S2Core.permuteActive (H.edge i).2.1 (H.before i.succ)) (H.edge i).2.2.2.2 :=
    (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, _, hgroups⟩ := hraw
  obtain ⟨_, _, _, _, hmem⟩ := hgroups g
  simp only [Erdos821.S2Core.permuteActive] at hmem
  have hp := congrArg (pendingPrimes (P := P) (g := g.val)) hmem
  rw [pendingPrimes_translate, pendingPrimes_add, pendingPrimes_stored] at hp
  exact hp
theorem history_edge_store_slots_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (S : LifespanAssignment P n)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    (H.edge i).2.2.2.2.1 = H.toResiduePath.storeSlots S i := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := Erdos821.S2Core.permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := Erdos821.S2Core.permuteActive (H.edge i).2.1 (H.before i.succ)
  have hsourceLabels : source.2.1 = Q.source i := by
    change P.act (H.edge i).1 (H.after i.castSucc).2.1 =
      P.act (H.edge i).1 (H.before i.castSucc).2.1
    exact congrArg (P.act (H.edge i).1) ((hH.2.2.1 i.castSucc).2.1).symm
  have hraw : Erdos821.S2Core.rawEdgeValid A (A.pattern (H.edge i).2.2.1) (Erdos821.S2Core.edgeForward i)
      (H.edge i).2.2.2.1 source target c := by
    simpa [source, target, c] using (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, _, hgroups⟩ := hraw
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hPrimeUpdate := history_edge_pending_primes_eq (H := H) hH i
  rw [hsourceLabels] at hPrimeUpdate
  apply funext
  intro g
  obtain ⟨hStoreAllowed, _, _, _, _⟩ := hgroups g
  have hSourceStruct := big_live_structure source hLiveSource g
  have hSourceDisjoint :
      Disjoint (activePrimes (Q.source i) g.val) (pendingPrimes (source.2.2 g)) := by
    rw [← hsourceLabels]
    exact hSourceStruct.2.2
  have hSourceInj : Function.Injective (Q.source i g.val) := by
    intro k l he
    apply hSourceStruct.1
    simpa [hsourceLabels] using he
  apply Finset.ext
  intro j
  have hStoreActual : j ∈ c.1 g ↔
      Q.source i g.val j ∈ pendingPrimes ((H.before i.succ).2.2 g) := by
    constructor
    · intro hj
      rw [hPrimeUpdate g]
      exact Multiset.mem_add.mpr (Or.inr
        ((slotPrimes_mem_iff (Q.source i g.val) (c.1 g) _).2 ⟨j, hj, rfl⟩))
    · intro hp
      rw [hPrimeUpdate g] at hp
      rcases Multiset.mem_add.mp hp with hpDel | hpStore
      · have hpOld : (Q.source i g.val j) ∈ pendingPrimes ((H.after i.castSucc).2.2 g) :=
          Multiset.mem_of_le (pendingPrimes_delete_le ((H.after i.castSucc).2.2 g)
            (Erdos821.S2Core.retrievedIndices c g)) hpDel
        have hpActive : Q.source i g.val j ∈ activePrimes (Q.source i) g.val :=
          activePrimes_mem_of_index (Q.source i) g.val j
        have hNoMem := (Multiset.disjoint_left.mp hSourceDisjoint hpActive)
        exact False.elim (hNoMem hpOld)
      · obtain ⟨k, hk, hEq⟩ :=
          (slotPrimes_mem_iff (Q.source i g.val) (c.1 g) (Q.source i g.val j)).mp hpStore
        have hkj : k = j := hSourceInj hEq
        subst k
        exact hk
  have hPend := pendingBefore_iff_pendingPrimes Q S i.succ g
    (Q.source i g.val j) ((H.before i.succ).2.2 g) (hm i.succ g).1
  change j ∈ c.1 g ↔ j ∈ Q.storeSlots S i g
  rw [Erdos821.S2Core.ResiduePath.storeSlots, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨(hStoreAllowed j hj).1, ?_⟩
    exact hPend.mpr (hStoreActual.mp hj)
  · rintro ⟨hshared, hpending⟩
    exact hStoreActual.mpr (hPend.mp hpending)
theorem history_edge_promotion_slots_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (S : LifespanAssignment P n)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    (H.edge i).2.2.2.2.2.1 = H.toResiduePath.promotionSlots S i := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := Erdos821.S2Core.permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := Erdos821.S2Core.permuteActive (H.edge i).2.1 (H.before i.succ)
  have hsourceLabels : source.2.1 = Q.source i := by
    change P.act (H.edge i).1 (H.after i.castSucc).2.1 =
      P.act (H.edge i).1 (H.before i.castSucc).2.1
    exact congrArg (P.act (H.edge i).1) ((hH.2.2.1 i.castSucc).2.1).symm
  have htargetLabels : target.2.1 = Q.target i := rfl
  have hraw : Erdos821.S2Core.rawEdgeValid A (A.pattern (H.edge i).2.2.1) (Erdos821.S2Core.edgeForward i)
      (H.edge i).2.2.2.1 source target c := by
    simpa [source, target, c] using (hH.2.2.2 i).1
  obtain ⟨_, _, hcompat, _, _, hgroups⟩ := hraw
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hLiveTarget : (liveValues target).Nodup := by
    rw [show liveValues target = liveValues (H.before i.succ) from by
      simp [target, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.succ).1
  have hPrimeUpdate := history_edge_pending_primes_eq (H := H) hH i
  rw [hsourceLabels] at hPrimeUpdate
  have hPrimeUpdate' (g : P.BigGroup) :
      pendingPrimes (target.2.2 g) =
        pendingPrimes (Erdos821.S2Core.deleteMemoryIndices (source.2.2 g) (Erdos821.S2Core.retrievedIndices c g)) +
          slotPrimes (Q.source i g.val) (c.1 g) := by
    simpa [source, target, c, Erdos821.S2Core.permuteActive] using hPrimeUpdate g
  apply funext
  intro g
  obtain ⟨_, hPromotionAllowed, _, hRet, _⟩ := hgroups g
  have hSourceStruct := big_live_structure source hLiveSource g
  have hTargetStruct := big_live_structure target hLiveTarget g
  have hSourceInj : Function.Injective (Q.source i g.val) := by
    intro j k hEq
    apply hSourceStruct.1
    simpa [hsourceLabels] using hEq
  have hTargetInj : Function.Injective (Q.target i g.val) := by
    intro j k hEq
    apply hTargetStruct.1
    simpa [htargetLabels] using hEq
  have hSourceDisjoint :
      Disjoint (activePrimes (Q.source i) g.val) (pendingPrimes (source.2.2 g)) := by
    rw [← hsourceLabels]
    exact hSourceStruct.2.2
  have hTargetDisjoint :
      Disjoint (activePrimes (Q.target i) g.val) (pendingPrimes (target.2.2 g)) := by
    rw [← htargetLabels]
    exact hTargetStruct.2.2
  have hPromActual (j : Fin (J + F.ell)) :
      j ∈ c.2.1 g ↔ Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) := by
    constructor
    · intro hj
      let u : {k : Fin (J + F.ell) // k ∈ c.2.1 g} := ⟨j, hj⟩
      have hEntry := (hRet u).1
      have hEntryMem := memoryEntry_mem (source.2.2 g) (c.2.2 g u)
      have hPrimeMem : (Erdos821.S2Core.memoryEntry (source.2.2 g) (c.2.2 g u)).1 ∈
          pendingPrimes (source.2.2 g) :=
        Multiset.mem_map.mpr ⟨_, hEntryMem, rfl⟩
      rw [hEntry, htargetLabels] at hPrimeMem
      simpa [source, Erdos821.S2Core.permuteActive] using hPrimeMem
    · intro hp
      have hpSource : Q.target i g.val j ∈ pendingPrimes (source.2.2 g) := by
        simpa [source, Erdos821.S2Core.permuteActive] using hp
      have hUnshared : ¬ (A.pattern (H.edge i).2.2.1).shared g.val j := by
        intro hs
        have hsame : Q.source i g.val j = Q.target i g.val j := by
          calc
            _ = source.2.1 g.val j := (congrFun (congrFun hsourceLabels g.val) j).symm
            _ = target.2.1 g.val j := hcompat g.val j hs
            _ = _ := congrFun (congrFun htargetLabels g.val) j
        have hpSource : Q.source i g.val j ∈ pendingPrimes ((source.2.2 g)) := by
          rw [hsame]
          exact hpSource
        have hpActive : Q.source i g.val j ∈ activePrimes (Q.source i) g.val :=
          activePrimes_mem_of_index (Q.source i) g.val j
        exact (Multiset.disjoint_left.mp hSourceDisjoint hpActive) hpSource
      obtain ⟨k, hEntryPrime⟩ :=
        (pendingPrime_mem_iff (source.2.2 g) (Q.target i g.val j)).mp hpSource
      have hkRetrieved : k ∈ Erdos821.S2Core.retrievedIndices c g := by
        by_contra hk
        have hEntryDelete : Erdos821.S2Core.memoryEntry ((source.2.2 g)) k ∈
            Erdos821.S2Core.deleteMemoryIndices (source.2.2 g) (Erdos821.S2Core.retrievedIndices c g) :=
          (memoryEntry_mem_delete_iff ((source.2.2 g)) (Erdos821.S2Core.retrievedIndices c g)
            hSourceStruct.2.1 k).2 hk
        have hpDelete : (Erdos821.S2Core.memoryEntry ((source.2.2 g)) k).1 ∈
            pendingPrimes (Erdos821.S2Core.deleteMemoryIndices (source.2.2 g) (Erdos821.S2Core.retrievedIndices c g)) :=
          Multiset.mem_map.mpr ⟨_, hEntryDelete, rfl⟩
        have hpTarget : Q.target i g.val j ∈ pendingPrimes (target.2.2 g) := by
          rw [hPrimeUpdate' g]
          exact Multiset.mem_add.mpr (Or.inl (by simpa [hEntryPrime] using hpDelete))
        have hpTargetActive : Q.target i g.val j ∈ activePrimes (Q.target i) g.val :=
          activePrimes_mem_of_index (Q.target i) g.val j
        exact (Multiset.disjoint_left.mp hTargetDisjoint hpTargetActive) hpTarget
      change k ∈ Finset.univ.image (c.2.2 g) at hkRetrieved
      rcases Finset.mem_image.mp hkRetrieved with ⟨u, _, hidx⟩
      have hTargetEq : Q.target i g.val u.val = Q.target i g.val j := by
        calc
          _ = target.2.1 g.val u.val := (congrFun (congrFun htargetLabels g.val) u.val).symm
          _ = (Erdos821.S2Core.memoryEntry ((source.2.2 g)) (c.2.2 g u)).1 := by
            exact (hRet u).1.symm
          _ = (Erdos821.S2Core.memoryEntry ((source.2.2 g)) k).1 :=
            congrArg (fun a => (Erdos821.S2Core.memoryEntry ((source.2.2 g)) a).1) hidx
          _ = Q.target i g.val j := hEntryPrime
      have huEq : u.val = j := hTargetInj hTargetEq
      simpa [huEq] using u.property
  apply Finset.ext
  intro j
  have hPendJ := pendingAfter_iff_pendingPrimes Q S i.castSucc g
    (Q.target i g.val j) ((H.after i.castSucc).2.2 g) (hm i.castSucc g).2
  have hPendFin : Q.target i g.val j ∈ Q.pendingAfterPrimes S i.castSucc g ↔
      Q.target i g.val j ∈ pendingPrimes ((H.after i.castSucc).2.2 g) := by
    exact Iff.trans (by simp [Erdos821.S2Core.ResiduePath.pendingAfterPrimes]) hPendJ
  change j ∈ c.2.1 g ↔ j ∈ Q.promotionSlots S i g
  rw [Erdos821.S2Core.ResiduePath.promotionSlots, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨(hPromotionAllowed j hj), ?_⟩
    exact hPendFin.mpr (hPromActual j |>.mp hj)
  · rintro ⟨_, hpending⟩
    exact hPromActual j |>.mpr (hPendFin.mp hpending)
theorem memoryEntry_cast_eq {g: P.Group} {z w: P.Memory g} (h: z = w)
    (i : Fin z.card) :
    Erdos821.S2Core.memoryEntry w (Fin.cast (congrArg Multiset.card h) i) = Erdos821.S2Core.memoryEntry z i := by
  cases h
  rfl
theorem history_edge_promotion_index_eq (hH: H.Valid) (hd: H.DistinctBirths)
    (S : LifespanAssignment P n)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (hProm : ∀ i, (H.edge i).2.2.2.2.2.1 = H.toResiduePath.promotionSlots S i)
    (i : Fin n) (g : P.BigGroup)
    (j : {j : Fin (J + F.ell) // j ∈ (H.edge i).2.2.2.2.2.1 g}) :
    (H.edge i).2.2.2.2.2.2 g j =
      Fin.cast (congrArg Multiset.card (hm i.castSucc g).2)
        (H.toResiduePath.promotionIndex S i g ⟨j.val, by
          rw [← congrFun (hProm i) g]
          exact j.property⟩) := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let source := Erdos821.S2Core.permuteActive (H.edge i).1 (H.after i.castSucc)
  let target := Erdos821.S2Core.permuteActive (H.edge i).2.1 (H.before i.succ)
  have htargetLabels : target.2.1 = Q.target i := rfl
  have hraw : Erdos821.S2Core.rawEdgeValid A (A.pattern (H.edge i).2.2.1) (Erdos821.S2Core.edgeForward i)
      (H.edge i).2.2.2.1 source target c := by
    simpa [source, target, c] using (hH.2.2.2 i).1
  obtain ⟨_, _, _, _, _, hgroups⟩ := hraw
  obtain ⟨_, _, _, hRet, _⟩ := hgroups g
  have hLiveSource : (liveValues source).Nodup := by
    rw [show liveValues source = liveValues (H.after i.castSucc) from by
      simp [source, liveValues_permActive]]
    exact (H.liveValues_nodup_of_distinct hH hd i.castSucc).2
  have hSourceStruct := big_live_structure source hLiveSource g
  have hjCan : j.val ∈ Q.promotionSlots S i g := by
    rw [← congrFun (hProm i) g]
    exact j.property
  let jCan : {k : Fin (J + F.ell) // k ∈ Q.promotionSlots S i g} :=
    ⟨j.val, hjCan⟩
  have hPrimeEq :
      (Erdos821.S2Core.memoryEntry ((H.after i.castSucc).2.2 g) (c.2.2 g j)).1 =
        (Erdos821.S2Core.memoryEntry ((H.after i.castSucc).2.2 g)
          (Fin.cast (congrArg Multiset.card (hm i.castSucc g).2)
            (Q.promotionIndex S i g jCan))).1 := by
    calc
      _ = Q.target i g.val j.val := by
        simpa [source, target, c, htargetLabels, Erdos821.S2Core.permuteActive, Q,
          Erdos821.S2Core.MemoryHistory.toResiduePath, Erdos821.S2Core.ResiduePath.target] using (hRet j).1
      _ = (Erdos821.S2Core.memoryEntry (Q.memoryAfter S i.castSucc g)
          (Q.promotionIndex S i g jCan)).1 :=
        (Q.promotionIndex_spec S i g jCan).symm
      _ = _ := by
        rw [memoryEntry_cast_eq (hm i.castSucc g).2 (Q.promotionIndex S i g jCan)]
  exact memoryEntry_prime_injective ((H.after i.castSucc).2.2 g)
    hSourceStruct.2.1 hPrimeEq
def finsetSubtypeCast {α: Type*} {s t: Finset α} (h: s = t)
    (x : {x // x ∈ s}) : {x // x ∈ t} := ⟨x.val, h ▸ x.property⟩
theorem transferChoice_heq_of_components {M: ℕ}
    {s s' : P.MemoryState M} (c : Erdos821.S2Core.TransferChoice s) (d : Erdos821.S2Core.TransferChoice s')
    (hMem : s.2.2 = s'.2.2) (hStore : c.1 = d.1) (hProm : c.2.1 = d.2.1)
    (hIndex : ∀ g (j : {j : Fin M // j ∈ c.2.1 g}),
      c.2.2 g j = Fin.cast (congrArg Multiset.card (congrFun hMem g)).symm
        (d.2.2 g (finsetSubtypeCast (congrFun hProm g) j))) : HEq c d := by
  rcases s with ⟨sSmall, sLabels, sMem⟩
  rcases s' with ⟨sSmall', sLabels', sMem'⟩
  rcases c with ⟨cStore, ⟨cPromotion, cIndex⟩⟩
  rcases d with ⟨dStore, ⟨dPromotion, dIndex⟩⟩
  cases hStore
  cases hProm
  cases hMem
  have hindex : cIndex = dIndex := by
    funext g j
    simpa [finsetSubtypeCast] using hIndex g j
  let IndexFamily : ((g : P.BigGroup) → Finset (Fin M)) → Type := fun B =>
    (g : P.BigGroup) → (j : {j : Fin M // j ∈ B g}) → Fin (sMem g).card
  have hmiddle : (Sigma.mk cPromotion cIndex : Sigma IndexFamily) =
      Sigma.mk cPromotion dIndex := by
    rw [hindex]
  have hchoice : (Prod.mk cStore (Sigma.mk cPromotion cIndex) :
      Erdos821.S2Core.TransferChoice (sSmall, sLabels, sMem)) =
      Prod.mk cStore (Sigma.mk cPromotion dIndex) := congrArg (Prod.mk cStore) hmiddle
  exact heq_of_eq hchoice
theorem history_edge_transfer_choice_heq (hH: H.Valid) (hd: H.DistinctBirths)
    (S : LifespanAssignment P n)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    HEq (H.edge i).2.2.2.2
      (H.toResiduePath.reconstructedTransferChoice S (H.before 0).1 i) := by
  classical
  let Q := H.toResiduePath
  let c := (H.edge i).2.2.2.2
  let d := Q.reconstructedTransferChoice S (H.before 0).1 i
  have hStore := history_edge_store_slots_eq (H := H) hH hd S hm i
  have hPromAll : ∀ e, (H.edge e).2.2.2.2.2.1 = Q.promotionSlots S e :=
    fun e => history_edge_promotion_slots_eq (H := H) hH hd S hm e
  have hProm := hPromAll i
  have hSourceMem : ((H.after i.castSucc).2.2) = (Q.memoryAfter S i.castSucc) := by
    funext g
    exact (hm i.castSucc g).2.symm
  have hIndex (g : P.BigGroup) (j : {j : Fin (J + F.ell) // j ∈ c.2.1 g}) :
      c.2.2 g j =
        Fin.cast (congrArg Multiset.card (congrFun hSourceMem g)).symm
          (d.2.2 g (finsetSubtypeCast (congrFun hProm g) j)) := by
    have he := history_edge_promotion_index_eq (H := H) hH hd S hm hPromAll i g j
    simpa [Q, c, d, Erdos821.S2Core.ResiduePath.reconstructedTransferChoice, finsetSubtypeCast] using he
  exact transferChoice_heq_of_components c d hSourceMem hStore hProm hIndex
universe u v
theorem prod_heq_of_components {α α' : Type u} {β β' : Type v}
    (a : α) (b : β) (a' : α') (b' : β')
    (ha : HEq a a') (hb : HEq b b') : HEq (a, b) (a', b') := by
  cases ha
  cases hb
  rfl
theorem edgeChoice_heq_of_fields {s s' : P.MemoryState (J + F.ell)}
    (e : Erdos821.S2Core.EdgeChoice A s) (f : Erdos821.S2Core.EdgeChoice A s')
    (hsource : e.1 = f.1) (htarget : e.2.1 = f.2.1)
    (hpattern : e.2.2.1 = f.2.2.1) (hfree : e.2.2.2.1 = f.2.2.2.1)
    (htransfer : HEq e.2.2.2.2 f.2.2.2.2) : HEq e f :=
  prod_heq_of_components _ _ _ _ (heq_of_eq hsource)
    (prod_heq_of_components _ _ _ _ (heq_of_eq htarget)
      (prod_heq_of_components _ _ _ _ (heq_of_eq hpattern)
        (prod_heq_of_components _ _ _ _ (heq_of_eq hfree) htransfer)))
theorem history_edge_choice_heq (hH: H.Valid) (hd: H.DistinctBirths)
    (S : LifespanAssignment P n) (hS : H.toResiduePath.lifespanValid S)
    (hm : ∀ i g, H.toResiduePath.memoryBefore S i g = (H.before i).2.2 g ∧
      H.toResiduePath.memoryAfter S i g = (H.after i).2.2 g)
    (i : Fin n) :
    HEq (H.edge i)
      ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).edge i) := by
  have htransfer := history_edge_transfer_choice_heq (H := H) hH hd S hm i
  exact edgeChoice_heq_of_fields (H.edge i)
    ((H.toResiduePath.reconstructedHistory S hS (H.before 0).1).edge i)
    rfl rfl rfl rfl htransfer
theorem HistoryReconstructionTask_proof: HistoryReconstructionTask := by
  classical
  intro hClass hAnchor F P J m n A H hn hH hd hk
  let Q := H.toResiduePath
  obtain ⟨S, hS, hm⟩ := hClass hAnchor F P J m n A H hH hd
  have hy := initial_small_compatible (H := H) hn hH
  let K := Q.reconstructedHistory S hS (H.before 0).1
  have hbefore : K.before = H.before := funext fun i =>
    reconstructed_before_eq (H := H) hH S hS hm i
  have hafter : K.after = H.after := funext fun i =>
    reconstructed_after_eq (H := H) hH S hS hm i
  obtain ⟨sigma, hGhost⟩ :=
    reconstructed_ghost_reorder_exists (H := H) hH hd S hS hm
  let K' := K.reorderBatches sigma
  have hbefore' : H.before = K'.before := by
    simpa [K', Erdos821.S2Core.MemoryHistory.reorderBatches] using hbefore.symm
  have hafter' : H.after = K'.after := by
    simpa [K', Erdos821.S2Core.MemoryHistory.reorderBatches] using hafter.symm
  have hghost' : ∀ i, HEq (H.ghost i) (K'.ghost i) := by
    intro i
    simpa [K', Erdos821.S2Core.MemoryHistory.reorderBatches] using hGhost i
  have hedge' : ∀ i, HEq (H.edge i) (K'.edge i) := by
    intro i
    simpa [K', Erdos821.S2Core.MemoryHistory.reorderBatches] using
      (history_edge_choice_heq (H := H) hH hd S hS hm i)
  refine ⟨S, hS, hy, ⟨sigma, ?_⟩⟩
  exact memoryHistory_eq_of_fields hbefore' hafter' hghost' hedge'
end Erdos821.S2Hist
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.S2Resid
open Erdos821.Blueprint.Graph
variable (P: PrimeGroups)
theorem sum_pi_prod {ι: Type*} [Fintype ι] [DecidableEq ι] {α: ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    (∑ x : (i : ι) → α i, ∏ i, f i (x i)) = ∏ i, ∑ a : α i, f i a := by
  classical
  simpa using
    (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (α i))) f).symm
theorem uniform_pi_average {ι: Type*} [Fintype ι] [DecidableEq ι] {α: ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℝ) :
    (Fintype.card ((i : ι) → α i) : ℝ)⁻¹ *
        ∑ x : (i : ι) → α i, ∏ i, f i (x i) =
      ∏ i, ((Fintype.card (α i) : ℝ)⁻¹ * ∑ a : α i, f i a) := by
  classical
  rw [sum_pi_prod, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib,
    Finset.prod_mul_distrib]
theorem uniform_product_average {α β: Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → ℝ) (g : β → ℝ) :
    (Fintype.card (α × β) : ℝ)⁻¹ *
        ∑ z : α × β, f z.1 * g z.2 =
      ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a) *
        ((Fintype.card β : ℝ)⁻¹ * ∑ b : β, g b) := by
  classical
  have hcardA : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hcardB : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ‹Nonempty β›
  have hsum :
      (∑ z : α × β, f z.1 * g z.2) =
        (∑ a : α, f a) * ∑ b : β, g b := by
    calc
      (∑ z : α × β, f z.1 * g z.2) =
          ∑ a : α, ∑ b : β, f a * g b := by
        rw [Fintype.sum_prod_type]
      _ = ∑ a : α, f a * ∑ b : β, g b := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [← Finset.mul_sum]
      _ = (∑ a : α, f a) * ∑ b : β, g b := by
        rw [← Finset.sum_mul]
  rw [Fintype.card_prod, Nat.cast_mul, hsum]
  have hA : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcardA)
  have hB : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hcardB)
  field_simp [hA, hB]
theorem edge_product_formula (n: ℕ) (f: Fin (n + 2) → ℝ) :
    (∏ e : Fin (n + 1), f e.castSucc * f e.succ) =
      f 0 * f (Fin.last (n + 1)) * ∏ i : Fin n, f i.succ.castSucc ^ 2 := by
  induction n with
  | zero => simp [Finset.univ_eq_empty]
  | succ n ih =>
    have htail :
        (∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ) =
          f 1 * f (Fin.last (n + 2)) *
            ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2 := by
      have h := ih (fun i : Fin (n + 2) => f i.succ)
      calc
        (∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ) =
            ∏ e : Fin (n + 1), f e.castSucc.succ * f e.succ.succ := by
          apply Finset.prod_congr rfl
          intro e he
          congr 1
        _ = f 1 * f (Fin.last (n + 2)) *
              ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2 := by
          simpa only [Fin.succ_zero_eq_one, Fin.succ_last] using h
    calc
      (∏ e : Fin (n + 2), f e.castSucc * f e.succ) =
          (f 0 * f 1) *
            ∏ e : Fin (n + 1), f e.succ.castSucc * f e.succ.succ := by
        rw [Fin.prod_univ_succ]
        simp
      _ = (f 0 * f 1) *
            (f 1 * f (Fin.last (n + 2)) *
              ∏ i : Fin n, f (i.succ.castSucc).succ ^ 2) := by
        rw [htail]
      _ = f 0 * f (Fin.last (n + 2)) *
            ∏ i : Fin (n + 1), f i.succ.castSucc ^ 2 := by
        rw [Fin.prod_univ_succ]
        have hOne : (Fin.succ (0 : Fin (n + 1))).castSucc =
            Fin.succ (0 : Fin (n + 2)) := by
          apply Fin.ext
          rfl
        have hidx (i : Fin n) : i.succ.castSucc.succ = i.succ.succ.castSucc := by
          apply Fin.ext
          rfl
        have hprod :
            (∏ i : Fin n, f i.succ.castSucc.succ ^ 2) =
              ∏ i : Fin n, f i.succ.succ.castSucc ^ 2 := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [hidx i]
        rw [hOne, hprod]
        simp only [Fin.succ_zero_eq_one]
        ring_nf
theorem zmod_finEquiv_val {p: ℕ} [NeZero p] (z: Fin p) :
    ZMod.finEquiv p z = (z.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 z
  | succ n => exact (Fin.cast_val_eq_self z).symm
def pointResidueFactor {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : ℕ) (r : ZMod p) : ℝ :=
  ∏ i : Fin (n + 1),
    if p ∈ active i then (if r + (h i : ZMod p) = 0 then 1 else 0)
    else if r + (h i : ZMod p) = 0 then q i else 1
def onePrimePointFactor {n p: ℕ} (eta: Fin n → ℝ)
    (h : Fin n → ZMod p) (active : Finset (Fin n)) (r : ZMod p) : ℝ :=
  ∏ i : Fin n,
    if i ∈ active then (if r + h i = 0 then 1 else 0)
    else 1 - eta i * (if r + h i = 0 then 1 else 0)
theorem pointResidueFactor_fin {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    {p : ℕ} [NeZero p] (z : Fin p) :
    pointResidueFactor q h active p (ZMod.finEquiv p z) =
      ∏ i : Fin (n + 1),
        if p ∈ active i then (if (p : ℤ) ∣ (z.val : ℤ) + h i then 1 else 0)
        else if (p : ℤ) ∣ (z.val : ℤ) + h i then q i else 1 := by
  classical
  unfold pointResidueFactor
  apply Finset.prod_congr rfl
  intro i hi
  have hcast : ((z.val : ℤ) + h i : ZMod p) =
      (z.val : ZMod p) + (h i : ZMod p) := by
    simp [Int.cast_natCast]
  have hhit : ZMod.finEquiv p z + (h i : ZMod p) = 0 ↔
      (p : ℤ) ∣ (z.val : ℤ) + h i := by
    rw [zmod_finEquiv_val, ← hcast]
    simpa only [Int.cast_add] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) + h i) p)
  by_cases ha : p ∈ active i <;> simp [ha, hhit]
def globalPrime (g: P.Group) (p: P.Prime g): P.GroupPrime :=
  ⟨p.val, by
    change p.val ∈ Finset.univ.biUnion P.primes
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, p.property⟩⟩
noncomputable def groupOfPrime (p : P.GroupPrime) : P.Group := by
  classical
  let hp : ∃ g : P.Group, p.val ∈ P.primes g := by
    rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hg⟩
    exact ⟨g, hg⟩
  exact Classical.choose hp
theorem groupOfPrime_spec (p: P.GroupPrime) :
    p.val ∈ P.primes (groupOfPrime P p) := by
  classical
  exact Classical.choose_spec (show ∃ g : P.Group, p.val ∈ P.primes g from by
    rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hg⟩
    exact ⟨g, hg⟩)
theorem groupOfPrime_eq (p: P.GroupPrime) (g: P.Group) (hp: p.val ∈ P.primes g) :
    groupOfPrime P p = g := by
  classical
  by_contra hne
  have hd := P.disjoint (groupOfPrime P p) g hne
  exact (Finset.disjoint_left.mp hd) (groupOfPrime_spec P p) hp
noncomputable def groupPrimeEquiv : P.GroupPrime ≃ Σ g : P.Group, P.Prime g where
  toFun p := ⟨groupOfPrime P p, ⟨p.val, groupOfPrime_spec P p⟩⟩
  invFun gp := globalPrime P gp.1 gp.2
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv gp := by
    rcases gp with ⟨g, p⟩
    let q : P.GroupPrime := globalPrime P g p
    have hg : groupOfPrime P q = g := groupOfPrime_eq P q g p.property
    apply Sigma.mk.inj_iff.mpr
    refine ⟨hg, ?_⟩
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      have hiff := congrArg (fun k : P.Group => x ∈ P.primes k) hg
      exact ⟨hiff.mp, hiff.mpr⟩)).2
    rfl
abbrev GroupResidues := (g: P.Group) → (p: P.Prime g) → ZMod p.val
abbrev BigGroupResidues := (g: P.BigGroup) → (p: P.Prime g.val) → ZMod p.val
def groupResiduePathFactor {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (r : GroupResidues P) : ℝ :=
  ∏ g : P.Group, ∏ p : P.Prime g, pointResidueFactor q h active p.val (r g p)
theorem active_mem_iff {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (g : P.BigGroup) (p : P.Prime g.val) (i : Fin (n + 1)) :
    p.val ∈ Q.active i ↔ i ∈ Q.activeVisits g p := by
  classical
  constructor
  · intro hp
    obtain ⟨g', -, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    have hgroup : g' = g.val := by
      by_contra hne
      have hd := P.disjoint g' g.val hne
      have h₁ : p.val ∈ P.primes g' := by
        rw [← hj]
        exact (Q.labels i g' j).property
      exact (Finset.disjoint_left.mp hd) h₁ p.property
    subst g'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change ∃ j' : Fin (J + F.ell), Q.labels i g.val j' = p
    refine ⟨j, ?_⟩
    exact Subtype.ext hj
  · intro hi
    have hi' : ∃ j : Fin (J + F.ell), Q.labels i g.val j = p := by
      simpa [Erdos821.S2Core.ResiduePath.activeVisits] using hi
    obtain ⟨j, hj⟩ := hi'
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val hj
theorem pointResidueFactor_eq_onePrimePointFactor {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (g : P.BigGroup) (p : P.Prime g.val) (r : ZMod p.val) :
    pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r =
      onePrimePointFactor (eta F n) (fun i => (Q.offset i : ZMod p.val))
        (Q.activeVisits g p) r := by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  have hactive := active_mem_iff P Q g p i
  by_cases ha : p.val ∈ Q.active i
  · have hv : i ∈ Q.activeVisits g p := hactive.mp ha
    by_cases hh : r + (Q.offset i : ZMod p.val) = 0 <;>
      simp [ha, hv, hh]
  · have hv : i ∉ Q.activeVisits g p := fun hi => ha (hactive.mpr hi)
    by_cases hh : r + (Q.offset i : ZMod p.val) = 0 <;>
      simp [ha, hv, hh, eta]
noncomputable def primeCoordinateEquiv (p : P.GroupPrime) :
    Fin p.val ≃ ZMod ((groupPrimeEquiv P p).2.val) := by
    let g := groupOfPrime P p
    let hp : P.Prime g := ⟨p.val, groupOfPrime_spec P p⟩
    letI := P.primeNeZero g hp
    exact (ZMod.finEquiv p.val).toEquiv
noncomputable def residuesEquivSigma : P.Residues ≃
    ((gp : Σ g : P.Group, P.Prime g) → ZMod gp.2.val) :=
  (groupPrimeEquiv P).piCongr (primeCoordinateEquiv P)
noncomputable def residuesEquivGroup : P.Residues ≃ GroupResidues P :=
  (residuesEquivSigma P).trans
    (Equiv.piCurry (fun (g : P.Group) (p : P.Prime g) => ZMod p.val))
theorem residuesEquivSigma_apply (y: P.Residues) (p: P.GroupPrime) :
    residuesEquivSigma P y (groupPrimeEquiv P p) = primeCoordinateEquiv P p (y p) := by
  simp [residuesEquivSigma]
theorem residuesEquivGroup_apply (y: P.Residues) (g: P.Group) (p: P.Prime g) :
    residuesEquivGroup P y g p = residuesEquivSigma P y ⟨g, p⟩ := by
  rfl
theorem groupResiduePathFactor_eq_residuePathFactor {n: ℕ}
    (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (y : P.Residues) :
    groupResiduePathFactor P q h active (residuesEquivGroup P y) =
      P.residuePathFactor n q h active y := by
  classical
  unfold groupResiduePathFactor
  rw [← Fintype.prod_sigma']
  calc
    (∏ gp : Σ g : P.Group, P.Prime g,
        pointResidueFactor q h active gp.2.val
          (residuesEquivGroup P y gp.1 gp.2)) =
        ∏ gp : Σ g : P.Group, P.Prime g,
          pointResidueFactor q h active gp.2.val (residuesEquivSigma P y gp) := by
      apply Finset.prod_congr rfl
      intro gp hgp
      rw [residuesEquivGroup_apply]
    _ = ∏ p : P.GroupPrime,
          pointResidueFactor q h active p.val
            (residuesEquivSigma P y (groupPrimeEquiv P p)) := by
      exact ((groupPrimeEquiv P).prod_comp
        (fun gp : Σ g : P.Group, P.Prime g =>
          pointResidueFactor q h active gp.2.val (residuesEquivSigma P y gp))).symm
    _ = ∏ p : P.GroupPrime,
          pointResidueFactor q h active p.val
            (primeCoordinateEquiv P p (y p)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [residuesEquivSigma_apply]
    _ = P.residuePathFactor n q h active y := by
      unfold PrimeGroups.residuePathFactor
      apply Finset.prod_congr rfl
      intro p hp
      let gp := groupPrimeEquiv P p
      let : NeZero p.val := ⟨(P.prime gp.1 gp.2.val gp.2.property).ne_zero⟩
      change pointResidueFactor q h active p.val
        (ZMod.finEquiv p.val (y p)) = _
      exact pointResidueFactor_fin q h active (p := p.val) (z := y p)
noncomputable def groupResiduesSplit : GroupResidues P ≃
    P.SmallResidues × BigGroupResidues P where
  toFun r := (fun g p => r g.val p, fun g p => r g.val p)
  invFun z g p := by
    by_cases hb : P.big g = false
    · exact z.1 ⟨g, hb⟩ p
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      exact z.2 ⟨g, ht⟩ p
  left_inv r := by
    funext g
    funext p
    by_cases hb : P.big g = false
    · simp [hb]
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      simp [hb]
  right_inv z := by
    rcases z with ⟨s, b⟩
    apply Prod.ext
    · funext g
      funext p
      simp [g.property]
    · funext g
      funext p
      simp [g.property]
noncomputable def groupSplitEquiv : P.Group ≃ P.SmallGroup ⊕ P.BigGroup where
  toFun g := by
    by_cases hg : P.big g = false
    · exact Sum.inl ⟨g, hg⟩
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      exact Sum.inr ⟨g, ht⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv g := by
    by_cases hg : P.big g = false
    · simp [hg]
    · have ht : P.big g = true := by
        cases h : P.big g <;> simp_all
      simp [hg]
  right_inv s := by
    cases s with
    | inl g => simp [g.property]
    | inr g => simp [g.property]
def smallResiduePathFactor {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (s : P.SmallResidues) : ℝ :=
  ∏ g : P.SmallGroup, ∏ p : P.Prime g.val,
    pointResidueFactor q h active p.val (s g p)
def smallActiveLabelSet {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (i : Fin (n + 1)) (g : P.SmallGroup) : Finset (P.Prime g.val) :=
  Finset.univ.image (fun j : Fin (J + F.ell) => Q.labels i g.val j)
def smallHitSet {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) (i : Fin (n + 1)) (g : P.SmallGroup) :
    Finset (P.Prime g.val) :=
  Finset.univ.filter (fun p =>
    Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0)
def smallGroupVisitFactor {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) (i : Fin (n + 1)) (g : P.SmallGroup) : ℝ :=
  ∏ p : P.Prime g.val,
    if p.val ∈ Q.active i then
      (if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then 1 else 0)
    else if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then
      visitQ F.q n i else 1
theorem active_mem_iff_smallActiveLabelSet {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (i : Fin (n + 1)) (g : P.SmallGroup) (p : P.Prime g.val) :
    p.val ∈ Q.active i ↔ p ∈ smallActiveLabelSet P Q i g := by
  classical
  constructor
  · intro hp
    obtain ⟨g', -, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    have hgroup : g' = g.val := by
      by_contra hne
      have hd := P.disjoint g' g.val hne
      have h₁ : p.val ∈ P.primes g' := by
        rw [← hj]
        exact (Q.labels i g' j).property
      exact (Finset.disjoint_left.mp hd) h₁ p.property
    subst g'
    apply Finset.mem_image.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    exact Subtype.ext hj
  · intro hp
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩
theorem smallCompatible_iff_labels_hit {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) :
    Q.SmallCompatible y ↔
      ∀ i (g : P.SmallGroup) (j : Fin (J + F.ell)),
        Erdos821.S2Core.translateSmallResidues (Q.offset i) y g (Q.labels i g.val j) = 0 := by
  constructor
  · intro hy i g j
    exact (hy i g).2 j
  · intro hh i g
    exact ⟨hq.1 i g.val, hh i g⟩
theorem smallGroupVisitFactor_eq_pow {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) (g : P.SmallGroup) :
    smallGroupVisitFactor P Q y i g =
      (visitQ F.q n i) ^
        ((smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card) := by
  classical
  let T := smallActiveLabelSet P Q i g
  let U := smallHitSet P Q y i g
  have hTU : T ⊆ U := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (smallCompatible_iff_labels_hit P Q hq y).mp hcompat i g j⟩
  have hfactor : smallGroupVisitFactor P Q y i g =
      ∏ p : P.Prime g.val, if p ∈ U \ T then visitQ F.q n i else 1 := by
    unfold smallGroupVisitFactor
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hT : p ∈ T
    · have hA : p.val ∈ Q.active i :=
        (active_mem_iff_smallActiveLabelSet P Q i g p).2 hT
      have hU : p ∈ U := hTU hT
      have hhit := (Finset.mem_filter.mp hU).2
      simp [T, U, hA, hU, hT, hhit]
    · have hA : p.val ∉ Q.active i := fun hA => hT
        ((active_mem_iff_smallActiveLabelSet P Q i g p).1 hA)
      by_cases hU : p ∈ U
      · have hhit := (Finset.mem_filter.mp hU).2
        simp [T, U, hA, hU, hT, hhit]
      · by_cases hzero :
          Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0
        · exact False.elim (hU
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩))
        · simp [T, U, hA, hU, hT, hzero]
  rw [hfactor, Fintype.prod_ite_mem]
  exact Finset.prod_eq_pow_card (by intro p hp; rfl)
theorem smallOmega_eq_active_plus_unmarked {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) :
    Erdos821.S2Core.smallOmega (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
      (J + F.ell) * Fintype.card P.SmallGroup +
        ∑ g : P.SmallGroup,
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
  classical
  let T : (g : P.SmallGroup) → Finset (P.Prime g.val) := fun g =>
    smallActiveLabelSet P Q i g
  let U : (g : P.SmallGroup) → Finset (P.Prime g.val) := fun g =>
    smallHitSet P Q y i g
  have hTU (g : P.SmallGroup) : T g ⊆ U g := by
    intro p hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (smallCompatible_iff_labels_hit P Q hq y).mp hcompat i g j⟩
  have hcardT (g : P.SmallGroup) : (T g).card = J + F.ell := by
    dsimp [T, smallActiveLabelSet]
    rw [Finset.card_image_of_injective _ (hq.1 i g.val)]
    simp
  calc
    Erdos821.S2Core.smallOmega (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
        ∑ g : P.SmallGroup, (U g).card := by
      simp [Erdos821.S2Core.smallOmega, U, smallHitSet,
        Erdos821.S2Core.translateSmallResidues]
    _ = (∑ g : P.SmallGroup, (T g).card) +
          ∑ g : P.SmallGroup, (U g \ T g).card := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro g hg
      have hc := Finset.card_sdiff_add_card_eq_card (hTU g)
      omega
    _ = (J + F.ell) * Fintype.card P.SmallGroup +
          ∑ g : P.SmallGroup, (U g \ T g).card := by
      have hsum : (∑ g : P.SmallGroup, (T g).card) =
          Fintype.card P.SmallGroup * (J + F.ell) := by
        simp [hcardT]
      rw [hsum]
      congr 1
      exact Nat.mul_comm _ _
def smallVisitPathFactor {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) (i : Fin (n + 1)) : ℝ :=
  ∏ g : P.SmallGroup, smallGroupVisitFactor P Q y i g
theorem smallVisitPathFactor_eq_pow {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) :
    smallVisitPathFactor P Q y i =
      (visitQ F.q n i) ^
        (∑ g : P.SmallGroup,
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card) := by
  classical
  unfold smallVisitPathFactor
  calc
    (∏ g : P.SmallGroup, smallGroupVisitFactor P Q y i g) =
        ∏ g : P.SmallGroup, (visitQ F.q n i) ^
          (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card := by
      apply Finset.prod_congr rfl
      intro g hg
      exact smallGroupVisitFactor_eq_pow P Q hq y hcompat i g
    _ = (visitQ F.q n i) ^
          (∑ g : P.SmallGroup,
            (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card) := by
      simpa using
        (Finset.prod_pow_eq_pow_sum (Finset.univ : Finset P.SmallGroup)
          (fun g => (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card)
          (visitQ F.q n i))
theorem smallResiduePathFactor_eq_visitProduct {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (y : P.SmallResidues) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      ∏ i : Fin (n + 1), smallVisitPathFactor P Q y i := by
  classical
  unfold smallResiduePathFactor smallVisitPathFactor smallGroupVisitFactor
    pointResidueFactor
  let f : (g : P.SmallGroup) → (p : P.Prime g.val) → Fin (n + 1) → ℝ :=
    fun g p i =>
      if p.val ∈ Q.active i then
        if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then 1 else 0
      else if Erdos821.S2Core.translateSmallResidues (Q.offset i) y g p = 0 then
        visitQ F.q n i else 1
  change (∏ g : P.SmallGroup, ∏ p : P.Prime g.val, ∏ i : Fin (n + 1), f g p i) =
    ∏ i : Fin (n + 1), ∏ g : P.SmallGroup, ∏ p : P.Prime g.val, f g p i
  calc
    (∏ g : P.SmallGroup, ∏ p : P.Prime g.val, ∏ i : Fin (n + 1), f g p i) =
        ∏ k : Σ g : P.SmallGroup, P.Prime g.val, ∏ i : Fin (n + 1), f k.1 k.2 i := by
          rw [← Fintype.prod_sigma']
    _ = ∏ i : Fin (n + 1), ∏ k : Σ g : P.SmallGroup, P.Prime g.val,
          f k.1 k.2 i := by
      exact Finset.prod_comm
    _ = ∏ i : Fin (n + 1), ∏ g : P.SmallGroup, ∏ p : P.Prime g.val, f g p i := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Fintype.prod_sigma']
theorem smallDamping_eq_unmarked_rpow {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (i : Fin (n + 1)) :
    Erdos821.S2Core.smallDamping F J
        (Erdos821.S2Core.translateSmallResidues (Q.offset i) y) =
      F.q ^ (((∑ g : P.SmallGroup,
        (smallHitSet P Q y i g \ smallActiveLabelSet P Q i g).card : ℕ) : ℝ) / 2) := by
  unfold Erdos821.S2Core.smallDamping
  rw [smallOmega_eq_active_plus_unmarked P Q hq y hcompat i]
  congr 1
  push_cast
  ring
theorem rpow_half_nat_sq (q: ℝ) (hq: 0 ≤ q) (k: ℕ) :
    (q ^ ((k : ℝ) / 2)) ^ 2 = q ^ k := by
  rw [← Real.rpow_natCast q k,
    ← Real.rpow_natCast (q ^ ((k : ℝ) / 2)) 2,
    ← Real.rpow_mul hq]
  congr 1
  ring
theorem sqrt_nat_pow_eq_rpow_half (q: ℝ) (hq: 0 ≤ q) (k: ℕ) :
    (Real.sqrt q) ^ k = q ^ ((k : ℝ) / 2) := by
  rw [← Real.rpow_natCast (Real.sqrt q) k, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hq]
  congr 1
  ring
theorem prod_fin_endpoints (m: ℕ) {α: Type*} [CommMonoid α]
    (f : Fin (m + 2) → α) :
    (∏ i : Fin (m + 2), f i) =
      f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc := by
  have hprod :
      (∏ i : Fin m, f i.castSucc.succ) = ∏ i : Fin m, f i.succ.castSucc := by
    apply Finset.prod_congr rfl
    intro i hi
    congr 1
  have hlast : (Fin.last m).succ = Fin.last (m + 1) := by
    apply Fin.ext
    rfl
  calc
    (∏ i : Fin (m + 2), f i) =
        f 0 * ∏ i : Fin (m + 1), f i.succ := by
      rw [Fin.prod_univ_succ]
    _ = f 0 * ((∏ i : Fin m, f i.castSucc.succ) * f (Fin.last m).succ) := by
      rw [Fin.prod_univ_castSucc]
    _ = f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc := by
      rw [hprod, hlast]
      ac_rfl
theorem visit_power_prod_eq_edge_half (q: ℝ) (hq: 0 ≤ q) (n: ℕ) (hn: 0 < n)
    (c : Fin (n + 1) → ℕ) :
    (∏ i : Fin (n + 1), (visitQ q n i) ^ c i) =
      ∏ e : Fin n,
        q ^ ((c e.castSucc : ℝ) / 2) * q ^ ((c e.succ : ℝ) / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    let f : Fin (m + 2) → ℝ := fun i => q ^ ((c i : ℝ) / 2)
    have hvisit :
        (∏ i : Fin (m + 2), (visitQ q (m + 1) i) ^ c i) =
          f 0 * f (Fin.last (m + 1)) *
            ∏ i : Fin m, f i.succ.castSucc ^ 2 := by
      rw [prod_fin_endpoints m (fun i => (visitQ q (m + 1) i) ^ c i)]
      have hzero : visitQ q (m + 1) (0 : Fin (m + 2)) = Real.sqrt q := by
        simp [visitQ]
      have hlast : visitQ q (m + 1) (Fin.last (m + 1)) = Real.sqrt q := by
        simp [visitQ]
      have hinterior (i : Fin m) :
          visitQ q (m + 1) i.succ.castSucc = q := by
        have hne : i.val ≠ m := by omega
        simp [visitQ, hne]
      have hmiddle :
          (∏ i : Fin m, q ^ c (i.succ.castSucc)) =
            ∏ i : Fin m, (q ^ ((c (i.succ.castSucc) : ℝ) / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro i hi
        exact (rpow_half_nat_sq q hq (c (i.succ.castSucc))).symm
      simp_rw [hinterior]
      rw [hmiddle]
      have hzero' := sqrt_nat_pow_eq_rpow_half q hq (c (0 : Fin (m + 2)))
      have hlast' := sqrt_nat_pow_eq_rpow_half q hq (c (Fin.last (m + 1)))
      dsimp [f]
      rw [hzero, hlast, hzero', hlast']
    have hedge := edge_product_formula m f
    calc
      (∏ i : Fin (m + 2), (visitQ q (m + 1) i) ^ c i) =
          f 0 * f (Fin.last (m + 1)) * ∏ i : Fin m, f i.succ.castSucc ^ 2 := hvisit
      _ = ∏ e : Fin (m + 1),
            q ^ ((c e.castSucc : ℝ) / 2) * q ^ ((c e.succ : ℝ) / 2) := by
        simpa [f] using hedge.symm
theorem smallResiduePathFactor_eq_edgeDamping {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hcompat : Q.SmallCompatible y)
    (hn : 0 < n) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      ∏ e : Fin n,
        Erdos821.S2Core.smallDamping F J
          (Erdos821.S2Core.translateSmallResidues (Q.offset e.castSucc) y) *
        Erdos821.S2Core.smallDamping F J
          (Erdos821.S2Core.translateSmallResidues (Q.offset e.succ) y) := by
  rw [smallResiduePathFactor_eq_visitProduct P Q y]
  simp_rw [smallVisitPathFactor_eq_pow P Q hq y hcompat]
  simp_rw [smallDamping_eq_unmarked_rpow P Q hq y hcompat]
  exact visit_power_prod_eq_edge_half F.q (le_of_lt F.q_pos) n hn _
theorem smallResiduePathFactor_eq_zero_of_not_compatible {F: FixedData}
    {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (y : P.SmallResidues) (hbad : ¬ Q.SmallCompatible y) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y = 0 := by
  classical
  have hnot : ¬ ∀ i (g : P.SmallGroup) (j : Fin (J + F.ell)),
      Erdos821.S2Core.translateSmallResidues (Q.offset i) y g (Q.labels i g.val j) = 0 := by
    intro hh
    exact hbad ((smallCompatible_iff_labels_hit P Q hq y).2 hh)
  push Not at hnot
  obtain ⟨i, g, j, hres⟩ := hnot
  let p : P.Prime g.val := Q.labels i g.val j
  have hactive : p.val ∈ Q.active i := by
    apply Finset.mem_biUnion.mpr
    refine ⟨g.val, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ _, rfl⟩
  have hhit : y g p + (Q.offset i : ZMod p.val) ≠ 0 := by
    simpa [Erdos821.S2Core.translateSmallResidues, p] using hres
  have hlocal : pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val (y g p) = 0 := by
    unfold pointResidueFactor
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hactive, hhit]
  unfold smallResiduePathFactor
  apply Finset.prod_eq_zero (Finset.mem_univ g)
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  exact hlocal
theorem smallResiduePathFactor_eq_compatible_edgeDamping {F: FixedData}
    {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (hn : 0 < n) (y : P.SmallResidues) :
    smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      if Q.SmallCompatible y then
        ∏ e : Fin n,
          Erdos821.S2Core.smallDamping F J
            (Erdos821.S2Core.translateSmallResidues (Q.offset e.castSucc) y) *
          Erdos821.S2Core.smallDamping F J
            (Erdos821.S2Core.translateSmallResidues (Q.offset e.succ) y)
      else 0 := by
  by_cases hcompat : Q.SmallCompatible y
  · simp [hcompat, smallResiduePathFactor_eq_edgeDamping P Q hq y hcompat hn]
  · simp [hcompat, smallResiduePathFactor_eq_zero_of_not_compatible P Q hq y hcompat]
theorem smallResidueAverage_eq_smallResidueExpression {F: FixedData}
    {J m n : ℕ} {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (hq : Q.Valid) (hn : 0 < n) :
    (Fintype.card P.SmallResidues : ℝ)⁻¹ *
        ∑ y : P.SmallResidues,
          smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active y =
      Q.smallResidueExpression := by
  unfold Erdos821.S2Core.ResiduePath.smallResidueExpression
  simp_rw [smallResiduePathFactor_eq_compatible_edgeDamping P Q hq hn]
def bigGroupResiduePathFactor {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (b : BigGroupResidues P) : ℝ :=
  ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
    pointResidueFactor q h active p.val (b g p)
abbrev BigResidueCoords :=
  (gp : Σ g : P.BigGroup, P.Prime g.val) → ZMod gp.2.val
noncomputable def bigResidueCoordsEquiv : BigGroupResidues P ≃ BigResidueCoords P :=
  (Equiv.piCurry (fun (g : P.BigGroup) (p : P.Prime g.val) => ZMod p.val)).symm
def bigCoordinatePathFactor {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (b : BigResidueCoords P) : ℝ :=
  ∏ gp : Σ g : P.BigGroup, P.Prime g.val,
    pointResidueFactor q h active gp.2.val (b gp)
theorem bigGroupPathFactor_eq_coords {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (b : BigGroupResidues P) :
    bigGroupResiduePathFactor P q h active b =
      bigCoordinatePathFactor P q h active (bigResidueCoordsEquiv P b) := by
  classical
  unfold bigGroupResiduePathFactor bigCoordinatePathFactor
  rw [← Fintype.prod_sigma']
  apply Finset.prod_congr rfl
  intro gp hgp
  rfl
theorem bigLocalAverage_eq_onePrimeExpectation {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (Fintype.card (ZMod p.val) : ℝ)⁻¹ *
        ∑ r : ZMod p.val,
          pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r =
      Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
        (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  let := P.primeNeZero g.val p
  rw [ZMod.card]
  unfold Erdos821.S2Core.onePrimeExpectation
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  simpa [onePrimePointFactor] using
    (pointResidueFactor_eq_onePrimePointFactor P Q g p r)
theorem bigResidueExpectation_eq_product {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) :
    (Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b =
      ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
        Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
          (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
  classical
  let e := bigResidueCoordsEquiv P
  calc
    (Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b =
      (Fintype.card (BigResidueCoords P) : ℝ)⁻¹ *
        ∑ c : BigResidueCoords P,
          bigCoordinatePathFactor P (visitQ F.q n) Q.offset Q.active c := by
        rw [Fintype.card_congr e]
        congr 1
        exact Fintype.sum_equiv e
          (fun b => bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b)
          (fun c => bigCoordinatePathFactor P (visitQ F.q n) Q.offset Q.active c)
          (fun b => bigGroupPathFactor_eq_coords P (visitQ F.q n) Q.offset Q.active b)
    _ = ∏ gp : Σ g : P.BigGroup, P.Prime g.val,
          ((Fintype.card (ZMod gp.2.val) : ℝ)⁻¹ *
            ∑ r : ZMod gp.2.val,
              pointResidueFactor (visitQ F.q n) Q.offset Q.active gp.2.val r) := by
        simpa [bigCoordinatePathFactor] using
          (uniform_pi_average
            (ι := Σ g : P.BigGroup, P.Prime g.val)
            (α := fun gp => ZMod gp.2.val)
            (fun gp r => pointResidueFactor (visitQ F.q n) Q.offset Q.active gp.2.val r))
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
          ((Fintype.card (ZMod p.val) : ℝ)⁻¹ *
            ∑ r : ZMod p.val,
              pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r) :=
        Fintype.prod_sigma'
          (fun (g : P.BigGroup) (p : P.Prime g.val) =>
            (Fintype.card (ZMod p.val) : ℝ)⁻¹ *
              ∑ r : ZMod p.val,
                pointResidueFactor (visitQ F.q n) Q.offset Q.active p.val r)
    _ = ∏ g : P.BigGroup, ∏ p : P.Prime g.val,
          Erdos821.S2Core.onePrimeExpectation p.val (n + 1) (eta F n)
            (fun i => (Q.offset i : ZMod p.val)) (Q.activeVisits g p) := by
        apply Finset.prod_congr rfl
        intro g hg
        apply Finset.prod_congr rfl
        intro p hp
        exact bigLocalAverage_eq_onePrimeExpectation P Q g p
theorem groupResiduePathFactor_split {n: ℕ} (q: Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (s : P.SmallResidues) (b : BigGroupResidues P) :
    groupResiduePathFactor P q h active ((groupResiduesSplit P).symm (s, b)) =
      smallResiduePathFactor P q h active s * bigGroupResiduePathFactor P q h active b := by
  classical
  let fs : P.SmallGroup → ℝ := fun g =>
    ∏ p : P.Prime g.val, pointResidueFactor q h active p.val (s g p)
  let fb : P.BigGroup → ℝ := fun g =>
    ∏ p : P.Prime g.val, pointResidueFactor q h active p.val (b g p)
  calc
    groupResiduePathFactor P q h active ((groupResiduesSplit P).symm (s, b)) =
        ∏ g : P.Group, Sum.elim fs fb (groupSplitEquiv P g) := by
      unfold groupResiduePathFactor
      apply Finset.prod_congr rfl
      intro g hg
      cases hg' : P.big g with
      | false => simp [groupSplitEquiv, groupResiduesSplit, hg', fs]
      | true => simp [groupSplitEquiv, groupResiduesSplit, hg', fb]
    _ = ∏ x : P.SmallGroup ⊕ P.BigGroup, Sum.elim fs fb x :=
      (groupSplitEquiv P).prod_comp (Sum.elim fs fb)
    _ = smallResiduePathFactor P q h active s * bigGroupResiduePathFactor P q h active b := by
      simp [smallResiduePathFactor, bigGroupResiduePathFactor, fs, fb,
        Fintype.prod_sum_type]
theorem residueExpectation_eq_smallBigAverages {F: FixedData} {J m n: ℕ}
    {A : Model F P J m} (Q : Erdos821.S2Core.ResiduePath A n) :
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
      ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
        ∑ s : P.SmallResidues,
          smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s) *
      ((Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
        ∑ b : BigGroupResidues P,
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b) := by
  classical
  let e : P.Residues ≃ P.SmallResidues × BigGroupResidues P :=
    (residuesEquivGroup P).trans (groupResiduesSplit P)
  have hfactor (y : P.Residues) :
      P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y =
        smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active (e y).1 *
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active (e y).2 := by
    rw [← groupResiduePathFactor_eq_residuePathFactor P
      (visitQ F.q n) Q.offset Q.active y]
    have heq : residuesEquivGroup P y = (groupResiduesSplit P).symm (e y) := by
      dsimp [e]
      exact (Equiv.symm_apply_apply (groupResiduesSplit P)
        (residuesEquivGroup P y)).symm
    rw [heq]
    exact groupResiduePathFactor_split P (visitQ F.q n) Q.offset Q.active (e y).1 (e y).2
  calc
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active =
        (Fintype.card (P.SmallResidues × BigGroupResidues P) : ℝ)⁻¹ *
          ∑ z : P.SmallResidues × BigGroupResidues P,
            smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.1 *
              bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.2 := by
      unfold PrimeGroups.residueExpectation
      rw [Fintype.card_congr e]
      congr 1
      exact Fintype.sum_equiv e
        (fun y => P.residuePathFactor n (visitQ F.q n) Q.offset Q.active y)
        (fun z => smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.1 *
          bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active z.2)
        hfactor
    _ =
        ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
          ∑ s : P.SmallResidues,
            smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s) *
        ((Fintype.card (BigGroupResidues P) : ℝ)⁻¹ *
          ∑ b : BigGroupResidues P,
            bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b) := by
      let : Nonempty (P.SmallResidues) := ⟨fun _ _ => 0⟩
      let : Nonempty (BigGroupResidues P) := ⟨fun _ _ => 0⟩
      exact uniform_product_average
        (fun s => smallResiduePathFactor P (visitQ F.q n) Q.offset Q.active s)
        (fun b => bigGroupResiduePathFactor P (visitQ F.q n) Q.offset Q.active b)
theorem residueFactorizationTask_proof :
    Erdos821.S2Core.ResidueFactorizationTask := by
  intro F P J m n A Q hn hq
  rw [residueExpectation_eq_smallBigAverages P Q]
  rw [smallResidueAverage_eq_smallResidueExpression P Q hq hn]
  rw [bigResidueExpectation_eq_product P Q]
end Erdos821.S2Resid
end
end

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem markedWeight_eq_sum_labels (q x: ℝ) (d: Data K) (N: ℕ) :
    markedWeight Finset.univ q (fun i => band x (d.a i)) N =
      (d.bandMass x)⁻¹ * ∑ p ∈ d.labels x,
        q ^ ((∑ i, primeCount (band x (d.a i)) N : ℕ) - K : ℤ) *
          ∏ i, (if p i ∣ N then (1 : ℝ) else 0) := by
  unfold markedWeight Data.bandMass Data.labels
  rw [card_univ, Fintype.card_fin, ← Finset.mul_sum, mul_left_comm]
  congr 1
  rw [prod_div_distrib, div_eq_inv_mul]
  congr 1
  have hω : ∀ i, (primeCount (band x (d.a i)) N : ℝ) =
      ∑ p ∈ band x (d.a i), if p ∣ N then (1 : ℝ) else 0 := by
    intro i
    rw [primeCount, card_filter]
    push_cast
    rfl
  simp_rw [hω]
  exact prod_univ_sum _ _
theorem F_labelProd_mul {C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d) {p : Fin K → ℕ} (hp : p ∈ d.labels x) (h : ℕ) :
    d.F ((∏ i, p i) * h) = d.F h := by
  have hp' : ∀ i, p i ∈ band x (d.a i) := Fintype.mem_piFinset.1 hp
  have key : ∀ s : Finset (Fin K), d.F ((∏ i ∈ s, p i) * h) = d.F h := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, mul_assoc, hd.F_inv i _ (p i) (hp' i), ih]
  exact key univ
theorem bandCount_labelProd_mul {x: ℝ} {d: Data K}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {p : Fin K → ℕ} (hp : p ∈ d.labels x) {h : ℕ} (hnd : ∀ i, ¬ p i ∣ h) :
    bandCount x d ((∏ j, p j) * h) = bandCount x d h + K := by
  have hp' : ∀ i, p i ∈ band x (d.a i) := Fintype.mem_piFinset.1 hp
  have hprime : ∀ i, (p i).Prime := fun i => (mem_filter.1 (hp' i)).2
  have hband : ∀ i, primeCount (band x (d.a i)) ((∏ j, p j) * h) =
      primeCount (band x (d.a i)) h + 1 := by
    intro i
    unfold primeCount
    have hset : (band x (d.a i)).filter (· ∣ (∏ j, p j) * h) =
        insert (p i) ((band x (d.a i)).filter (· ∣ h)) := by
      ext r
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hr, hdvd⟩
        have hrp : r.Prime := (mem_filter.1 hr).2
        rcases (Nat.Prime.dvd_mul hrp).1 hdvd with hdp | hdh
        · obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 hdp
          have hrj : r = p j := (Nat.prime_dvd_prime_iff_eq hrp (hprime j)).1 hj
          by_cases hij : i = j
          · exact Or.inl (hrj.trans (by rw [hij]))
          · exact absurd (hrj ▸ hp' j) (disjoint_left.1 (hdisj i j hij) hr)
        · exact Or.inr ⟨hr, hdh⟩
      · rintro (rfl | ⟨hr, hdh⟩)
        · exact ⟨hp' i, Dvd.dvd.mul_right (dvd_prod_of_mem _ (mem_univ i)) _⟩
        · exact ⟨hr, Dvd.dvd.mul_left hdh _⟩
    rw [hset, card_insert_of_notMem]
    simp only [mem_filter, not_and]
    exact fun _ => hnd i
  simp only [bandCount, hband, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
theorem bandCount_labelProd_mul_le {x: ℝ} {d: Data K}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {p : Fin K → ℕ} (hp : p ∈ d.labels x) (h : ℕ) :
    bandCount x d ((∏ j, p j) * h) ≤ bandCount x d h + K := by
  have hp' : ∀ i, p i ∈ band x (d.a i) := Fintype.mem_piFinset.1 hp
  have hprime : ∀ i, (p i).Prime := fun i => (mem_filter.1 (hp' i)).2
  have hband : ∀ i, primeCount (band x (d.a i)) ((∏ j, p j) * h) ≤
      primeCount (band x (d.a i)) h + 1 := by
    intro i
    unfold primeCount
    have hsub : (band x (d.a i)).filter (· ∣ (∏ j, p j) * h) ⊆
        insert (p i) ((band x (d.a i)).filter (· ∣ h)) := by
      intro r hr
      rw [mem_filter] at hr
      rw [mem_insert, mem_filter]
      have hrp : r.Prime := (mem_filter.1 hr.1).2
      rcases (Nat.Prime.dvd_mul hrp).1 hr.2 with hdp | hdh
      · obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).1 hdp
        have hrj : r = p j := (Nat.prime_dvd_prime_iff_eq hrp (hprime j)).1 hj
        by_cases hij : i = j
        · exact Or.inl (hrj.trans (by rw [hij]))
        · exact absurd (hrj ▸ hp' j) (disjoint_left.1 (hdisj i j hij) hr.1)
      · exact Or.inr ⟨hr.1, hdh⟩
    exact (card_le_card hsub).trans (card_insert_le _ _)
  calc bandCount x d ((∏ j, p j) * h) ≤ ∑ i, (primeCount (band x (d.a i)) h + 1) :=
        sum_le_sum fun i _ => hband i
    _ = bandCount x d h + K := by
        simp [bandCount, sum_add_distrib]
theorem prod_ite_dvd_eq {x: ℝ} {d: Data K}
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {p : Fin K → ℕ} (hp : p ∈ d.labels x) (N : ℕ) :
    ∏ i, (if p i ∣ N then (1 : ℝ) else 0) = if (∏ i, p i) ∣ N then 1 else 0 := by
  have hp' : ∀ i, p i ∈ band x (d.a i) := Fintype.mem_piFinset.1 hp
  have hprime : ∀ i, (p i).Prime := fun i => (mem_filter.1 (hp' i)).2
  by_cases hall : ∀ i, p i ∣ N
  · rw [prod_eq_one fun i _ => ite_eq_left (hall i), ite_eq_left]
    have hinj : Function.Injective p := by
      intro i j hij
      by_contra hne
      exact disjoint_left.1 (hdisj i j hne) (hp' i) (hij ▸ hp' j)
    have himg : ∏ i, p i = ∏ r ∈ univ.image p, r :=
      (prod_image (f := fun r => r) fun i _ j _ h => hinj h).symm
    rw [himg]
    refine Finset.prod_primes_dvd N (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hr
      exact (hprime i).prime
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hr
      exact hall i
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), ite_eq_right]
    exact fun h => hi ((dvd_prod_of_mem p (mem_univ i)).trans h)
theorem markedWeight_le {q x: ℝ} (hq: 0 < q) (hq₁: q < 1) {d: Data K}
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (N : ℕ) :
    markedWeight Finset.univ q (fun i => band x (d.a i)) N ≤ (2 / (1 - q)) ^ K := by
  rw [TypeII.markedWeight_eq_prod hq.ne']
  calc ∏ i, bandWeight q x (d.a i) N ≤ ∏ _i : Fin K, 2 / (1 - q) := by
        refine prod_le_prod₀ (fun i _ => TypeII.bandWeight_nonneg hq _ _ _) fun i _ => ?_
        have hVi := hV i
        calc bandWeight q x (d.a i) N
            ≤ 1 / ((1 - q) * harmonicMass (band x (d.a i))) :=
              TypeII.bandWeight_le hq hq₁ _ _ _ (by linarith)
          _ ≤ 2 / (1 - q) := by
              rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
              nlinarith
    _ = (2 / (1 - q)) ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
theorem card_filter_dvd_mul_sub_one_le {k m A B: ℕ} (hk: 0 < k) (hm: 0 < m) (hA: 0 < A) :
    (((Icc A B).filter fun n => k ∣ m * n - 1).card : ℝ) ≤ ((B + 1 - A : ℕ) : ℝ) / k + 1 := by
  set S := (Icc A B).filter fun n => k ∣ m * n - 1
  have hcong : ∀ n ∈ S, ∀ n' ∈ S, n ≡ n' [MOD k] := by
    intro n hn n' hn'
    simp only [S, mem_filter, mem_Icc] at hn hn'
    have h1 : 1 ≤ m * n := Nat.mul_pos hm (by omega)
    have h1' : 1 ≤ m * n' := Nat.mul_pos hm (by omega)
    have e₁ : 1 ≡ m * n [MOD k] := (Nat.modEq_iff_dvd' h1).2 hn.2
    have e₂ : 1 ≡ m * n' [MOD k] := (Nat.modEq_iff_dvd' h1').2 hn'.2
    have hcop : Nat.Coprime k m := (Nat.coprime_of_mul_modEq_one n e₁.symm).symm
    have := Nat.ModEq.cancel_left_div_gcd hk (e₁.symm.trans e₂)
    rwa [Nat.Coprime.gcd_eq_one hcop, Nat.div_one] at this
  rcases S.eq_empty_or_nonempty with hS | ⟨n₀, hn₀⟩
  · rw [hS, card_empty, Nat.cast_zero]
    positivity
  have hinj : Set.InjOn (fun n => (n - A) / k) S := by
    intro n hn n' hn' heq
    have hA1 : A ≤ n := (mem_Icc.1 (mem_filter.1 hn).1).1
    have hA2 : A ≤ n' := (mem_Icc.1 (mem_filter.1 hn').1).1
    have hc : (n - A) % k = (n' - A) % k :=
      Nat.ModEq.add_right_cancel' A (by
        rw [Nat.sub_add_cancel hA1, Nat.sub_add_cancel hA2]; exact hcong n hn n' hn')
    simp only at heq
    have : n - A = n' - A := by
      rw [← Nat.div_add_mod (n - A) k, ← Nat.div_add_mod (n' - A) k, heq, hc]
    omega
  have hmaps : ∀ n ∈ S, (n - A) / k ∈ range ((B + 1 - A) / k + 1) := by
    intro n hn
    have := (mem_Icc.1 (mem_filter.1 hn).1)
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  calc (S.card : ℝ) ≤ (range ((B + 1 - A) / k + 1)).card := by
        exact_mod_cast card_le_card_of_injOn _ hmaps hinj
    _ = (((B + 1 - A) / k : ℕ) : ℝ) + 1 := by simp
    _ ≤ ((B + 1 - A : ℕ) : ℝ) / k + 1 := by
        gcongr
        exact Nat.cast_div_le
noncomputable def cauchyWeight (x : ℝ) (d : Data K) (Y : ℝ) (p : Fin K → ℕ) (m n : ℕ) : ℂ :=
  (((d.bandMass x)⁻¹ * dyadicBump ((∏ i, p i : ℕ) / Y) : ℝ) : ℂ) * (d.α m * d.β n)
noncomputable def cauchyInner (x : ℝ) (d : Data K) (Y : ℝ) (h : ℕ) : ℂ :=
  ∑ p ∈ d.labels x, ∑ m ∈ d.mRange, ∑ n ∈ d.nRange,
    if m * n - 1 = (∏ i, p i) * h then cauchyWeight x d Y p m n else 0
open scoped Classical in
theorem sum_ite_ite_eq {a b M m n r s: ℕ} (ha: 0 < a) (hmn: m * n ≤ M) :
    ∑ h ∈ Icc 1 M, ((if m * n - 1 = a * h then (1 : ℂ) else 0) *
        if r * s - 1 = b * h then 1 else 0) =
      if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then 1 else 0 := by
  by_cases hex : ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h
  · obtain ⟨h₀, h₀1, h₀a, h₀b⟩ := hex
    rw [ite_eq_left ⟨h₀, h₀1, h₀a, h₀b⟩]
    have hle : h₀ ≤ M := by
      have : h₀ ≤ a * h₀ := Nat.le_mul_of_pos_left _ ha
      omega
    rw [sum_eq_single h₀]
    · simp [h₀a, h₀b]
    · intro h _ hne
      have : m * n - 1 ≠ a * h := by
        rw [h₀a]
        intro heq
        exact hne (Nat.eq_of_mul_eq_mul_left ha heq).symm
      simp [this]
    · intro hnot
      exact absurd (mem_Icc.2 ⟨h₀1, hle⟩) hnot
  · rw [ite_eq_right hex]
    refine sum_eq_zero fun h hh => ?_
    by_cases h₁ : m * n - 1 = a * h
    · have h₂ : ¬ r * s - 1 = b * h := fun h₂ => hex ⟨h, (mem_Icc.1 hh).1, h₁, h₂⟩
      simp [h₂]
    · simp [h₁]
open scoped Classical in
theorem cauchySquare_eq_sum {x: ℝ} {d: Data K} (Y: ℝ)
    (hpos : ∀ p ∈ d.labels x, 0 < ∏ i, p i) :
    cauchySquare x d Y =
      ∑ h ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊), ((‖cauchyInner x d Y h‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∀ h, ((‖cauchyInner x d Y h‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ d.labels x, ∑ m ∈ d.mRange, ∑ n ∈ d.nRange,
        ∑ p' ∈ d.labels x, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
          ((if m * n - 1 = (∏ i, p i) * h then (1 : ℂ) else 0) *
            if r * s - 1 = (∏ i, p' i) * h then 1 else 0) *
          (cauchyWeight x d Y p m n * star (cauchyWeight x d Y p' r s)) := by
    intro h
    rw [Complex.ofReal_pow, ← Complex.mul_conj', cauchyInner]
    simp only [Finset.sum_mul]
    simp only [map_sum, Finset.mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ =>
      sum_congr rfl fun p' _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hQ : cauchySquare x d Y =
      ∑ p ∈ d.labels x, ∑ m ∈ d.mRange, ∑ n ∈ d.nRange,
        ∑ p' ∈ d.labels x, ∑ r ∈ d.mRange, ∑ s ∈ d.nRange,
          (if ∃ h, 1 ≤ h ∧ m * n - 1 = (∏ i, p i) * h ∧ r * s - 1 = (∏ i, p' i) * h
            then (1 : ℂ) else 0) *
          (cauchyWeight x d Y p m n * star (cauchyWeight x d Y p' r s)) := by
    rw [cauchySquare]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun n _ => sum_congr rfl fun p' _ =>
      sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [cauchyWeight, star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    · simp
  rw [hQ]
  simp_rw [hsq]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p' _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul, sum_ite_ite_eq (hpos p hp)
    (Nat.mul_le_mul (mem_Icc.1 hm).2 (mem_Icc.1 hn).2)]
theorem le_of_cauchyInner_ne_zero {x: ℝ} {d: Data K} {Y: ℝ} (hY: 0 < Y)
    (hHm : 0 ≤ d.Hm) (hHn : 0 ≤ d.Hn) {h : ℕ} (hT : cauchyInner x d Y h ≠ 0) :
    (h : ℝ) ≤ 4 * d.X / Y := by
  obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨m, hm, hm'⟩ := exists_ne_zero_of_sum_ne_zero hp
  obtain ⟨n, hn, hn'⟩ := exists_ne_zero_of_sum_ne_zero hm'
  by_cases heq : m * n - 1 = (∏ i, p i) * h
  · rw [ite_eq_left heq] at hn'
    have hη : dyadicBump ((∏ i, p i : ℕ) / Y) ≠ 0 := by
      intro h0
      apply hn'
      rw [cauchyWeight, h0]
      simp
    have ha : Y < (∏ i, p i : ℕ) := by
      have := (lt_of_dyadicBump_ne_zero hη).1
      rwa [one_lt_div hY] at this
    have hm2 : (m : ℝ) ≤ 2 * d.Hm := (Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hm).2
    have hn2 : (n : ℝ) ≤ 2 * d.Hn := (Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hn).2
    have hah : ((∏ i, p i : ℕ) : ℝ) * h ≤ m * n := by
      have : (∏ i, p i) * h ≤ m * n := by omega
      exact_mod_cast this
    have hmn : (m : ℝ) * n ≤ 4 * d.X := by
      unfold Data.X
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rw [le_div_iff₀ hY]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  · rw [ite_eq_right heq] at hn'
    exact absurd rfl hn'
theorem norm_sum_mul_cauchyInner_sq_le {x: ℝ} {d: Data K} {Y: ℝ} (hY: 0 < Y)
    (hHm : 0 ≤ d.Hm) (hHn : 0 ≤ d.Hn) (hpos : ∀ p ∈ d.labels x, 0 < ∏ i, p i)
    (u : ℕ → ℂ) (hu : ∀ h, ‖u h‖ ≤ 1) :
    ‖∑ h ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊), u h * cauchyInner x d Y h‖ ^ 2 ≤
      4 * d.X / Y * ‖cauchySquare x d Y‖ := by
  set H := Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊)
  set H' := H.filter fun h => cauchyInner x d Y h ≠ 0
  have hX : 0 ≤ 4 * d.X / Y := div_nonneg (by unfold Data.X; positivity) hY.le
  have hQ : ‖cauchySquare x d Y‖ = ∑ h ∈ H, ‖cauchyInner x d Y h‖ ^ 2 := by
    rw [cauchySquare_eq_sum Y hpos, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg fun h _ => sq_nonneg _)]
  have hcard : (H'.card : ℝ) ≤ 4 * d.X / Y := by
    have hsub : H' ⊆ Icc 1 ⌊4 * d.X / Y⌋₊ := by
      intro h hh
      rw [mem_filter] at hh
      exact mem_Icc.2 ⟨(mem_Icc.1 hh.1).1,
        Nat.le_floor (le_of_cauchyInner_ne_zero hY hHm hHn hh.2)⟩
    calc (H'.card : ℝ) ≤ (Icc 1 ⌊4 * d.X / Y⌋₊).card := by exact_mod_cast card_le_card hsub
      _ = ⌊4 * d.X / Y⌋₊ := by simp
      _ ≤ 4 * d.X / Y := Nat.floor_le hX
  have h₁ : ‖∑ h ∈ H, u h * cauchyInner x d Y h‖ ≤ ∑ h ∈ H', ‖cauchyInner x d Y h‖ := by
    calc ‖∑ h ∈ H, u h * cauchyInner x d Y h‖
        ≤ ∑ h ∈ H, ‖u h * cauchyInner x d Y h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ H, ‖cauchyInner x d Y h‖ := by
          refine sum_le_sum fun h _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hu h)
      _ = ∑ h ∈ H with ‖cauchyInner x d Y h‖ ≠ 0, ‖cauchyInner x d Y h‖ :=
          (sum_filter_ne_zero _).symm
      _ = ∑ h ∈ H', ‖cauchyInner x d Y h‖ := by simp [H']
  calc ‖∑ h ∈ H, u h * cauchyInner x d Y h‖ ^ 2
      ≤ (∑ h ∈ H', ‖cauchyInner x d Y h‖) ^ 2 := by gcongr
    _ ≤ H'.card * ∑ h ∈ H', ‖cauchyInner x d Y h‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 4 * d.X / Y * ∑ h ∈ H, ‖cauchyInner x d Y h‖ ^ 2 := by
        gcongr
        exact filter_subset _ _
    _ = 4 * d.X / Y * ‖cauchySquare x d Y‖ := by rw [hQ]
theorem sum_mul_cauchyInner {x: ℝ} {d: Data K} (Y: ℝ)
    (hpos : ∀ p ∈ d.labels x, 0 < ∏ i, p i)
    (hmn : ∀ m ∈ d.mRange, ∀ n ∈ d.nRange, 2 ≤ m * n) (u : ℕ → ℂ) :
    ∑ h ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊), u h * cauchyInner x d Y h =
      ∑ p ∈ d.labels x, ∑ m ∈ d.mRange, ∑ n ∈ d.nRange,
        if (∏ i, p i) ∣ m * n - 1 then
          cauchyWeight x d Y p m n * u ((m * n - 1) / ∏ i, p i)
        else 0 := by
  simp only [cauchyInner, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have ha := hpos p hp
  have h2 := hmn m hm n hn
  by_cases hdvd : (∏ i, p i) ∣ m * n - 1
  ·
    obtain ⟨h₀, hh₀⟩ := hdvd
    rw [ite_eq_left ⟨h₀, hh₀⟩, hh₀, Nat.mul_div_cancel_left _ ha]
    have h₀1 : 1 ≤ h₀ := by
      rcases Nat.eq_zero_or_pos h₀ with rfl | h
      · omega
      · exact h
    have h₀M : h₀ ≤ ⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊ := by
      have : h₀ ≤ (∏ i, p i) * h₀ := Nat.le_mul_of_pos_left _ ha
      have := Nat.mul_le_mul (mem_Icc.1 hm).2 (mem_Icc.1 hn).2
      omega
    rw [sum_eq_single h₀]
    · rw [ite_eq_left rfl, mul_comm]
    · intro h _ hne
      rw [ite_eq_right, mul_zero]
      exact fun heq => hne (Nat.eq_of_mul_eq_mul_left ha heq).symm
    · exact fun hnot => absurd (mem_Icc.2 ⟨h₀1, h₀M⟩) hnot
  · rw [ite_eq_right hdvd]
    refine sum_eq_zero fun h _ => ?_
    rw [ite_eq_right, mul_zero]
    exact fun heq => hdvd ⟨h, heq⟩
theorem typeIISum_eq_labels {q C CX alo ahi g x: ℝ} {d: Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) :
    typeIISum q x d = ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ p ∈ d.labels x,
      (((d.bandMass x)⁻¹ * q ^ ((bandCount x d (m * n - 1) : ℤ) - K) : ℝ) : ℂ) *
        (if (∏ i, p i) ∣ m * n - 1 then
          d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0) := by
  unfold typeIISum
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [markedWeight_eq_sum_labels, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [prod_ite_dvd_eq hdisj hp]
  split_ifs with hdvd
  ·
    obtain ⟨h, hh⟩ := hdvd
    have hpos : 0 < ∏ i, p i := by
      rcases Nat.eq_zero_or_pos (∏ i, p i) with h0 | h0
      · rw [h0, zero_mul] at hh
        rw [hh] at *
        exact absurd h0 (by
          rw [prod_eq_zero_iff]; push Not
          exact fun i _ => (mem_filter.1 (Fintype.mem_piFinset.1 hp i)).2.ne_zero)
      · exact h0
    rw [hh, Nat.mul_div_cancel_left _ hpos, F_labelProd_mul hd hp]
    unfold bandCount
    push_cast
    ring
  · simp
theorem sum_dyadic_eq {q x: ℝ} {d: Data K} {J: ℕ}
    (hpos : ∀ p ∈ d.labels x, 0 < ∏ i, p i)
    (hJ : ∀ p ∈ d.labels x, 2 ≤ ∏ i, p i ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 ^ J)
    (hmn : ∀ m ∈ d.mRange, ∀ n ∈ d.nRange, 2 ≤ m * n) :
    ∑ j ∈ range J, ∑ h ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊),
        (d.F h * ((q ^ bandCount x d h : ℝ) : ℂ)) * cauchyInner x d (2 ^ j) h =
      ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ p ∈ d.labels x,
        (((d.bandMass x)⁻¹ * q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ) *
          (if (∏ i, p i) ∣ m * n - 1 then
            d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0) := by
  simp_rw [sum_mul_cauchyInner _ hpos hmn]
  rw [sum_comm]
  have hinner : ∀ p ∈ d.labels x, ∀ m n : ℕ,
      ∑ j ∈ range J, (if (∏ i, p i) ∣ m * n - 1 then
          cauchyWeight x d (2 ^ j) p m n *
            (d.F ((m * n - 1) / ∏ i, p i) *
              ((q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ))
        else 0) =
      (((d.bandMass x)⁻¹ * q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ) *
        (if (∏ i, p i) ∣ m * n - 1 then
          d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0) := by
    intro p hp m n
    split_ifs
    · simp only [cauchyWeight]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      simp_rw [Complex.ofReal_mul]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum,
        sum_dyadicBump_eq_one (by exact_mod_cast (hJ p hp).1) (hJ p hp).2]
      push_cast
      ring
    · simp
  calc _ = ∑ p ∈ d.labels x, ∑ m ∈ d.mRange, ∑ n ∈ d.nRange,
        (((d.bandMass x)⁻¹ * q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ) *
          (if (∏ i, p i) ∣ m * n - 1 then
            d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0) := by
        refine sum_congr rfl fun p hp => ?_
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun n _ => hinner p hp m n
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
theorem norm_squareful_le {q C CX alo ahi g x: ℝ} (hq: 0 < q) (hq₁: q < 1) {d: Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (m n : ℕ) :
    ‖∑ p ∈ d.labels x,
        ((((d.bandMass x)⁻¹ * q ^ ((bandCount x d (m * n - 1) : ℤ) - K) : ℝ) : ℂ) -
          (((d.bandMass x)⁻¹ * q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ)) *
        (if (∏ i, p i) ∣ m * n - 1 then
          d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0)‖ ≤
      ‖d.α m‖ * ‖d.β n‖ * ((2 / (1 - q)) ^ K *
        ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0) := by
  set N := m * n - 1
  have hVpos : 0 < (d.bandMass x)⁻¹ :=
    inv_pos.2 (prod_pos fun i _ => by linarith [hV i])
  set sN : ℝ := if ∃ i, ∃ r ∈ band x (d.a i), r ^ 2 ∣ N then 1 else 0
  have hsN : sN ≤ ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ N then (1 : ℝ) else 0 := by
    simp only [sN]
    split_ifs with hex
    · obtain ⟨i, r, hr, hr2⟩ := hex
      calc (1 : ℝ) = if r ^ 2 ∣ N then 1 else 0 := by rw [ite_eq_left hr2]
        _ ≤ ∑ r ∈ band x (d.a i), if r ^ 2 ∣ N then (1 : ℝ) else 0 :=
            single_le_sum (f := fun r => if r ^ 2 ∣ N then (1 : ℝ) else 0)
              (fun r _ => by positivity) hr
        _ ≤ _ := single_le_sum (f := fun i => ∑ r ∈ band x (d.a i),
              if r ^ 2 ∣ N then (1 : ℝ) else 0) (fun i _ => sum_nonneg fun r _ => by positivity)
              (mem_univ i)
    · exact sum_nonneg fun i _ => sum_nonneg fun r _ => by positivity
  have hdiff : ∀ p ∈ d.labels x, (∏ i, p i) ∣ N →
      |q ^ ((bandCount x d N : ℤ) - K) - q ^ bandCount x d (N / ∏ i, p i)| ≤
        q ^ ((bandCount x d N : ℤ) - K) * sN := by
    intro p hp hdvd
    obtain ⟨h, hh⟩ := hdvd
    have hp' : ∀ i, p i ∈ band x (d.a i) := Fintype.mem_piFinset.1 hp
    have hpos : 0 < ∏ i, p i :=
      prod_pos fun i _ => (mem_filter.1 (hp' i)).2.pos
    rw [hh, Nat.mul_div_cancel_left _ hpos]
    by_cases hnd : ∀ i, ¬ p i ∣ h
    · rw [bandCount_labelProd_mul hdisj hp hnd]
      push_cast
      rw [add_sub_cancel_right, zpow_natCast, sub_self, abs_zero]
      exact mul_nonneg (pow_nonneg hq.le _) (by simp only [sN]; split_ifs <;> norm_num)
    · push Not at hnd
      obtain ⟨i, hi⟩ := hnd
      have hs : sN = 1 := by
        refine ite_eq_left ⟨i, p i, hp' i, ?_⟩
        rw [hh, sq]
        exact Nat.mul_dvd_mul (dvd_prod_of_mem p (mem_univ i)) hi
      rw [hs, mul_one]
      have hle := bandCount_labelProd_mul_le hdisj hp h
      have h₁ : q ^ bandCount x d h ≤ q ^ ((bandCount x d ((∏ i, p i) * h) : ℤ) - K) := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right_of_le_one₀ hq hq₁.le (by omega)
      rw [abs_le]
      constructor <;> nlinarith [pow_nonneg hq.le (bandCount x d h),
        zpow_nonneg hq.le ((bandCount x d ((∏ i, p i) * h) : ℤ) - K)]
  calc _ ≤ ∑ p ∈ d.labels x, ‖((((d.bandMass x)⁻¹ * q ^ ((bandCount x d N : ℤ) - K) : ℝ) : ℂ) -
          (((d.bandMass x)⁻¹ * q ^ bandCount x d (N / ∏ i, p i) : ℝ) : ℂ)) *
        (if (∏ i, p i) ∣ N then d.α m * d.β n * d.F (N / ∏ i, p i) else 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ d.labels x, ‖d.α m‖ * ‖d.β n‖ * sN *
          ((d.bandMass x)⁻¹ * q ^ ((bandCount x d N : ℤ) - K) *
            ∏ i, (if p i ∣ N then (1 : ℝ) else 0)) := by
        refine sum_le_sum fun p hp => ?_
        rw [prod_ite_dvd_eq hdisj hp]
        split_ifs with hdvd
        · rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub,
            abs_mul, abs_of_pos hVpos, norm_mul, norm_mul]
          have hF : ‖d.F (N / ∏ i, p i)‖ ≤ 1 := hd.F_le _
          have := hdiff p hp hdvd
          calc (d.bandMass x)⁻¹ * |q ^ ((bandCount x d N : ℤ) - K) -
                q ^ bandCount x d (N / ∏ i, p i)| * (‖d.α m‖ * ‖d.β n‖ * ‖d.F (N / ∏ i, p i)‖)
              ≤ (d.bandMass x)⁻¹ * (q ^ ((bandCount x d N : ℤ) - K) * sN) *
                  (‖d.α m‖ * ‖d.β n‖ * 1) := by gcongr
            _ = _ := by ring
        · simp
    _ = ‖d.α m‖ * ‖d.β n‖ * sN * markedWeight Finset.univ q (fun i => band x (d.a i)) N := by
        rw [markedWeight_eq_sum_labels, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun p _ => ?_
        simp only [bandCount]
        ring
    _ ≤ ‖d.α m‖ * ‖d.β n‖ * ((2 / (1 - q)) ^ K *
          ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ N then (1 : ℝ) else 0) := by
        have hW := markedWeight_le hq hq₁ hV N
        have hW0 : 0 ≤ markedWeight Finset.univ q (fun i => band x (d.a i)) N := by
          rw [TypeII.markedWeight_eq_prod hq.ne']
          exact prod_nonneg fun i _ => TypeII.bandWeight_nonneg hq _ _ _
        have hsN0 : 0 ≤ sN := by simp only [sN]; split_ifs <;> norm_num
        have key : sN * markedWeight Finset.univ q (fun i => band x (d.a i)) N ≤
            (2 / (1 - q)) ^ K *
              ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ N then (1 : ℝ) else 0 := by
          rw [mul_comm ((2 / (1 - q)) ^ K)]
          exact mul_le_mul hsN hW hW0 (le_trans hsN0 hsN)
        calc ‖d.α m‖ * ‖d.β n‖ * sN * markedWeight Finset.univ q (fun i => band x (d.a i)) N
            = ‖d.α m‖ * ‖d.β n‖ * (sN * markedWeight Finset.univ q
                (fun i => band x (d.a i)) N) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
theorem sum_comm₄ {α β γ δ M: Type*} [AddCommMonoid M] (A: Finset α) (B: Finset β)
    (C : Finset γ) (D : γ → Finset δ) (f : α → β → γ → δ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ e ∈ D c, f a b c e =
      ∑ c ∈ C, ∑ e ∈ D c, ∑ a ∈ A, ∑ b ∈ B, f a b c e := by
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ e ∈ D c, ∑ b ∈ B, f a b c e := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_comm
theorem norm_error_le {q C CX alo ahi g x: ℝ} (hq: 0 < q) (hq₁: q < 1) {d: Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hL : 1 ≤ Real.log x)
    (hHm : 1 ≤ d.Hm) (hHn : 1 ≤ d.Hn) :
    ‖∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ p ∈ d.labels x,
        ((((d.bandMass x)⁻¹ * q ^ ((bandCount x d (m * n - 1) : ℤ) - K) : ℝ) : ℂ) -
          (((d.bandMass x)⁻¹ * q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ)) *
        (if (∏ i, p i) ∣ m * n - 1 then
          d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0)‖ ≤
      (2 / (1 - q)) ^ K * K * Real.log x ^ (2 * C) * d.X *
        (8 * Real.exp (-Real.log x ^ alo) + 2 * Real.exp (2 * Real.log x ^ ahi) / d.Hn) := by
  set L := Real.log x
  set CW : ℝ := (2 / (1 - q)) ^ K
  have hCW : 0 ≤ CW := pow_nonneg (div_nonneg zero_le_two (by linarith)) _
  have hα : ∀ m, ‖d.α m‖ ≤ L ^ C := fun m => by
    by_cases h : d.α m = 0
    · rw [h, norm_zero]; positivity
    · exact (hd.α_supp m h).2.2.2
  have hβ : ∀ n, ‖d.β n‖ ≤ L ^ C := fun n => by
    by_cases h : d.β n = 0
    · rw [h, norm_zero]; positivity
    · exact (hd.β_supp n h).2.2.2
  have hmR : (d.mRange.card : ℝ) ≤ 2 * d.Hm := by
    unfold Data.mRange
    rw [Nat.card_Icc]
    have h1 := Nat.floor_le (show 0 ≤ 2 * d.Hm by linarith)
    have h2 := Nat.le_ceil d.Hm
    rcases le_or_gt ⌈d.Hm⌉₊ (⌊2 * d.Hm⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
      linarith
  have hnR : ((⌊2 * d.Hn⌋₊ + 1 - ⌈d.Hn⌉₊ : ℕ) : ℝ) ≤ 2 * d.Hn := by
    have h1 := Nat.floor_le (show 0 ≤ 2 * d.Hn by linarith)
    have h2 := Nat.le_ceil d.Hn
    rcases le_or_gt ⌈d.Hn⌉₊ (⌊2 * d.Hn⌋₊ + 1) with h | h
    · rw [Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
      linarith
  have hpairs : ∀ i, ∀ r ∈ band x (d.a i), ∑ m ∈ d.mRange, ∑ n ∈ d.nRange,
      (if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0) ≤ 2 * d.Hm * (2 * d.Hn / r ^ 2 + 1) := by
    intro i r hr
    have hrpos : 0 < r := (mem_filter.1 hr).2.pos
    calc ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, (if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0)
        ≤ ∑ _m ∈ d.mRange, (2 * d.Hn / r ^ 2 + 1) := by
          refine sum_le_sum fun m hm => ?_
          have hm0 : 0 < m := by
            have := (mem_Icc.1 hm).1
            have : 1 ≤ ⌈d.Hm⌉₊ := Nat.one_le_iff_ne_zero.2 (by positivity)
            omega
          rw [← sum_filter, sum_const, nsmul_one]
          have hA : 0 < ⌈d.Hn⌉₊ := by positivity
          calc (((d.nRange.filter fun n => r ^ 2 ∣ m * n - 1).card : ℕ) : ℝ)
              ≤ ((⌊2 * d.Hn⌋₊ + 1 - ⌈d.Hn⌉₊ : ℕ) : ℝ) / ((r ^ 2 : ℕ) : ℝ) + 1 :=
                card_filter_dvd_mul_sub_one_le (by positivity) hm0 hA
            _ ≤ 2 * d.Hn / r ^ 2 + 1 := by
                push_cast
                gcongr
      _ = d.mRange.card * (2 * d.Hn / r ^ 2 + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * d.Hm * (2 * d.Hn / r ^ 2 + 1) := by gcongr
  have hband : ∀ i, ∑ r ∈ band x (d.a i), (2 * d.Hn / (r : ℝ) ^ 2 + 1) ≤
      4 * d.Hn * Real.exp (-L ^ alo) + Real.exp (2 * L ^ ahi) := by
    intro i
    have ha := hd.window i
    rw [sum_add_distrib, sum_const, nsmul_one]
    have h1 : ∑ r ∈ band x (d.a i), 2 * d.Hn / (r : ℝ) ^ 2 ≤ 4 * d.Hn * Real.exp (-L ^ alo) := by
      calc ∑ r ∈ band x (d.a i), 2 * d.Hn / (r : ℝ) ^ 2
          = 2 * d.Hn * ∑ r ∈ band x (d.a i), 1 / (r : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact sum_congr rfl fun r _ => by ring
        _ ≤ 2 * d.Hn * (2 * Real.exp (-L ^ d.a i)) := by
            gcongr; exact sum_band_inv_sq_le x (d.a i)
        _ ≤ 4 * d.Hn * Real.exp (-L ^ alo) := by
            have : Real.exp (-L ^ d.a i) ≤ Real.exp (-L ^ alo) :=
              Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hL ha.1))
            nlinarith
    have h2 : ((band x (d.a i)).card : ℝ) ≤ Real.exp (2 * L ^ ahi) :=
      (card_band_le x (d.a i)).trans (Real.exp_le_exp.2 (by
        have := Real.rpow_le_rpow_of_exponent_le hL ha.2
        linarith))
    linarith
  calc _ ≤ ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ‖d.α m‖ * ‖d.β n‖ * (CW *
        ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
        exact norm_squareful_le hq hq₁ hd hdisj hV m n
    _ ≤ ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, L ^ C * L ^ C * (CW *
        ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0) := by
        refine sum_le_sum fun m _ => sum_le_sum fun n _ => ?_
        have : 0 ≤ CW * ∑ i, ∑ r ∈ band x (d.a i), if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0 :=
          mul_nonneg hCW (sum_nonneg fun i _ => sum_nonneg fun r _ => by positivity)
        gcongr
        · exact hα m
        · exact hβ n
    _ = L ^ C * L ^ C * CW * ∑ i, ∑ r ∈ band x (d.a i),
          ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, (if r ^ 2 ∣ m * n - 1 then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [sum_comm₄]
        exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => sum_congr rfl fun m _ =>
          sum_congr rfl fun n _ => by ring
    _ ≤ L ^ C * L ^ C * CW * ∑ i, ∑ r ∈ band x (d.a i),
          2 * d.Hm * (2 * d.Hn / (r : ℝ) ^ 2 + 1) := by
        gcongr with i _ r hr
        exact hpairs i r hr
    _ ≤ L ^ C * L ^ C * CW * ∑ _i : Fin K,
          2 * d.Hm * (4 * d.Hn * Real.exp (-L ^ alo) + Real.exp (2 * L ^ ahi)) := by
        gcongr with i
        rw [← Finset.mul_sum]
        gcongr
        exact hband i
    _ = CW * K * L ^ (2 * C) * d.X *
          (8 * Real.exp (-L ^ alo) + 2 * Real.exp (2 * L ^ ahi) / d.Hn) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          show 2 * C = C + C by ring, Real.rpow_add (by linarith)]
        unfold Data.X
        field_simp
        ring
theorem cauchy_reduction {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hK : 1 ≤ K) (hg : 0 < g) (C' : ℝ) :
    ∃ C₁ : ℝ, ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      (∀ j : ℕ, ‖cauchySquare x d (2 ^ j)‖ ≤
        C' * d.X * 2 ^ j * Real.log x ^ (-squarePrec Dstar)) →
      ‖typeIISum q x d‖ ≤ C₁ * d.X * Real.log x ^ (-Dstar) := by
  set CW : ℝ := (2 / (1 - q)) ^ K
  have hCW : 0 ≤ CW := pow_nonneg (div_nonneg zero_le_two (by linarith)) _
  have hlog := Real.tendsto_log_atTop
  have E1 : ∀ᶠ x : ℝ in atTop, 2 * K * Real.log x ^ ahi / Real.log 2 + 1 ≤ Real.log x := by
    have hc : 0 ≤ 2 * K / Real.log 2 := by positivity
    filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp hlog).eventually_ge_atTop
      (2 * K / Real.log 2 + 1), hlog.eventually_ge_atTop 1] with x hx hL
    have h45 : 2 * K / Real.log 2 + 1 ≤ Real.log x ^ (4 / 5 : ℝ) := hx
    have h15 : 1 ≤ Real.log x ^ (1 / 5 : ℝ) := Real.one_le_rpow hL (by norm_num)
    have hah : Real.log x ^ ahi ≤ Real.log x ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL hahi.le
    have hsplit : Real.log x = Real.log x ^ (1 / 5 : ℝ) * Real.log x ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc 2 * K * Real.log x ^ ahi / Real.log 2 + 1
        = 2 * K / Real.log 2 * Real.log x ^ ahi + 1 := by ring
      _ ≤ 2 * K / Real.log 2 * Real.log x ^ (1 / 5 : ℝ) + Real.log x ^ (1 / 5 : ℝ) := by
          gcongr
      _ = Real.log x ^ (1 / 5 : ℝ) * (2 * K / Real.log 2 + 1) := by ring
      _ ≤ Real.log x ^ (1 / 5 : ℝ) * Real.log x ^ (4 / 5 : ℝ) := by gcongr
      _ = Real.log x := hsplit.symm
  have E2 : ∀ᶠ x : ℝ in atTop, CW * K * Real.log x ^ (2 * C) *
      (8 * Real.exp (-Real.log x ^ alo) +
        2 * Real.exp (2 * Real.log x ^ ahi) / Real.exp (Real.log x ^ (99 / 100 : ℝ))) ≤
      Real.log x ^ (-Dstar) := by
    set s := 10 * (2 * C + Dstar)
    have hu := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hlog
    have hgap := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100 - 1 / 5)).comp hlog
    filter_upwards [((tendsto_exp_div_rpow_atTop s).comp hu).eventually_ge_atTop
      (10 * CW * K + 1), hgap.eventually_ge_atTop 3, hlog.eventually_ge_atTop 1]
      with x hx hg3 hL
    have hg3' : 3 ≤ Real.log x ^ (99 / 100 - 1 / 5 : ℝ) := hg3
    have hL0 : 0 < Real.log x := by linarith
    set u := Real.log x ^ (1 / 10 : ℝ)
    have hu0 : 0 < u := by positivity
    have hx' : 10 * CW * K + 1 ≤ Real.exp u / u ^ s := hx
    have hus : u ^ s = Real.log x ^ (2 * C + Dstar) := by
      rw [← Real.rpow_mul hL0.le]; congr 1; ring
    have hexp : 10 * CW * K * Real.log x ^ (2 * C + Dstar) ≤ Real.exp u := by
      rw [← hus]
      have := (le_div_iff₀ (by positivity : 0 < u ^ s)).1 hx'
      nlinarith [Real.rpow_nonneg hu0.le s]
    have hu_le : u ≤ Real.log x ^ alo :=
      Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    have h₁ : Real.exp (-Real.log x ^ alo) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    have h₂ : 2 * Real.exp (2 * Real.log x ^ ahi) / Real.exp (Real.log x ^ (99 / 100 : ℝ)) ≤
        2 * Real.exp (-u) := by
      rw [div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add]
      gcongr
      have hah : Real.log x ^ ahi ≤ Real.log x ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL hahi.le
      have hu15 : u ≤ Real.log x ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      have hsplit : Real.log x ^ (99 / 100 : ℝ) =
          Real.log x ^ (1 / 5 : ℝ) * Real.log x ^ (99 / 100 - 1 / 5 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      have h15 : 0 ≤ Real.log x ^ (1 / 5 : ℝ) := by positivity
      have h3 : 3 * Real.log x ^ (1 / 5 : ℝ) ≤ Real.log x ^ (99 / 100 : ℝ) := by
        rw [hsplit]; nlinarith
      linarith
    have hLD : Real.log x ^ (2 * C) * Real.log x ^ Dstar = Real.log x ^ (2 * C + Dstar) :=
      (Real.rpow_add hL0 _ _).symm
    have hLn : Real.log x ^ (-Dstar) * Real.log x ^ Dstar = 1 := by
      rw [← Real.rpow_add hL0]; simp
    have hDpos : 0 < Real.log x ^ Dstar := by positivity
    rw [← mul_le_mul_iff_of_pos_right hDpos, hLn]
    calc CW * K * Real.log x ^ (2 * C) * (8 * Real.exp (-Real.log x ^ alo) +
          2 * Real.exp (2 * Real.log x ^ ahi) / Real.exp (Real.log x ^ (99 / 100 : ℝ))) *
          Real.log x ^ Dstar
        ≤ CW * K * Real.log x ^ (2 * C) * (8 * Real.exp (-u) + 2 * Real.exp (-u)) *
            Real.log x ^ Dstar := by gcongr
      _ = 10 * CW * K * Real.log x ^ (2 * C + Dstar) * Real.exp (-u) := by
          rw [← hLD]; ring
      _ ≤ Real.exp u * Real.exp (-u) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have E3 : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.exp (Real.log x ^ (99 / 100 : ℝ)) := by
    filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).comp
      hlog).eventually_ge_atTop 1] with x hx
    have hx' : (1 : ℝ) ≤ Real.log x ^ (99 / 100 : ℝ) := hx
    linarith [Real.add_one_le_exp (Real.log x ^ (99 / 100 : ℝ))]
  refine ⟨2 * Real.sqrt |C'| + 1, ?_⟩
  filter_upwards [eventually_band_disjoint hg, eventually_harmonicMass_band halo.le, E1, E2, E3,
    hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with x hE1 hE2 hJL hE2' hE3 hL hx1
  intro d hd hQ
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hE1 _ _ (hd.gap i j h)
    · exact (hE1 _ _ (hd.gap j i h)).symm
  have hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hE2 _ (hd.window i).1).1
  have hγx : Real.exp (L ^ (99 / 100 : ℝ)) ≤ x ^ d.γ := by
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < x by linarith) d.γ, Real.exp_le_exp]
    calc L ^ (99 / 100 : ℝ) = L * L ^ (-(1 / 100) : ℝ) := by
          rw [← Real.rpow_one_add' hL0.le (by norm_num)]; norm_num
      _ ≤ L * d.γ := by gcongr; exact hd.γ_ge
  have hHm : Real.exp (L ^ (99 / 100 : ℝ)) ≤ d.Hm := hγx.trans hd.Hm_ge
  have hHn : Real.exp (L ^ (99 / 100 : ℝ)) ≤ d.Hn := hγx.trans hd.Hn_ge
  have hX : 0 < d.X := by unfold Data.X; nlinarith
  set J := ⌈2 * K * L ^ ahi / Real.log 2⌉₊
  have hlabel : ∀ p ∈ d.labels x, 2 ≤ ∏ i, p i ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 ^ J := by
    intro p hp
    have hp' : ∀ i, p i ∈ band x (d.a i) := Fintype.mem_piFinset.1 hp
    have hprime : ∀ i, (p i).Prime := fun i => (mem_filter.1 (hp' i)).2
    constructor
    · calc 2 ≤ p ⟨0, hK⟩ := (hprime _).two_le
        _ ≤ ∏ i, p i := Finset.single_le_prod (fun i _ => (hprime i).one_lt.le) (mem_univ _)
    · rw [Nat.cast_prod]
      refine (labelProduct_bounds hp').2.trans ?_
      have hsum : ∑ i, L ^ d.a i ≤ K * L ^ ahi := by
        calc ∑ i, L ^ d.a i ≤ ∑ _i : Fin K, L ^ ahi :=
              sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_le hL (hd.window i).2
          _ = K * L ^ ahi := by simp
      calc Real.exp (2 * ∑ i, L ^ d.a i) ≤ Real.exp (J * Real.log 2) := by
            rw [Real.exp_le_exp]
            have := Nat.le_ceil (2 * K * L ^ ahi / Real.log 2)
            rw [div_le_iff₀ (Real.log_pos one_lt_two)] at this
            linarith
        _ = 2 ^ J := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm]
  have hpos : ∀ p ∈ d.labels x, 0 < ∏ i, p i := fun p hp => by linarith [(hlabel p hp).1]
  have hmn : ∀ m ∈ d.mRange, ∀ n ∈ d.nRange, 2 ≤ m * n := by
    intro m hm n hn
    have h1 : 2 ≤ m := by
      have := (mem_Icc.1 hm).1
      have h2 : (2 : ℝ) ≤ ⌈d.Hm⌉₊ := (hE3.trans hHm).trans (Nat.le_ceil _)
      have : 2 ≤ ⌈d.Hm⌉₊ := by exact_mod_cast h2
      omega
    have h2 : 1 ≤ n := by
      have := (mem_Icc.1 hn).1
      have : 1 ≤ ⌈d.Hn⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne'
      omega
    nlinarith
  set u : ℕ → ℂ := fun h => d.F h * ((q ^ bandCount x d h : ℝ) : ℂ)
  set S := ∑ j ∈ range J, ∑ h ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊), u h * cauchyInner x d (2 ^ j) h
  set E := ∑ m ∈ d.mRange, ∑ n ∈ d.nRange, ∑ p ∈ d.labels x,
    ((((d.bandMass x)⁻¹ * q ^ ((bandCount x d (m * n - 1) : ℤ) - K) : ℝ) : ℂ) -
      (((d.bandMass x)⁻¹ * q ^ bandCount x d ((m * n - 1) / ∏ i, p i) : ℝ) : ℂ)) *
    (if (∏ i, p i) ∣ m * n - 1 then d.α m * d.β n * d.F ((m * n - 1) / ∏ i, p i) else 0)
  have hdecomp : typeIISum q x d = S + E := by
    have hS2 : S = _ := sum_dyadic_eq (q := q) hpos hlabel hmn
    rw [typeIISum_eq_labels hd hdisj, hS2]
    simp only [E, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun p _ => ?_
    ring
  have hE : ‖E‖ ≤ d.X * L ^ (-Dstar) := by
    have h₁ := norm_error_le hq hq₁ hd hdisj hV hL (by linarith) (by linarith)
    have h₂ : 2 * Real.exp (2 * L ^ ahi) / d.Hn ≤
        2 * Real.exp (2 * L ^ ahi) / Real.exp (L ^ (99 / 100 : ℝ)) := by gcongr
    calc ‖E‖ ≤ CW * K * L ^ (2 * C) * d.X *
          (8 * Real.exp (-L ^ alo) + 2 * Real.exp (2 * L ^ ahi) / d.Hn) := h₁
      _ ≤ CW * K * L ^ (2 * C) * d.X *
          (8 * Real.exp (-L ^ alo) + 2 * Real.exp (2 * L ^ ahi) / Real.exp (L ^ (99 / 100 : ℝ))) := by
          gcongr
      _ = CW * K * L ^ (2 * C) *
          (8 * Real.exp (-L ^ alo) + 2 * Real.exp (2 * L ^ ahi) / Real.exp (L ^ (99 / 100 : ℝ))) *
            d.X := by ring
      _ ≤ L ^ (-Dstar) * d.X := by gcongr
      _ = d.X * L ^ (-Dstar) := mul_comm _ _
  have hSj : ∀ j : ℕ, ‖∑ h ∈ Icc 1 (⌊2 * d.Hm⌋₊ * ⌊2 * d.Hn⌋₊), u h * cauchyInner x d (2 ^ j) h‖ ≤
      2 * Real.sqrt |C'| * d.X * L ^ (-(Dstar + 1)) := by
    intro j
    have hu : ∀ h, ‖u h‖ ≤ 1 := fun h => by
      simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hq.le _)]
      calc ‖d.F h‖ * q ^ bandCount x d h ≤ 1 * 1 :=
            mul_le_mul (hd.F_le h) (pow_le_one₀ hq.le hq₁.le) (pow_nonneg hq.le _) zero_le_one
        _ = 1 := one_mul 1
    have h₁ := norm_sum_mul_cauchyInner_sq_le (pow_pos two_pos j) (by linarith) (by linarith)
      hpos u hu
    have h₂ := hQ j
    have hb : 0 ≤ 2 * Real.sqrt |C'| * d.X * L ^ (-(Dstar + 1)) := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hb two_ne_zero).1 ?_
    calc _ ≤ 4 * d.X / 2 ^ j * ‖cauchySquare x d (2 ^ j)‖ := h₁
      _ ≤ 4 * d.X / 2 ^ j * (|C'| * d.X * 2 ^ j * L ^ (-squarePrec Dstar)) := by
          gcongr
          exact h₂.trans (by gcongr; exact le_abs_self _)
      _ = (2 * Real.sqrt |C'| * d.X * L ^ (-(Dstar + 1))) ^ 2 := by
          have hL2 : (L ^ (-(Dstar + 1))) ^ 2 = L ^ (-squarePrec Dstar) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, squarePrec]
            congr 1
            push_cast
            ring
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), hL2]
          field_simp
          ring
  have hS : ‖S‖ ≤ 2 * Real.sqrt |C'| * d.X * L ^ (-Dstar) := by
    calc ‖S‖ ≤ ∑ j ∈ range J, 2 * Real.sqrt |C'| * d.X * L ^ (-(Dstar + 1)) :=
          (norm_sum_le _ _).trans (sum_le_sum fun j _ => hSj j)
      _ = J * (2 * Real.sqrt |C'| * d.X * L ^ (-(Dstar + 1))) := by simp
      _ ≤ L * (2 * Real.sqrt |C'| * d.X * L ^ (-(Dstar + 1))) := by
          gcongr
          have := Nat.ceil_lt_add_one (show 0 ≤ 2 * K * L ^ ahi / Real.log 2 by positivity)
          linarith
      _ = 2 * Real.sqrt |C'| * d.X * L ^ (-Dstar) := by
          rw [show -Dstar = 1 + -(Dstar + 1) by ring, Real.rpow_add hL0, Real.rpow_one]
          ring
  calc ‖typeIISum q x d‖ = ‖S + E‖ := by rw [hdecomp]
    _ ≤ ‖S‖ + ‖E‖ := norm_add_le _ _
    _ ≤ 2 * Real.sqrt |C'| * d.X * L ^ (-Dstar) + d.X * L ^ (-Dstar) := add_le_add hS hE
    _ = (2 * Real.sqrt |C'| + 1) * d.X * L ^ (-Dstar) := by ring
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
