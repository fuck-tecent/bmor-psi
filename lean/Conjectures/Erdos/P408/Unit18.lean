import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Int.Star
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
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups} {F: FixedData} {n: ℕ} {rho: ℝ} {i: Fin (n + 1)}
  {g : P.BigGroup} {s0 t0 : P.Memory g.val}
  {A : Finset (Fin s0.card)} {b : Fin (t0.card + 1)}
  {p : Fin b.val → P.Prime g.val}
lemma abs_singleWeight_eq {P: PrimeGroups} (F: FixedData) (n: ℕ) (rho: ℝ)
    (hrho : 0 < rho) (i : Fin (n + 1)) (g : P.BigGroup)
    (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card)) (b : Fin (t0.card + 1))
    (p : Fin b.val → P.Prime g.val)
    (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val) :
    |singleWeight F n rho i g s0 t0 A b p| =
    (eta F n i / rho) ^ A.card *
    (visitQ F.q n i / rho ^ (2 : ℕ)) ^
      ((zeroMemoryIndices s0).card - A.card) *
    ((b.val.factorial : ℝ)⁻¹) *
    (eta F n i * P.V g.val / rho) ^ b.val *
    ∏ h : Fin b.val, tiltedMu F P n g.val (p h) := by
  unfold singleWeight
  have heta : 0 < eta F n i := eta_pos F n i
  have hQ : 0 < visitQ F.q n i := visitQ_pos F n i
  have hrho2 : 0 < rho ^ (2 : ℕ) := pow_pos hrho 2
  have hQr : 0 < visitQ F.q n i / rho ^ (2 : ℕ) := div_pos hQ hrho2
  have hfact : 0 < ((b.val.factorial : ℝ)⁻¹) := by
    apply inv_pos.mpr
    exact Nat.cast_pos.mpr (Nat.factorial_pos b.val)
  have hmu : 0 < ∏ h : Fin b.val, tiltedMu F P n g.val (p h) := by
    apply Finset.prod_pos
    intro h _
    exact tiltedMu_pos hV (hbase _)
  have her : 0 < eta F n i / rho := div_pos heta hrho
  have heVr : 0 < eta F n i * P.V g.val / rho :=
    div_pos (mul_pos heta hV) hrho
  have hneg1 : (-eta F n i / rho) = -(eta F n i / rho) := by ring
  have hneg2 : (-eta F n i * P.V g.val / rho) = -(eta F n i * P.V g.val / rho) := by ring
  rw [hneg1, hneg2]
  simp only [abs_mul, abs_pow, abs_neg, abs_of_pos her, abs_of_pos heVr,
    abs_of_pos hQr, abs_of_pos hfact, abs_of_pos hmu]
end Erdos821.P3Adj
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups} {g: P.BigGroup} (s u: P.Memory g.val)
def isZeroParticle (v: P.Particle g.val): Prop := v.2 = 0
instance : DecidablePred (isZeroParticle (P := P) (g := g)) := fun v =>
  inferInstanceAs (Decidable (v.2 = 0))
def Sv (s: P.Memory g.val) (v: P.Particle g.val): Finset (Fin s.card) :=
  Finset.univ.filter (fun i => memoryEntry s i = v)
lemma Sv_card (s: P.Memory g.val) (v: P.Particle g.val) :
    (Sv (P := P) (g := g) s v).card = s.count v := by
  unfold Sv
  exact (count_eq_card_filter s v).symm
lemma Sv_disjoint (s: P.Memory g.val) (v w: P.Particle g.val) (hvw: v ≠ w) :
    Disjoint (Sv (P := P) (g := g) s v) (Sv (P := P) (g := g) s w) := by
  unfold Sv
  apply Finset.disjoint_filter.mpr
  intro i _ hiv hiw
  exact hvw (hiv.symm.trans hiw)
lemma filter_sdiff_eq (A: Finset (Fin s.card)) (v: P.Particle g.val) :
    ((Finset.univ \ A).filter (fun i => memoryEntry s i = v))
    = ((Sv (P := P) (g := g) s v) \ A) := by
  unfold Sv
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto
lemma delete_count_Sv (A: Finset (Fin s.card)) (v: P.Particle g.val) :
    (deleteMemoryIndices s A).count v = (((Sv (P := P) (g := g) s v) \ A).card) := by
  rw [delete_count_eq s A v, filter_sdiff_eq s A v]
lemma mem_Sv_self (i: Fin s.card) :
    i ∈ Sv (P := P) (g := g) s (memoryEntry s i) := by
  unfold Sv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
lemma A_eq_biUnion (A: Finset (Fin s.card)) :
    A = Finset.univ.biUnion (fun v => (Sv (P := P) (g := g) s v) ∩ A) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    exact ⟨memoryEntry s i, mem_Sv_self s i, hi⟩
  · rintro ⟨v, _, hiA⟩
    exact hiA
lemma Sv_subset_zero (v: P.Particle g.val) (hv: isZeroParticle (P := P) (g := g) v) :
    Sv (P := P) (g := g) s v ⊆ zeroMemoryIndices s := by
  unfold Sv zeroMemoryIndices isZeroParticle at *
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [hi]
  exact hv
lemma Sv_disjoint_zero (v: P.Particle g.val) (hv: ¬ isZeroParticle (P := P) (g := g) v) :
    Disjoint (Sv (P := P) (g := g) s v) (zeroMemoryIndices s) := by
  unfold Sv zeroMemoryIndices isZeroParticle at *
  apply Finset.disjoint_filter.mpr
  intro i _ hiv hzero
  apply hv
  rw [← hiv]
  exact hzero
def fiberA: Finset (Finset (Fin s.card)) :=
  Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u)
def nonzeroPreserved: Prop :=
  ∀ v : P.Particle g.val, ¬ isZeroParticle v → u.count v = s.count v
lemma fiber_imp_inter_card (A: Finset (Fin s.card))
    (hA : A ∈ fiberA (P := P) (g := g) s u) (v : P.Particle g.val) :
    ((Sv (P := P) (g := g) s v) ∩ A).card = s.count v - u.count v := by
  have hmem : A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u := by
    simpa only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and] using hA
  have hcount : (deleteMemoryIndices s A).count v = u.count v := by
    rw [hmem.2]
  rw [delete_count_Sv s A v] at hcount
  have hSv : (Sv (P := P) (g := g) s v).card = s.count v := Sv_card s v
  have hsdiff : (((Sv (P := P) (g := g) s v) \ A).card)
      = (Sv (P := P) (g := g) s v).card - (A ∩ (Sv (P := P) (g := g) s v)).card := by
    rw [Finset.card_sdiff]
  have hcomm : (A ∩ (Sv (P := P) (g := g) s v)).card
      = ((Sv (P := P) (g := g) s v) ∩ A).card := by
    rw [Finset.inter_comm]
  have hle : ((Sv (P := P) (g := g) s v) ∩ A).card ≤ s.count v := by
    rw [← hSv]
    exact Finset.card_le_card Finset.inter_subset_left
  omega
lemma delete_le (A: Finset (Fin s.card)): deleteMemoryIndices s A ≤ s := by
  rw [Multiset.le_iff_count]
  intro v
  rw [delete_count_Sv s A v]
  have hsub : ((Sv (P := P) (g := g) s v) \ A) ⊆ (Sv (P := P) (g := g) s v) :=
    Finset.sdiff_subset
  have hcard := Finset.card_le_card hsub
  rw [Sv_card s v] at hcard
  exact hcard
lemma fiber_imp_valid (A: Finset (Fin s.card)) (hA: A ∈ fiberA (P := P) (g := g) s u) :
    nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s := by
  have hmem : A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u := by
    simpa only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and] using hA
  constructor
  · intro v hv
    have hdisj := Sv_disjoint_zero (P := P) (g := g) s v hv
    have hinter : ((Sv (P := P) (g := g) s v) ∩ A) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      rw [Finset.mem_inter] at hi
      have hiS := hi.1
      have hiA := hi.2
      have hiZ := hmem.1 hiA
      have hnot : i ∉ zeroMemoryIndices s := by
        have hdisj' : Disjoint (Sv (P := P) (g := g) s v) (zeroMemoryIndices s) := hdisj
        rw [Finset.disjoint_left] at hdisj'
        exact hdisj' hiS
      exact hnot hiZ
    have hinter_card : ((Sv (P := P) (g := g) s v) ∩ A).card = 0 := by
      rw [hinter, Finset.card_empty]
    have hinter_size := fiber_imp_inter_card (P := P) (g := g) s u A hA v
    rw [hinter_card] at hinter_size
    have hle : u.count v ≤ s.count v := by
      have hle' : (deleteMemoryIndices s A).count v ≤ s.count v := by
        have hle'' := delete_le (P := P) (g := g) s A
        rw [Multiset.le_iff_count] at hle''
        exact hle'' v
      rw [hmem.2] at hle'
      exact hle'
    omega
  · rw [← hmem.2]
    exact delete_le s A
lemma fiberA_card :
    (fiberA (P := P) (g := g) s u).card =
    if nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s then
      ∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v)
    else 0 := by
  by_cases hvalid : nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s
  · rw [ite_eq_left hvalid]
    obtain ⟨hpres, hle⟩ := hvalid
    have hcount_le : ∀ v : P.Particle g.val, u.count v ≤ s.count v := by
      rw [← Multiset.le_iff_count]
      exact hle
    let k : P.Particle g.val → ℕ := fun v => s.count v - u.count v
    let t : ∀ v : P.Particle g.val, Finset (Finset (Fin s.card)) :=
      fun v => Finset.powersetCard (k v) (Sv (P := P) (g := g) s v)
    let Pf : Finset (∀ v : P.Particle g.val, Finset (Fin s.card)) :=
      Fintype.piFinset t
    have hfw_mem : ∀ A ∈ fiberA (P := P) (g := g) s u,
        (fun v => (Sv (P := P) (g := g) s v) ∩ A) ∈ Pf := by
      intro A hA
      simp only [Pf, t, Fintype.mem_piFinset, Finset.mem_powersetCard]
      intro v
      constructor
      · exact Finset.inter_subset_left
      · exact fiber_imp_inter_card (P := P) (g := g) s u A hA v
    have hfw_inj : ∀ A1 ∈ fiberA (P := P) (g := g) s u,
        ∀ A2 ∈ fiberA (P := P) (g := g) s u,
        (fun v => (Sv (P := P) (g := g) s v) ∩ A1)
        = (fun v => (Sv (P := P) (g := g) s v) ∩ A2) → A1 = A2 := by
      intro A1 _ A2 _ heq
      have h1 := A_eq_biUnion (P := P) (g := g) s A1
      have h2 := A_eq_biUnion (P := P) (g := g) s A2
      have h12 : Finset.univ.biUnion (fun v => (Sv (P := P) (g := g) s v) ∩ A1)
          = Finset.univ.biUnion (fun v => (Sv (P := P) (g := g) s v) ∩ A2) := by
        rw [heq]
      rw [h1, h2, h12]
    have hfw_surj : ∀ D ∈ Pf, ∃ A, ∃ (_ : A ∈ fiberA (P := P) (g := g) s u),
        (fun v => (Sv (P := P) (g := g) s v) ∩ A) = D := by
      intro D hD
      have hDmem : ∀ v, D v ⊆ Sv (P := P) (g := g) s v ∧ (D v).card = k v := by
        intro v
        have hv : D v ∈ t v := by
          have hmem : D ∈ Pf := hD
          simp only [Pf, t, Fintype.mem_piFinset] at hmem
          exact hmem v
        simp only [t, k, Finset.mem_powersetCard] at hv
        exact hv
      let A0 : Finset (Fin s.card) := Finset.univ.biUnion D
      have hA0_mem : A0 ∈ fiberA (P := P) (g := g) s u := by
        have hA0_sub : A0 ⊆ zeroMemoryIndices s := by
          unfold A0
          apply Finset.biUnion_subset.mpr
          intro v _
          by_cases hvz : isZeroParticle (P := P) (g := g) v
          · exact Finset.Subset.trans (hDmem v).1 (Sv_subset_zero (P := P) (g := g) s v hvz)
          · have hk0 : k v = 0 := by
              simp only [k]
              have hpresv := hpres v hvz
              omega
            have hcard0 : (D v).card = 0 := by
              have hcard := (hDmem v).2
              simp only [k] at hcard ⊢
              have hpresv := hpres v hvz
              omega
            have hempty : D v = ∅ := Finset.card_eq_zero.mp hcard0
            rw [hempty]
            exact Finset.empty_subset _
        have hA0_del : deleteMemoryIndices s A0 = u := by
          apply Multiset.ext.mpr
          intro v
          rw [delete_count_Sv s A0 v]
          have hinter : ((Sv (P := P) (g := g) s v) ∩ A0) = D v := by
            apply Finset.ext
            intro x
            simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hxS, hxU⟩
              rw [Finset.mem_biUnion] at hxU
              obtain ⟨w, _, hxDw⟩ := hxU
              have hxSw : x ∈ Sv (P := P) (g := g) s w := (hDmem w).1 hxDw
              by_cases hvw : v = w
              · subst hvw
                exact hxDw
              · have hdisj := Sv_disjoint (P := P) (g := g) s v w hvw
                have hcontra : False := by
                  rw [Finset.disjoint_left] at hdisj
                  exact hdisj hxS hxSw
                exact False.elim hcontra
            · intro hxD
              have hxS : x ∈ Sv (P := P) (g := g) s v := (hDmem v).1 hxD
              have hxU : x ∈ Finset.univ.biUnion D := by
                rw [Finset.mem_biUnion]
                exact ⟨v, Finset.mem_univ v, hxD⟩
              exact ⟨hxS, hxU⟩
          have hcardD : (D v).card = k v := (hDmem v).2
          have hSv : (Sv (P := P) (g := g) s v).card = s.count v := Sv_card s v
          have hsdiff : (((Sv (P := P) (g := g) s v) \ A0).card)
              = (Sv (P := P) (g := g) s v).card - ((Sv (P := P) (g := g) s v) ∩ A0).card := by
            have h := Finset.card_sdiff (s := A0) (t := Sv (P := P) (g := g) s v)
            simp only [Finset.inter_comm] at h ⊢
            exact h
          rw [hsdiff, hinter, hcardD, hSv]
          simp only [k]
          have hle_v := hcount_le v
          omega
        simp only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hA0_sub, hA0_del⟩
      have hA0_eq : (fun v => (Sv (P := P) (g := g) s v) ∩ A0) = D := by
        apply funext
        intro v
        apply Finset.ext
        intro x
        simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxS, hxU⟩
          rw [Finset.mem_biUnion] at hxU
          obtain ⟨w, _, hxDw⟩ := hxU
          have hxSw : x ∈ Sv (P := P) (g := g) s w := (hDmem w).1 hxDw
          by_cases hvw : v = w
          · subst hvw
            exact hxDw
          · have hdisj := Sv_disjoint (P := P) (g := g) s v w hvw
            have hcontra : False := by
              rw [Finset.disjoint_left] at hdisj
              exact hdisj hxS hxSw
            exact False.elim hcontra
        · intro hxD
          have hxS : x ∈ Sv (P := P) (g := g) s v := (hDmem v).1 hxD
          have hxU : x ∈ Finset.univ.biUnion D := by
            rw [Finset.mem_biUnion]
            exact ⟨v, Finset.mem_univ v, hxD⟩
          exact ⟨hxS, hxU⟩
      exact ⟨A0, hA0_mem, hA0_eq⟩
    have hbij := Finset.card_bij (fun A _ => (fun v => (Sv (P := P) (g := g) s v) ∩ A))
      hfw_mem hfw_inj hfw_surj
    rw [hbij]
    simp only [Pf, t, k, Fintype.card_piFinset, Finset.card_powersetCard, Sv_card]
    apply Finset.prod_congr rfl
    intro v _
    rw [Nat.choose_symm (hcount_le v)]
  · rw [ite_eq_right hvalid]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro A hA
    exact hvalid (fiber_imp_valid s u A hA)
end Erdos821.P3Adj
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups} {g: P.BigGroup} {b: ℕ} (m: P.Memory g.val)
def fiberP (m: P.Memory g.val) (b: ℕ): Finset (Fin b → P.Prime g.val) :=
  Finset.univ.filter (fun p => zeroBirthBatch (P := P) (g := g.val) p = m)
def birthValid (m: P.Memory g.val) (b: ℕ): Prop :=
  m.card = b ∧ ∀ v : P.Particle g.val, v.2 ≠ 0 → m.count v = 0
lemma zero_of_mem_of_valid {m: P.Memory g.val} {b: ℕ}
    (hvalid : birthValid (P := P) (g := g) m b) {v : P.Particle g.val}
    (hv : v ∈ m) : v.2 = 0 := by
  by_contra hne
  have hpos : 0 < m.count v := Multiset.count_pos.mpr hv
  have hz := hvalid.2 v hne
  omega
lemma fiberP_card :
    (fiberP (P := P) (g := g) m b).card =
    if birthValid (P := P) (g := g) m b then
      b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial
    else 0 := by
  induction b generalizing m with
  | zero =>
    simp only [fiberP]
    by_cases h : birthValid (P := P) (g := g) m 0
    · rw [ite_eq_left h]
      have hcard : m.card = 0 := h.1
      have hm0 : m = 0 := Multiset.card_eq_zero.mp hcard
      rw [hm0]
      have hof : ∀ p : Fin 0 → P.Prime g.val,
          zeroBirthBatch (P := P) (g := g.val) p = 0 := by
        intro p
        unfold zeroBirthBatch
        rw [List.ofFn_zero]
        rfl
      have hfilter : Finset.univ.filter (fun p : Fin 0 → P.Prime g.val =>
          zeroBirthBatch (P := P) (g := g.val) p = 0) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hof p
      rw [hfilter]
      simp
    · rw [ite_eq_right h]
      by_cases hcard : m.card = 0
      · have hm0 : m = 0 := Multiset.card_eq_zero.mp hcard
        rw [hm0] at h
        have hzero : ∀ v : P.Particle g.val, v.2 ≠ 0 → (0 : P.Memory g.val).count v = 0 := by
          intro v _
          exact Multiset.count_zero v
        exact absurd ⟨by simp, hzero⟩ h
      · have hne : ∀ p : Fin 0 → P.Prime g.val,
            ¬ (zeroBirthBatch (P := P) (g := g.val) p = m) := by
          intro p hp
          have hc : (zeroBirthBatch (P := P) (g := g.val) p).card = 0 := birth_card p
          rw [hp] at hc
          exact hcard hc
        have hempty : Finset.univ.filter (fun p : Fin 0 → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hne p hp
        rw [hempty, Finset.card_empty]
  | succ b ih =>
    simp only [fiberP]
    by_cases h : birthValid (P := P) (g := g) m (b + 1)
    · rw [ite_eq_left h]
      obtain ⟨hcard, hzero⟩ := h
      have hhead : ∀ p : Fin (b + 1) → P.Prime g.val,
          zeroBirthBatch (P := P) (g := g.val) p = m →
          ((⟨p 0, 0⟩ : P.Particle g.val)) ∈ m.toFinset := by
        intro p hp
        have hmem_list : (⟨p 0, 0⟩ : P.Particle g.val) ∈
            List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val)) := by
          have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
              = (⟨p 0, 0⟩ : P.Particle g.val) ::
                List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
            conv_lhs => rw [List.ofFn_succ]
          rw [hof]
          exact List.mem_cons_self
        have hmem_multi : (⟨p 0, 0⟩ : P.Particle g.val) ∈
            (zeroBirthBatch (P := P) (g := g.val) p) := by
          unfold zeroBirthBatch
          simp
        rw [hp] at hmem_multi
        exact Multiset.mem_toFinset.mpr hmem_multi
      have htail : ∀ (v : P.Particle g.val) (p : Fin (b + 1) → P.Prime g.val),
          ((⟨p 0, 0⟩ : P.Particle g.val)) = v →
          zeroBirthBatch (P := P) (g := g.val) p = m →
          zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v := by
        intro v p hv hp
        have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
            = (⟨p 0, 0⟩ : P.Particle g.val) ::
              List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
          conv_lhs => rw [List.ofFn_succ]
        have hcoe : (zeroBirthBatch (P := P) (g := g.val) p)
            = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ
              (zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ)) := by
          unfold zeroBirthBatch
          rw [hof, Multiset.cons_coe]
        rw [hcoe] at hp
        rw [hv] at hp
        have hv_mem : v ∈ m := by
          have hmem : v ∈ v ::ₘ
              (zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ)) :=
            Multiset.mem_cons_self v _
          rw [hp] at hmem
          exact hmem
        have herase : v ::ₘ (m.erase v) = m := Multiset.cons_erase hv_mem
        have hcons : v ::ₘ (zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ))
            = v ::ₘ (m.erase v) := by
          have hmp_eq1 : v ::ₘ
              (zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ)) = m := by
            exact hp
          exact hmp_eq1.trans herase.symm
        exact (Multiset.cons_inj_right v).mp hcons
      have hsplit : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
          zeroBirthBatch (P := P) (g := g.val) p = m)
          = m.toFinset.biUnion (fun v =>
            Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
              ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
              zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)) := by
        apply Finset.ext
        intro p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Multiset.mem_toFinset]
        constructor
        · intro hp
          have hv_mem : ((⟨p 0, 0⟩ : P.Particle g.val)) ∈ m := by
            have hmem_list : (⟨p 0, 0⟩ : P.Particle g.val) ∈
                List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val)) := by
              have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
                  = (⟨p 0, 0⟩ : P.Particle g.val) ::
                    List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
                conv_lhs => rw [List.ofFn_succ]
              rw [hof]
              exact List.mem_cons_self
            have hmem_multi : (⟨p 0, 0⟩ : P.Particle g.val) ∈
                (zeroBirthBatch (P := P) (g := g.val) p) := by
              unfold zeroBirthBatch
              simp
            rw [hp] at hmem_multi
            exact hmem_multi
          exact ⟨(⟨p 0, 0⟩ : P.Particle g.val), hv_mem, rfl,
            htail _ p rfl hp⟩
        · rintro ⟨v, hv_mem, hv_eq, htail_eq⟩
          have hof : List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))
              = (⟨p 0, 0⟩ : P.Particle g.val) ::
                List.ofFn (fun i : Fin b => (⟨p i.succ, 0⟩ : P.Particle g.val)) := by
            conv_lhs => rw [List.ofFn_succ]
          have hcoe : (zeroBirthBatch (P := P) (g := g.val) p)
              = (⟨p 0, 0⟩ : P.Particle g.val) ::ₘ
                (zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ)) := by
            unfold zeroBirthBatch
            rw [hof, Multiset.cons_coe]
          rw [hcoe, hv_eq, htail_eq]
          exact Multiset.cons_erase hv_mem
      rw [hsplit]
      have hdisj : ∀ v ∈ m.toFinset, ∀ w ∈ m.toFinset, v ≠ w →
          Disjoint (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))
          (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = w ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase w)) := by
        intro v _ w _ hvw
        apply Finset.disjoint_filter.mpr
        intro p _ hpa hpb
        exact hvw (hpa.1.symm.trans hpb.1)
      have hcard_sum : (m.toFinset.biUnion (fun v =>
          Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))).card
          = ∑ v ∈ m.toFinset,
            (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
              ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
              zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)).card := by
        apply Finset.card_biUnion
        intro v hv w hw hvw
        exact hdisj v (Finset.mem_coe.mp hv) w (Finset.mem_coe.mp hw) hvw
      have herase_valid : ∀ v ∈ m.toFinset, birthValid (P := P) (g := g) (m.erase v) b := by
        intro v hv
        have hv_mem : v ∈ m := Multiset.mem_toFinset.mp hv
        have hcard_erase : (m.erase v).card = b := by
          have hcard : (m.erase v).card + 1 = m.card :=
            Multiset.card_erase_add_one hv_mem
          omega
        refine ⟨hcard_erase, fun w hw => ?_⟩
        have hle : (m.erase v).count w ≤ m.count w :=
          Multiset.count_le_of_le w (Multiset.erase_le v m)
        have hz := hzero w hw
        omega
      have hhead_card : ∀ v ∈ m.toFinset,
          (Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v)).card
          = (fiberP (P := P) (g := g) (m.erase v) b).card := by
        intro v hv
        apply Finset.card_bij (fun p _ => (fun i : Fin b => p i.succ))
        · intro p hp
          simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.2
        · intro p1 hp1 p2 hp2 heq
          have h0_1 : ((⟨p1 0, 0⟩ : P.Particle g.val)) = v :=
            (Finset.mem_filter.mp hp1).2.1
          have h0_2 : ((⟨p2 0, 0⟩ : P.Particle g.val)) = v :=
            (Finset.mem_filter.mp hp2).2.1
          have hfst : p1 0 = p2 0 := by
            have e1 : p1 0 = ((((⟨p1 0, 0⟩ : P.Particle g.val))) : P.Particle g.val).1 := rfl
            have e2 : p2 0 = ((((⟨p2 0, 0⟩ : P.Particle g.val))) : P.Particle g.val).1 := rfl
            rw [e1, e2, h0_1, h0_2]
          have htail_eq : (fun i : Fin b => p1 i.succ) = (fun i : Fin b => p2 i.succ) := heq
          have hp1_eq : p1 = Fin.cons (p1 0) (fun i : Fin b => p1 i.succ) := by
            exact (Fin.cons_self_tail p1).symm
          have hp2_eq : p2 = Fin.cons (p2 0) (fun i : Fin b => p2 i.succ) := by
            exact (Fin.cons_self_tail p2).symm
          have hhead_eq : p1 0 = p2 0 := hfst
          rw [hhead_eq, htail_eq] at hp1_eq
          rw [hp1_eq]
          exact hp2_eq.symm
        · intro p' hp'
          simp only [fiberP, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
          have hv_mem : v ∈ m := Multiset.mem_toFinset.mp hv
          have hv_zero : v.2 = 0 := zero_of_mem_of_valid ⟨hcard, hzero⟩ hv_mem
          have hmk : ((⟨v.1, 0⟩ : P.Particle g.val)) = v := by
            have e : v = ⟨v.1, v.2⟩ := rfl
            rw [hv_zero] at e
            exact e.symm
          have hfun_eq : (fun i : Fin b => (Fin.cons (α := fun _ => P.Prime g.val) v.1 p') i.succ)
              = p' := by
            apply funext
            intro i
            exact Fin.cons_succ (α := fun _ => P.Prime g.val) v.1 p' i
          have hhead : ((⟨(Fin.cons (α := fun _ => P.Prime g.val) v.1 p') 0, 0⟩ : P.Particle g.val))
              = v := by
            rw [Fin.cons_zero (α := fun _ => P.Prime g.val) v.1 p']
            exact hmk
          have htail : zeroBirthBatch (P := P) (g := g.val)
              (fun i : Fin b => (Fin.cons (α := fun _ => P.Prime g.val) v.1 p') i.succ)
              = m.erase v := by
            rw [hfun_eq]
            exact hp'
          exact ⟨Fin.cons (α := fun _ => P.Prime g.val) v.1 p',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hhead, htail⟩⟩, hfun_eq⟩
      have hsum_eq : (m.toFinset.biUnion (fun v =>
          Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))).card
          = ∑ v ∈ m.toFinset, (fiberP (P := P) (g := g) (m.erase v) b).card := by
        rw [hcard_sum]
        apply Finset.sum_congr rfl
        intro v hv
        exact hhead_card v hv
      have hrest_eq : ∀ v ∈ m.toFinset,
          (fiberP (P := P) (g := g) (m.erase v) b).card
          = b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial := by
        intro v hv
        have hih := ih (m.erase v)
        rw [ite_eq_left (herase_valid v hv)] at hih
        exact hih
      have hsum_rw : (m.toFinset.biUnion (fun v =>
          Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            ((⟨p 0, 0⟩ : P.Particle g.val)) = v ∧
            zeroBirthBatch (P := P) (g := g.val) (fun i : Fin b => p i.succ) = m.erase v))).card
          = ∑ v ∈ m.toFinset, (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial) := by
        rw [hsum_eq]
        apply Finset.sum_congr rfl
        intro v hv
        exact hrest_eq v hv
      rw [hsum_rw]
      have hcount_sum : ∑ v ∈ m.toFinset, m.count v = b + 1 := by
        rw [Multiset.toFinset_sum_count_eq, hcard]
      have hDpos : 0 < ∏ w : P.Particle g.val, (m.count w).factorial :=
        Finset.prod_pos fun w _ => Nat.factorial_pos _
      have hsum_univ : ∑ w ∈ (Finset.univ : Finset (P.Particle g.val)), m.count w = b + 1 := by
        rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a), hcard]
      have hDvd : (∏ w : P.Particle g.val, (m.count w).factorial) ∣ (b + 1).factorial := by
        have h1 := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val))
          (fun w => m.count w)
        rwa [hsum_univ] at h1
      have hterm : ∀ v ∈ m.toFinset,
          (∏ w : P.Particle g.val, (m.count w).factorial)
            * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial)
          = (m.count v) * b.factorial := by
        intro v hv
        have hv_mem : v ∈ m := Multiset.mem_toFinset.mp hv
        have hcpos : 0 < m.count v := Multiset.count_pos.mpr hv_mem
        have hcard_erase : (m.erase v).card = b := by
          have hcard2 : (m.erase v).card + 1 = m.card :=
            Multiset.card_erase_add_one hv_mem
          omega
        have hsum_v : ∑ w ∈ (Finset.univ : Finset (P.Particle g.val)), (m.erase v).count w = b := by
          rw [Multiset.sum_count_eq_card (fun a_ _ => Finset.mem_univ a_), hcard_erase]
        have hDvd_v : (∏ w : P.Particle g.val, ((m.erase v).count w).factorial) ∣ b.factorial := by
          have h1 := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val))
            (fun w => (m.erase v).count w)
          rwa [hsum_v] at h1
        have hce : ((m.erase v).count v) + 1 = m.count v := by
          have h1 := Multiset.count_erase_self v m
          omega
        have hfact : (m.count v).factorial
            = m.count v * (((m.erase v).count v).factorial) := by
          rw [← hce]
          exact Nat.factorial_succ _
        have hR_eq : (∏ w ∈ Finset.univ.erase v, (m.count w).factorial)
            = ∏ w ∈ Finset.univ.erase v, (((m.erase v).count w).factorial) := by
          apply Finset.prod_congr rfl
          intro w hw
          have hne : w ≠ v := Finset.ne_of_mem_erase hw
          rw [(Multiset.count_erase_of_ne hne m).symm]
        have hD_eq : (∏ w : P.Particle g.val, (m.count w).factorial)
            = m.count v * ∏ w : P.Particle g.val, (((m.erase v).count w).factorial) := by
          have h1 := Finset.mul_prod_erase (Finset.univ : Finset (P.Particle g.val))
            (fun w => (m.count w).factorial) (Finset.mem_univ v)
          have h2 := Finset.mul_prod_erase (Finset.univ : Finset (P.Particle g.val))
            (fun w => ((m.erase v).count w).factorial) (Finset.mem_univ v)
          rw [← h1, ← h2, hR_eq, hfact]
          ring
        calc (∏ w : P.Particle g.val, (m.count w).factorial)
              * (b.factorial / ∏ w : P.Particle g.val, (((m.erase v).count w).factorial))
            = m.count v * ((∏ w : P.Particle g.val, (((m.erase v).count w).factorial))
              * (b.factorial / ∏ w : P.Particle g.val, (((m.erase v).count w).factorial))) := by
              rw [hD_eq]; ring
          _ = m.count v * b.factorial := by
              rw [Nat.mul_div_cancel' hDvd_v]
      have hmul : (∏ w : P.Particle g.val, (m.count w).factorial)
          * (∑ v ∈ m.toFinset, (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial))
          = (b + 1).factorial := by
        rw [Finset.mul_sum]
        have hcongr : (∑ v ∈ m.toFinset, (∏ w : P.Particle g.val, (m.count w).factorial)
            * (b.factorial / ∏ w : P.Particle g.val, ((m.erase v).count w).factorial))
            = ∑ v ∈ m.toFinset, (m.count v) * b.factorial := by
          apply Finset.sum_congr rfl
          intro v hv
          exact hterm v hv
        rw [hcongr, ← Finset.sum_mul, hcount_sum]
        exact (Nat.factorial_succ b).symm
      have hfin : (∏ w : P.Particle g.val, (m.count w).factorial)
          * ((b + 1).factorial / ∏ w : P.Particle g.val, (m.count w).factorial)
          = (b + 1).factorial :=
        Nat.mul_div_cancel' hDvd
      have hcancel := hmul.trans hfin.symm
      exact mul_left_cancel₀ (ne_of_gt hDpos) hcancel
    · rw [ite_eq_right h]
      by_cases hcard : m.card = b + 1
      · have hzero_neg : ¬ ∀ v : P.Particle g.val, v.2 ≠ 0 → m.count v = 0 := by
          intro hzero'
          exact h ⟨hcard, hzero'⟩
        push Not at hzero_neg
        obtain ⟨v, hv1, hv2⟩ := hzero_neg
        have hpos : 0 < m.count v := Nat.pos_of_ne_zero hv2
        have hmem : v ∈ m := Multiset.count_pos.mp hpos
        have hne : ∀ p : Fin (b + 1) → P.Prime g.val,
            ¬ (zeroBirthBatch (P := P) (g := g.val) p = m) := by
          intro p hp
          have hmem_birth : v ∈ zeroBirthBatch (P := P) (g := g.val) p := by
            rw [hp]
            exact hmem
          unfold zeroBirthBatch at hmem_birth
          rw [Multiset.mem_coe] at hmem_birth
          rw [List.mem_ofFn'] at hmem_birth
          obtain ⟨i, hi⟩ := hmem_birth
          cases v with
          | mk q r =>
            have h1 : p i = q := congrArg Sigma.fst hi
            subst h1
            exact hv1 (eq_of_heq (Sigma.mk.inj_iff.mp hi).2).symm
        have hempty : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hne p hp
        rw [hempty, Finset.card_empty]
      · have hne : ∀ p : Fin (b + 1) → P.Prime g.val,
          ¬ (zeroBirthBatch (P := P) (g := g.val) p = m) := by
          intro p hp
          have hcard_p : (zeroBirthBatch (P := P) (g := g.val) p).card = b + 1 := birth_card p
          rw [hp] at hcard_p
          exact hcard hcard_p
        have hempty : Finset.univ.filter (fun p : Fin (b + 1) → P.Prime g.val =>
            zeroBirthBatch (P := P) (g := g.val) p = m) = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact hne p hp
        rw [hempty, Finset.card_empty]
end Erdos821.P3Adj
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups} {F: FixedData} {J n: ℕ} {rho d: ℝ} {i: Fin (n + 1)}
variable {g: P.BigGroup} {s0 t0: P.Memory g.val}
def singleReversal (P: PrimeGroups) (d: ℝ) (g: P.BigGroup)
    (s0 t0 : P.Memory g.val) : ℝ :=
  (d * P.V g.val) ^ (((t0.card : ℤ) - (s0.card : ℤ)))
lemma birth_batch_zero {b: ℕ} (p: Fin b → P.Prime g.val)
    (v : P.Particle g.val) (hv : v.2 ≠ 0) :
    (zeroBirthBatch (P := P) (g := g.val) p).count v = 0 := by
  rw [Multiset.count_eq_zero_of_notMem]
  intro hmem
  unfold zeroBirthBatch at hmem
  rw [Multiset.mem_coe] at hmem
  rw [List.mem_ofFn'] at hmem
  obtain ⟨k, hk⟩ := hmem
  cases v with
  | mk q r =>
    have h1 : p k = q := congrArg Sigma.fst hk
    subst h1
    exact hv (eq_of_heq (Sigma.mk.inj_iff.mp hk).2).symm
lemma delete_preserves_nonzero (s: P.Memory g.val) (A: Finset (Fin s.card))
    (hA : A ⊆ zeroMemoryIndices s) (v : P.Particle g.val)
    (hv : ¬ isZeroParticle (P := P) (g := g) v) :
    (deleteMemoryIndices s A).count v = s.count v := by
  rw [delete_count_Sv s A v]
  have hdisj := Sv_disjoint_zero (P := P) (g := g) s v hv
  have hinter : ((Sv (P := P) (g := g) s v) ∩ A) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    rw [Finset.mem_inter] at hk
    have hkS := hk.1
    have hkA := hk.2
    have hkZ := hA hkA
    have hnot : k ∉ zeroMemoryIndices s := by
      rw [Finset.disjoint_left] at hdisj
      exact hdisj hkS
    exact hnot hkZ
  have hdisjA : Disjoint (Sv (P := P) (g := g) s v) A :=
    hdisj.mono_right hA
  have hsdiff : ((Sv (P := P) (g := g) s v) \ A) = Sv (P := P) (g := g) s v :=
    Finset.sdiff_eq_self_of_disjoint hdisjA
  rw [hsdiff, Sv_card s v]
lemma singleValid_preserves_nonzero {A: Finset (Fin s0.card)} {b: Fin (t0.card + 1)}
    {p : Fin b.val → P.Prime g.val}
    (hvalid : singleValid (P := P) (g := g) s0 t0 A b p)
    (v : P.Particle g.val) (hv : ¬ isZeroParticle (P := P) (g := g) v) :
    s0.count v = t0.count v := by
  obtain ⟨hsub, heq⟩ := hvalid
  have hdel : (deleteMemoryIndices s0 A).count v = s0.count v :=
    delete_preserves_nonzero s0 A hsub v hv
  have hbirth : (zeroBirthBatch (P := P) (g := g.val) p).count v = 0 := by
    unfold isZeroParticle at hv
    exact birth_batch_zero p v hv
  have hcount : (deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p).count v =
      t0.count v := congrArg (fun m => Multiset.count v m) heq
  have hadd : (deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p).count v =
      (deleteMemoryIndices s0 A).count v + (zeroBirthBatch (P := P) (g := g.val) p).count v :=
    Multiset.count_add _ _ _
  omega
lemma singleValid_false_of_mismatch {A: Finset (Fin s0.card)} {b: Fin (t0.card + 1)}
    {p : Fin b.val → P.Prime g.val}
    (hmis : ∃ v : P.Particle g.val, ¬ isZeroParticle v ∧ s0.count v ≠ t0.count v)
    (hvalid : singleValid (P := P) (g := g) s0 t0 A b p) : False := by
  obtain ⟨v, hvz, hne⟩ := hmis
  exact hne (singleValid_preserves_nonzero hvalid v hvz)
lemma singleKernel_eq_zero_of_mismatch
    (hmis : ∃ v : P.Particle g.val, ¬ isZeroParticle v ∧ s0.count v ≠ t0.count v)
    (F : FixedData) (n : ℕ) (rho d : ℝ) (i : Fin (n + 1)) :
    singleKernel F n rho d i g s0 t0 = 0 := by
  unfold singleKernel
  apply Finset.sum_eq_zero
  intro A _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro p _
  rw [ite_eq_right]
  intro hvalid
  exact singleValid_false_of_mismatch hmis hvalid
lemma prodMu_batch_eq {b: ℕ} (p: Fin b → P.Prime g.val)
    (m : P.Memory g.val) (hm : zeroBirthBatch (P := P) (g := g.val) p = m) :
    (∏ h : Fin b, tiltedMu F P n g.val (p h)) =
      (m.map (fun u => tiltedMu F P n g.val u.1)).prod := by
  rw [← hm]
  unfold zeroBirthBatch
  rw [Multiset.map_coe, Multiset.prod_coe]
  have hmap : (List.ofFn (fun i => (⟨p i, 0⟩ : P.Particle g.val))).map
      (fun u => tiltedMu F P n g.val u.1)
      = List.ofFn (fun i => tiltedMu F P n g.val (p i)) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, Fin.prod_ofFn]
lemma add_cancel_left (u a b: P.Memory g.val) (h: u + a = u + b): a = b := by
  apply Multiset.ext.mpr
  intro v
  have hc := congrArg (fun m => Multiset.count v m) h
  simp only [Multiset.count_add] at hc
  omega
lemma birth_eq_diff_iff (u t m: P.Memory g.val) (hle: u ≤ t) (hmd: m = t - u)
    (birth : P.Memory g.val) : u + birth = t ↔ birth = m := by
  have h2 : u + m = t := by
    rw [hmd, add_comm]
    exact Multiset.add_sub_cancel hle
  constructor
  · intro h
    have heq : u + birth = u + m := h.trans h2.symm
    exact add_cancel_left u birth m heq
  · intro h
    rw [h, h2]
lemma sum_p_eq (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (b : Fin (t0.card + 1))
    (hA_sub : A ⊆ zeroMemoryIndices s0)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val)
    (hle_t : deleteMemoryIndices s0 A ≤ t0) :
    (∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) =
    (((eta F n i / rho) ^ A.card *
      (visitQ F.q n i / rho ^ (2 : ℕ)) ^
        ((zeroMemoryIndices s0).card - A.card)) *
    ((((b.val.factorial : ℝ)⁻¹)) *
      ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
    ((((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ)) *
      (((t0 - deleteMemoryIndices s0 A).map
        (fun w => tiltedMu F P n g.val w.1)).prod))) := by
  have hvalid_iff : ∀ p : Fin b.val → P.Prime g.val,
      singleValid (P := P) (g := g) s0 t0 A b p ↔
        zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) := by
    intro p
    constructor
    · intro h
      have h2 : deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p = t0 := h.2
      exact (birth_eq_diff_iff _ t0 _ hle_t rfl _).mp h2
    · intro h
      have hbase_eq : deleteMemoryIndices s0 A + (t0 - deleteMemoryIndices s0 A) = t0 := by
        rw [add_comm]
        exact Multiset.add_sub_cancel hle_t
      have h2 : deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p = t0 := by
        rw [h]
        exact hbase_eq
      exact ⟨hA_sub, h2⟩
  have habs : ∀ p : Fin b.val → P.Prime g.val,
      |singleWeight F n rho i g s0 t0 A b p| =
      (eta F n i / rho) ^ A.card *
      (visitQ F.q n i / rho ^ (2 : ℕ)) ^
        ((zeroMemoryIndices s0).card - A.card) *
      ((b.val.factorial : ℝ)⁻¹) *
      (eta F n i * P.V g.val / rho) ^ b.val *
      ∏ h : Fin b.val, tiltedMu F P n g.val (p h) :=
    fun p => abs_singleWeight_eq F n rho hrho i g s0 t0 A b p hV hbase
  have hterm : ∀ p : Fin b.val → P.Prime g.val,
      (if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) =
      ((eta F n i / rho) ^ A.card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices s0).card - A.card) *
        (((b.val.factorial : ℝ)⁻¹) *
          (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
      (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
        ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
      else 0) := by
    intro p
    by_cases h : zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A)
    · have hv : singleValid (P := P) (g := g) s0 t0 A b p := (hvalid_iff p).mpr h
      simp only [ite_eq_left hv, ite_eq_left h, habs p]
      ring
    · have hv : ¬ singleValid (P := P) (g := g) s0 t0 A b p := fun hvv => h ((hvalid_iff p).mp hvv)
      simp only [ite_eq_right hv, ite_eq_right h]
      ring
  have hconst : ∀ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
        ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
      else 0) =
      (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
      else 0) := by
    intro p
    by_cases h : zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A)
    · simp only [ite_eq_left h]
      exact prodMu_batch_eq (F := F) (n := n) p _ h
    · simp only [ite_eq_right h]
  have hsum_congr : (∑ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
        ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
      else 0)) =
      (∑ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
      else 0)) :=
    Finset.sum_congr rfl (fun p _ => hconst p)
  have hsum : (∑ p : Fin b.val → P.Prime g.val,
      (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
        ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
      else 0)) =
      ((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ) *
        (((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod) := by
    have h1 : (∑ p : Fin b.val → P.Prime g.val,
        (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
          ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod
        else 0)) =
        ∑ p ∈ fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val,
          ((t0 - deleteMemoryIndices s0 A).map (fun w => tiltedMu F P n g.val w.1)).prod :=
      (Finset.sum_filter _ _).symm
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  calc (∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0)
      = ((eta F n i / rho) ^ A.card *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices s0).card - A.card) *
          (((b.val.factorial : ℝ)⁻¹) *
            (eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
        (∑ p : Fin b.val → P.Prime g.val,
          (if zeroBirthBatch (P := P) (g := g.val) p = (t0 - deleteMemoryIndices s0 A) then
            ∏ h : Fin b.val, tiltedMu F P n g.val (p h)
          else 0)) := by
        rw [Finset.sum_congr rfl (fun p _ => hterm p)]
        rw [Finset.mul_sum]
    _ = (((eta F n i / rho) ^ A.card *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices s0).card - A.card)) *
        ((((b.val.factorial : ℝ)⁻¹)) *
          ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
        ((((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ)) *
          (((t0 - deleteMemoryIndices s0 A).map
            (fun w => tiltedMu F P n g.val w.1)).prod))) := by
        rw [hsum_congr, hsum]
        ring
lemma birthDenom_pos (m: P.Memory g.val) :
    0 < ∏ v : P.Particle g.val, ((m.count v).factorial : ℝ) :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
lemma birthDenom_ne_zero (m: P.Memory g.val) :
    (∏ v : P.Particle g.val, ((m.count v).factorial : ℝ)) ≠ 0 :=
  ne_of_gt (birthDenom_pos m)
lemma birth_dvd (m: P.Memory g.val) (b: ℕ)
    (hvalid : birthValid (P := P) (g := g) m b) :
    (∏ v : P.Particle g.val, (m.count v).factorial) ∣ b.factorial := by
  have hsum : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), m.count v = b := by
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
    exact hvalid.1
  have h1 := Nat.prod_factorial_dvd_factorial_sum (Finset.univ : Finset (P.Particle g.val))
    (fun v => m.count v)
  rwa [hsum] at h1
lemma birth_fiber_real (m: P.Memory g.val) (b: ℕ)
    (hvalid : birthValid (P := P) (g := g) m b) :
    (((b.factorial : ℝ))⁻¹) * (((fiberP (P := P) (g := g) m b).card : ℝ)) =
      (((∏ v : P.Particle g.val, ((m.count v).factorial : ℝ)))⁻¹) := by
  have hcard_eq : (fiberP (P := P) (g := g) m b).card =
      (if birthValid (P := P) (g := g) m b then
        b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial
      else 0) := fiberP_card (P := P) (g := g) (b := b) m
  rw [ite_eq_left hvalid] at hcard_eq
  have hdvd := birth_dvd m b hvalid
  have hDpos : 0 < (∏ v : P.Particle g.val, (m.count v).factorial : ℕ) :=
    Finset.prod_pos fun v _ => Nat.factorial_pos _
  have hDne : ((∏ v : P.Particle g.val, ((m.count v).factorial : ℝ))) ≠ 0 :=
    birthDenom_ne_zero m
  have hbpos : (0 : ℝ) < (b.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hbne : (b.factorial : ℝ) ≠ 0 := ne_of_gt hbpos
  have hcast : ((((b.factorial / ∏ v : P.Particle g.val, (m.count v).factorial) : ℕ) : ℝ)) =
      (b.factorial : ℝ) / (((∏ v : P.Particle g.val, (m.count v).factorial) : ℕ) : ℝ) :=
    Nat.cast_div hdvd (by exact_mod_cast ne_of_gt hDpos)
  have hprod : ((((∏ v : P.Particle g.val, (m.count v).factorial) : ℕ) : ℝ)) =
      (∏ v : P.Particle g.val, ((m.count v).factorial : ℝ)) := by
    push_cast
    ring
  rw [hcard_eq, hcast, hprod]
  field_simp
lemma birthDiff_card_le (s0 t0: P.Memory g.val) (A: Finset (Fin s0.card))
 :
    (t0 - deleteMemoryIndices s0 A).card ≤ t0.card := by
  have hle : (t0 - deleteMemoryIndices s0 A) ≤ t0 :=
    Multiset.sub_le_self t0 (deleteMemoryIndices s0 A)
  exact Multiset.card_le_card hle
lemma delete_card_eq (s: P.Memory g.val) (A: Finset (Fin s.card)) :
    (deleteMemoryIndices s A).card = s.card - A.card := by
  rw [delete_card s A]
  have huniv : (Finset.univ : Finset (Fin s.card)).card = s.card := by
    rw [Finset.card_univ, Fintype.card_fin]
  have h1 : (A ∩ (Finset.univ : Finset (Fin s.card))).card = A.card := by
    rw [Finset.inter_univ]
  have hsdiff : ((Finset.univ : Finset (Fin s.card)) \ A).card =
      (Finset.univ : Finset (Fin s.card)).card - (A ∩ (Finset.univ : Finset (Fin s.card))).card :=
    Finset.card_sdiff
  rw [hsdiff, h1, huniv]
lemma removed_card_eq (s: P.Memory g.val) (A: Finset (Fin s.card)) :
    A.card = s.card - (deleteMemoryIndices s A).card := by
  have hdel := delete_card_eq s A
  have hAle : A.card ≤ s.card := by
    have huniv : (Finset.univ : Finset (Fin s.card)).card = s.card := by
      rw [Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card (Finset.subset_univ A)
    rwa [huniv] at hle
  omega
def perU_term (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 u : P.Memory g.val) : ℝ :=
  if _ : u ≤ t0 then
    if _ : birthValid (P := P) (g := g) (t0 - u) (t0 - u).card then
      ((eta F n i / rho) ^ (s0.card - u.card) *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices s0).card - (s0.card - u.card))) *
      (((eta F n i * P.V g.val / rho) ^ (t0 - u).card *
        d ^ (t0 - u).card) *
        ((((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) *
          (((∏ v : P.Particle g.val,
            (((t0 - u).count v).factorial : ℝ)))⁻¹)))
    else 0
  else 0
lemma sum_p_eq_zero_of_not_le (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (b : Fin (t0.card + 1))
    (hle_t : ¬ deleteMemoryIndices s0 A ≤ t0) :
    (∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  rw [ite_eq_right]
  intro hvalid
  have h2 : deleteMemoryIndices s0 A + zeroBirthBatch (P := P) (g := g.val) p = t0 :=
    hvalid.2
  exact hle_t (by rw [← h2]; exact Multiset.le_add_right _ _)
lemma sum_p_eq_zero_of_not_sub (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (b : Fin (t0.card + 1))
    (hA_sub : ¬ A ⊆ zeroMemoryIndices s0) :
    (∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  rw [ite_eq_right]
  intro hvalid
  exact hA_sub hvalid.1
lemma sum_b_valid (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (hA_sub : A ⊆ zeroMemoryIndices s0)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val)
    (hle_t : deleteMemoryIndices s0 A ≤ t0)
    (hvalid0 : birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A)
      (t0 - deleteMemoryIndices s0 A).card) :
    (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) =
    ((eta F n i / rho) ^ A.card *
      (visitQ F.q n i / rho ^ (2 : ℕ)) ^
        ((zeroMemoryIndices s0).card - A.card)) *
    (((eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card *
      d ^ (t0 - deleteMemoryIndices s0 A).card) *
      (((t0 - deleteMemoryIndices s0 A).map
        (fun w => tiltedMu F P n g.val w.1)).prod *
        (((∏ v : P.Particle g.val,
          (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹))) := by
  have hmcard_le : (t0 - deleteMemoryIndices s0 A).card ≤ t0.card :=
    birthDiff_card_le s0 t0 A
  let b0 : Fin (t0.card + 1) :=
    ⟨(t0 - deleteMemoryIndices s0 A).card, Nat.lt_succ_of_le hmcard_le⟩
  have hb0_val : b0.val = (t0 - deleteMemoryIndices s0 A).card := rfl
  have hS_b : ∀ b : Fin (t0.card + 1),
      (∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0) =
      ((eta F n i / rho) ^ A.card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices s0).card - A.card)) *
      ((((b.val.factorial : ℝ)⁻¹) *
        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
        ((((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ)) *
          (((t0 - deleteMemoryIndices s0 A).map
            (fun w => tiltedMu F P n g.val w.1)).prod))) := by
    intro b
    have h := sum_p_eq F n rho d i g s0 t0 A b hA_sub hrho hV hbase hle_t
    rw [h]
    ring
  have hT_b : ∀ b : Fin (t0.card + 1),
      ((((b.val.factorial : ℝ)⁻¹) *
        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
        ((((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ)) *
          (((t0 - deleteMemoryIndices s0 A).map
            (fun w => tiltedMu F P n g.val w.1)).prod))) =
      ((((t0 - deleteMemoryIndices s0 A).map
        (fun w => tiltedMu F P n g.val w.1)).prod)) *
      (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
          (((∏ v : P.Particle g.val,
            (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
      else 0) := by
    intro b
    by_cases hvalid : birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val
    · have hfib := birth_fiber_real (P := P) (g := g)
        (t0 - deleteMemoryIndices s0 A) b.val hvalid
      simp only [ite_eq_left hvalid]
      calc ((((b.val.factorial : ℝ)⁻¹) *
            ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val)) *
            ((((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ)) *
              (((t0 - deleteMemoryIndices s0 A).map
                (fun w => tiltedMu F P n g.val w.1)).prod)))
          = (((t0 - deleteMemoryIndices s0 A).map
              (fun w => tiltedMu F P n g.val w.1)).prod) *
            ((((b.val.factorial : ℝ)⁻¹) *
              (((fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card : ℝ))) *
              (((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val))) := by
              ring
        _ = (((t0 - deleteMemoryIndices s0 A).map
              (fun w => tiltedMu F P n g.val w.1)).prod) *
            (((((∏ v : P.Particle g.val,
              (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)) *
              (((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val))) := by
              rw [hfib]
        _ = _ := by ring
    · have hcard0 : (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card = 0 := by
        have hcard_eq : (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card =
            (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
              b.val.factorial / ∏ v : P.Particle g.val,
                ((t0 - deleteMemoryIndices s0 A).count v).factorial
            else 0) := fiberP_card (P := P) (g := g) (b := b.val) _
        rw [ite_eq_right hvalid] at hcard_eq
        exact hcard_eq
      simp only [ite_eq_right hvalid, hcard0, Nat.cast_zero, mul_zero, zero_mul]
  have hS_eq : ∀ b : Fin (t0.card + 1),
      (∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0) =
      (((eta F n i / rho) ^ A.card *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices s0).card - A.card)) *
        (((t0 - deleteMemoryIndices s0 A).map
          (fun w => tiltedMu F P n g.val w.1)).prod)) *
      (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
          (((∏ v : P.Particle g.val,
            (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
      else 0) := by
    intro b
    rw [hS_b b, hT_b b]
    ring
  have hsum_T : (∑ b : Fin (t0.card + 1),
      (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
        ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
          (((∏ v : P.Particle g.val,
            (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
      else 0)) =
      ((eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card *
        d ^ (t0 - deleteMemoryIndices s0 A).card) *
        (((∏ v : P.Particle g.val,
          (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹) := by
    have hb0_mem : b0 ∈ (Finset.univ : Finset (Fin (t0.card + 1))) :=
      Finset.mem_univ b0
    have hvalid_b0 : birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b0.val := by
      rw [hb0_val]
      exact hvalid0
    have hsingle : ∀ b : Fin (t0.card + 1), b ≠ b0 →
        (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
          ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
            (((∏ v : P.Particle g.val,
              (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
        else 0) = 0 := by
      intro b hb
      have hne_val : b.val ≠ (t0 - deleteMemoryIndices s0 A).card := by
        intro heq
        apply hb
        apply Fin.ext
        rw [heq, hb0_val]
      have hnvalid : ¬ birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val := by
        intro hv
        exact hne_val hv.1.symm
      rw [ite_eq_right hnvalid]
    have hsum_eq := Finset.sum_eq_single b0 (fun b _ hb => hsingle b hb)
      (fun hcon => absurd hb0_mem hcon)
    have hval_b0 : (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b0.val then
        ((eta F n i * P.V g.val / rho) ^ b0.val * d ^ b0.val) *
          (((∏ v : P.Particle g.val,
            (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
      else 0) =
        ((eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card *
          d ^ (t0 - deleteMemoryIndices s0 A).card) *
          (((∏ v : P.Particle g.val,
            (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹) := by
      rw [ite_eq_left hvalid_b0, hb0_val]
    rw [hsum_eq]
    exact hval_b0
  calc (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0)
      = (∑ b : Fin (t0.card + 1),
        ((((eta F n i / rho) ^ A.card *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices s0).card - A.card)) *
          (((t0 - deleteMemoryIndices s0 A).map
            (fun w => tiltedMu F P n g.val w.1)).prod)) *
        (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
          ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
            (((∏ v : P.Particle g.val,
              (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
        else 0))) := by
        apply Finset.sum_congr rfl
        intro b _
        exact hS_eq b
    _ = (((eta F n i / rho) ^ A.card *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices s0).card - A.card)) *
          (((t0 - deleteMemoryIndices s0 A).map
            (fun w => tiltedMu F P n g.val w.1)).prod)) *
        (∑ b : Fin (t0.card + 1),
          (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
            ((eta F n i * P.V g.val / rho) ^ b.val * d ^ b.val) *
              (((∏ v : P.Particle g.val,
                (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹)
          else 0)) := by
        rw [Finset.mul_sum]
    _ = _ := by
        rw [hsum_T]
        ring
lemma sum_b_invalid (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (hA_sub : A ⊆ zeroMemoryIndices s0)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val)
    (hle_t : deleteMemoryIndices s0 A ≤ t0)
    (hinvalid : ¬ birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A)
      (t0 - deleteMemoryIndices s0 A).card) :
    (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  have hS := sum_p_eq F n rho d i g s0 t0 A b hA_sub hrho hV hbase hle_t
  have hnvalid_b : ¬ birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val := by
    intro hv
    apply hinvalid
    exact ⟨rfl, hv.2⟩
  have hcard0 : (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card = 0 := by
    have hcard_eq : (fiberP (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val).card =
        (if birthValid (P := P) (g := g) (t0 - deleteMemoryIndices s0 A) b.val then
          b.val.factorial / ∏ v : P.Particle g.val,
            ((t0 - deleteMemoryIndices s0 A).count v).factorial
        else 0) := fiberP_card (P := P) (g := g) (b := b.val) _
    rw [ite_eq_right hnvalid_b] at hcard_eq
    exact hcard_eq
  rw [hS]
  simp only [hcard0, Nat.cast_zero, mul_zero, zero_mul]
lemma sum_A_eq_perU (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (hA_sub : A ⊆ zeroMemoryIndices s0)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val) :
    (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) =
    perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) := by
  by_cases hle_t : deleteMemoryIndices s0 A ≤ t0
  · by_cases hvalid0 : birthValid (P := P) (g := g)
        (t0 - deleteMemoryIndices s0 A) (t0 - deleteMemoryIndices s0 A).card
    · have hsum := sum_b_valid F n rho d i g s0 t0 A hA_sub hrho hV hbase hle_t hvalid0
      have hcardA : A.card = s0.card - (deleteMemoryIndices s0 A).card :=
        removed_card_eq s0 A
      have hperU : perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) =
          ((eta F n i / rho) ^ A.card *
            (visitQ F.q n i / rho ^ (2 : ℕ)) ^
              ((zeroMemoryIndices s0).card - A.card)) *
          (((eta F n i * P.V g.val / rho) ^ (t0 - deleteMemoryIndices s0 A).card *
            d ^ (t0 - deleteMemoryIndices s0 A).card) *
            ((((t0 - deleteMemoryIndices s0 A).map
              (fun w => tiltedMu F P n g.val w.1)).prod) *
              (((∏ v : P.Particle g.val,
                (((t0 - deleteMemoryIndices s0 A).count v).factorial : ℝ)))⁻¹))) := by
        unfold perU_term
        rw [dite_eq_left hle_t, dite_eq_left hvalid0, hcardA]
      rw [hperU]
      exact hsum
    · have hsum0 := sum_b_invalid F n rho d i g s0 t0 A hA_sub hrho hV hbase hle_t hvalid0
      have hperU0 : perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) = 0 := by
        unfold perU_term
        rw [dite_eq_left hle_t, dite_eq_right hvalid0]
      rw [hperU0]
      exact hsum0
  · have hsum0 : (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      exact sum_p_eq_zero_of_not_le F n rho d i g s0 t0 A b hle_t
    have hperU0 : perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A) = 0 := by
      unfold perU_term
      rw [dite_eq_right hle_t]
    rw [hperU0]
    exact hsum0
lemma sum_A_zero_of_not_sub (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val) (A : Finset (Fin s0.card))
    (hA_sub : ¬ A ⊆ zeroMemoryIndices s0) :
    (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
      if singleValid (P := P) (g := g) s0 t0 A b p then
        |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
      else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  exact sum_p_eq_zero_of_not_sub F n rho d i g s0 t0 A b hA_sub
lemma zeroCard_eq_sum (s: P.Memory g.val) :
    (zeroMemoryIndices s).card =
      ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0),
        s.count v := by
  have hzero_eq : zeroMemoryIndices s =
      (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)).biUnion
        (fun v => Sv (P := P) (g := g) s v) := by
    apply Finset.ext
    intro k
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      have hk_mem : k ∈ Sv (P := P) (g := g) s (memoryEntry s k) :=
        mem_Sv_self s k
      have hz : (memoryEntry s k).2 = 0 := by
        unfold zeroMemoryIndices at hk
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hk
      exact ⟨memoryEntry s k, hz, hk_mem⟩
    · rintro ⟨v, hv_zero, hkv⟩
      have hv_eq : memoryEntry s k = v := by
        unfold Sv at hkv
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hkv
      unfold zeroMemoryIndices
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hv_eq]
      exact hv_zero
  rw [hzero_eq]
  rw [Finset.card_biUnion (by
    intro v hv w hw hvw
    exact Sv_disjoint s v w hvw)]
  apply Finset.sum_congr rfl
  intro v _
  rw [Sv_card s v]
lemma card_sub_zero_eq_sum_nonzero (s: P.Memory g.val) :
    s.card - (zeroMemoryIndices s).card =
      ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 ≠ 0),
        s.count v := by
  have hsum_all : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), s.count v = s.card := by
    rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
  have hpart : (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)) ∪
      (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) =
      (Finset.univ : Finset (P.Particle g.val)) :=
    Finset.filter_union_filter_not_eq _ _
  have hdisj : Disjoint
      (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0))
      (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) :=
    Finset.disjoint_filter_filter_not _ _ _
  have hsum_split : (∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), s.count v) =
      (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), s.count v) +
      (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), s.count v) := by
    have h1 : (∑ v ∈ (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)) ∪
        (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)), s.count v) =
        (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), s.count v) +
        (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), s.count v) :=
      Finset.sum_union hdisj
    rw [hpart] at h1
    exact h1
  have hZs := zeroCard_eq_sum s
  have hne_eq : (Finset.univ.filter (fun v : P.Particle g.val => v.2 ≠ 0)) =
      (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) := by
    apply Finset.filter_congr
    intro v _
    simp only [ne_eq]
  rw [hne_eq]
  omega
lemma nonzero_totals_eq (s0 t0: P.Memory g.val)
    (hagree : ∀ v : P.Particle g.val, ¬ isZeroParticle v → s0.count v = t0.count v) :
    s0.card - (zeroMemoryIndices s0).card =
      t0.card - (zeroMemoryIndices t0).card := by
  have hs := card_sub_zero_eq_sum_nonzero (P := P) (g := g) s0
  have ht := card_sub_zero_eq_sum_nonzero (P := P) (g := g) t0
  rw [hs, ht]
  apply Finset.sum_congr rfl
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
    unfold isZeroParticle
    exact hv
  exact hagree v hnz
lemma singleKernel_eq_image_sum (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val) :
    singleKernel F n rho d i g s0 t0 =
    ∑ u ∈ Finset.image (fun A : Finset (Fin s0.card) => deleteMemoryIndices s0 A)
      (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)),
      ((fiberA (P := P) (g := g) s0 u).card : ℝ) *
        perU_term F n rho d i g s0 t0 u := by
  have hs : (Finset.univ.filter (fun A : Finset (Fin s0.card) => A ⊆ zeroMemoryIndices s0))
      ⊆ (Finset.univ : Finset (Finset (Fin s0.card))) :=
    Finset.filter_subset _ _
  have hS_eq : ∀ A : Finset (Fin s0.card),
      (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
        if singleValid (P := P) (g := g) s0 t0 A b p then
          |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
        else 0) =
      (if A ⊆ zeroMemoryIndices s0 then
        perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A)
      else 0) := by
    intro A
    by_cases hsub : A ⊆ zeroMemoryIndices s0
    · rw [ite_eq_left hsub]
      exact sum_A_eq_perU F n rho d i g s0 t0 A hsub hrho hV hbase
    · rw [ite_eq_right hsub]
      exact sum_A_zero_of_not_sub F n rho d i g s0 t0 A hsub
  have hker : singleKernel F n rho d i g s0 t0 =
      ∑ A : Finset (Fin s0.card),
        (∑ b : Fin (t0.card + 1), ∑ p : Fin b.val → P.Prime g.val,
          if singleValid (P := P) (g := g) s0 t0 A b p then
            |singleWeight F n rho i g s0 t0 A b p| * d ^ b.val
          else 0) := by
    unfold singleKernel
    rfl
  rw [hker]
  rw [← Finset.sum_subset hs (fun x _ hx => by
    have hns : ¬ x ⊆ zeroMemoryIndices s0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] using hx
    rw [hS_eq x, ite_eq_right hns])]
  have hmaps : ∀ A ∈ Finset.univ.filter (fun A : Finset (Fin s0.card) => A ⊆ zeroMemoryIndices s0),
      (fun A : Finset (Fin s0.card) => deleteMemoryIndices s0 A) A ∈
        Finset.image (fun A : Finset (Fin s0.card) => deleteMemoryIndices s0 A)
          (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)) := by
    intro A hA
    exact Finset.mem_image_of_mem _ hA
  have hfib := Finset.sum_fiberwise_of_maps_to' hmaps
    (fun u : P.Memory g.val => perU_term F n rho d i g s0 t0 u)
  have hsum_s : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin s0.card) => A ⊆ zeroMemoryIndices s0),
      perU_term F n rho d i g s0 t0 (deleteMemoryIndices s0 A)) =
      ∑ u ∈ Finset.image (fun A : Finset (Fin s0.card) => deleteMemoryIndices s0 A)
        (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0)),
        ((fiberA (P := P) (g := g) s0 u).card : ℝ) *
          perU_term F n rho d i g s0 t0 u := by
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro u _
    have hfilter_eq : (Finset.univ.filter (fun A : Finset (Fin s0.card) => A ⊆ zeroMemoryIndices s0)).filter
        (fun A => deleteMemoryIndices s0 A = u) =
        fiberA (P := P) (g := g) s0 u := by
      unfold fiberA
      rw [Finset.filter_filter]
    rw [hfilter_eq, Finset.sum_const, nsmul_eq_mul]
  rw [← hsum_s]
  apply Finset.sum_congr rfl
  intro A hA
  have hsub : A ⊆ zeroMemoryIndices s0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hA
  rw [hS_eq A, ite_eq_left hsub]
lemma fiberA_real (s u: P.Memory g.val)
    (hvalid : nonzeroPreserved (P := P) (g := g) s u ∧ u ≤ s) :
    (((fiberA (P := P) (g := g) s u).card : ℝ)) =
      (∏ v : P.Particle g.val, ((s.count v).factorial : ℝ)) /
      (∏ v : P.Particle g.val,
        (((u.count v).factorial : ℝ) * (((s.count v - u.count v).factorial : ℝ)))) := by
  have hcard : (fiberA (P := P) (g := g) s u).card =
      ∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v) := by
    have h := fiberA_card (P := P) (g := g) s u
    rw [ite_eq_left hvalid] at h
    exact h
  have hchoose : ∀ v : P.Particle g.val,
      (((Nat.choose (s.count v) (u.count v) : ℕ)) : ℝ) =
        ((s.count v).factorial : ℝ) /
        (((u.count v).factorial : ℝ) * (((s.count v - u.count v).factorial : ℝ))) := by
    intro v
    have hle : u.count v ≤ s.count v :=
      Multiset.count_le_of_le v hvalid.2
    have hmul := Nat.choose_mul_factorial_mul_factorial hle
    have hUpos : (0 : ℝ) < ((u.count v).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hDpos : (0 : ℝ) < (((s.count v - u.count v).factorial : ℝ)) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hDne : (((u.count v).factorial : ℝ) * (((s.count v - u.count v).factorial : ℝ))) ≠ 0 :=
      ne_of_gt (mul_pos hUpos hDpos)
    have hcast : ((((Nat.choose (s.count v) (u.count v)) : ℕ)) : ℝ) *
        ((((u.count v).factorial : ℝ)) * (((s.count v - u.count v).factorial : ℝ))) =
        (((s.count v).factorial : ℝ)) := by
      have hnat : Nat.choose (s.count v) (u.count v) * ((u.count v).factorial * (s.count v - u.count v).factorial) =
          (s.count v).factorial := by
        have h1 := hmul
        rw [mul_assoc] at h1
        exact h1
      exact_mod_cast hnat
    field_simp
    rw [← hcast]
    ring
  have hcast_prod : ((((∏ v : P.Particle g.val, Nat.choose (s.count v) (u.count v)) : ℕ)) : ℝ) =
      ∏ v : P.Particle g.val, ((((Nat.choose (s.count v) (u.count v) : ℕ))) : ℝ) := by
    push_cast
    ring
  rw [hcard, hcast_prod]
  rw [Finset.prod_congr rfl (fun v _ => hchoose v)]
  rw [Finset.prod_div_distrib]
lemma Q_exp_eq (s0 t0 u: P.Memory g.val)
    (hagree_st : ∀ v : P.Particle g.val, ¬ isZeroParticle v → s0.count v = t0.count v)
    (hagree_u : ∀ v : P.Particle g.val, ¬ isZeroParticle v → u.count v = s0.count v)
    (hu_s : u ≤ s0) (hu_t : u ≤ t0) :
    (zeroMemoryIndices s0).card - (s0.card - u.card) =
      (zeroMemoryIndices t0).card - (t0.card - u.card) := by
  have hZs_le : (zeroMemoryIndices s0).card ≤ s0.card := by
    have hsub : zeroMemoryIndices s0 ⊆ (Finset.univ : Finset (Fin s0.card)) :=
      Finset.filter_subset _ _
    have huniv : (Finset.univ : Finset (Fin s0.card)).card = s0.card := by
      rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq huniv)
  have hZt_le : (zeroMemoryIndices t0).card ≤ t0.card := by
    have hsub : zeroMemoryIndices t0 ⊆ (Finset.univ : Finset (Fin t0.card)) :=
      Finset.filter_subset _ _
    have huniv : (Finset.univ : Finset (Fin t0.card)).card = t0.card := by
      rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq huniv)
  have hu_s_card : u.card ≤ s0.card := Multiset.card_le_card hu_s
  have hu_t_card : u.card ≤ t0.card := Multiset.card_le_card hu_t
  have hN_eq : s0.card - (zeroMemoryIndices s0).card =
      t0.card - (zeroMemoryIndices t0).card :=
    nonzero_totals_eq s0 t0 hagree_st
  have hD_card : (s0 - u).card = s0.card - u.card := by
    have hadd : u.card + (s0 - u).card = s0.card := by
      have h : u + (s0 - u) = s0 := by
        rw [add_comm]
        exact Multiset.add_sub_cancel hu_s
      have hc := congrArg Multiset.card h
      simpa only [Multiset.card_add] using hc
    omega
  have hM_card : (t0 - u).card = t0.card - u.card := by
    have hadd : u.card + (t0 - u).card = t0.card := by
      have h : u + (t0 - u) = t0 := by
        rw [add_comm]
        exact Multiset.add_sub_cancel hu_t
      have hc := congrArg Multiset.card h
      simpa only [Multiset.card_add] using hc
    omega
  have hD_zero : ∀ v : P.Particle g.val, v.2 ≠ 0 → (s0 - u).count v = 0 := by
    intro v hv
    have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
      unfold isZeroParticle
      exact hv
    have hs_eq := hagree_st v hnz
    have hu_eq := hagree_u v hnz
    have hcount : (s0 - u).count v = s0.count v - u.count v :=
      Multiset.count_sub v s0 u
    rw [hcount, hu_eq, hs_eq]
    omega
  have hM_zero : ∀ v : P.Particle g.val, v.2 ≠ 0 → (t0 - u).count v = 0 := by
    intro v hv
    have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
      unfold isZeroParticle
      exact hv
    have hs_eq := hagree_st v hnz
    have hu_eq := hagree_u v hnz
    have hu_t_eq : u.count v = t0.count v := hu_eq.trans hs_eq
    have hcount : (t0 - u).count v = t0.count v - u.count v :=
      Multiset.count_sub v t0 u
    rw [hcount, hu_t_eq]
    omega
  have hD_le : (s0 - u).card ≤ (zeroMemoryIndices s0).card := by
    have hD_eq : (s0 - u).card =
        ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0),
          (s0 - u).count v := by
      have hsum_all : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (s0 - u).count v =
          (s0 - u).card := by
        rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
      have hsplit : (∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (s0 - u).count v) =
          (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (s0 - u).count v) +
          (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (s0 - u).count v) := by
        have hpart : (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)) ∪
            (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) =
            (Finset.univ : Finset (P.Particle g.val)) :=
          Finset.filter_union_filter_not_eq _ _
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0))
            (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) :=
          Finset.disjoint_filter_filter_not _ _ _
        have h1 : (∑ v ∈ (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)) ∪
            (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)), (s0 - u).count v) =
            (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (s0 - u).count v) +
            (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (s0 - u).count v) :=
          Finset.sum_union hdisj
        rw [hpart] at h1
        exact h1
      have hnonzero_zero : (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0),
          (s0 - u).count v) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hD_zero v hv
      rw [hsum_all] at hsplit
      omega
    have hZs_eq := zeroCard_eq_sum (P := P) (g := g) s0
    rw [hD_eq, hZs_eq]
    apply Finset.sum_le_sum
    intro v _
    exact Multiset.count_le_of_le v (Multiset.sub_le_self s0 u)
  have hM_le : (t0 - u).card ≤ (zeroMemoryIndices t0).card := by
    have hM_eq : (t0 - u).card =
        ∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0),
          (t0 - u).count v := by
      have hsum_all : ∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (t0 - u).count v =
          (t0 - u).card := by
        rw [Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)]
      have hsplit : (∑ v ∈ (Finset.univ : Finset (P.Particle g.val)), (t0 - u).count v) =
          (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (t0 - u).count v) +
          (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (t0 - u).count v) := by
        have hpart : (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)) ∪
            (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) =
            (Finset.univ : Finset (P.Particle g.val)) :=
          Finset.filter_union_filter_not_eq _ _
        have hdisj : Disjoint
            (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0))
            (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)) :=
          Finset.disjoint_filter_filter_not _ _ _
        have h1 : (∑ v ∈ (Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0)) ∪
            (Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0)), (t0 - u).count v) =
            (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => v.2 = 0), (t0 - u).count v) +
            (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0), (t0 - u).count v) :=
          Finset.sum_union hdisj
        rw [hpart] at h1
        exact h1
      have hnonzero_zero : (∑ v ∈ Finset.univ.filter (fun v : P.Particle g.val => ¬ v.2 = 0),
          (t0 - u).count v) = 0 := by
        apply Finset.sum_eq_zero
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv2 : v.2 ≠ 0 := hv
        exact hM_zero v hv2
      rw [hsum_all] at hsplit
      omega
    have hZt_eq := zeroCard_eq_sum (P := P) (g := g) t0
    rw [hM_eq, hZt_eq]
    apply Finset.sum_le_sum
    intro v _
    exact Multiset.count_le_of_le v (Multiset.sub_le_self t0 u)
  have hN : s0.card - (zeroMemoryIndices s0).card =
      t0.card - (zeroMemoryIndices t0).card :=
    nonzero_totals_eq s0 t0 hagree_st
  have hDs : (s0 - u).card = s0.card - u.card := hD_card
  have hMt : (t0 - u).card = t0.card - u.card := hM_card
  have hint : ((zeroMemoryIndices s0).card : ℤ) - ((s0.card - u.card : ℕ) : ℤ) =
      ((zeroMemoryIndices t0).card : ℤ) - ((t0.card - u.card : ℕ) : ℤ) := by
    have h1 : (((s0.card - (zeroMemoryIndices s0).card : ℕ)) : ℤ) =
        (((t0.card - (zeroMemoryIndices t0).card : ℕ)) : ℤ) := by
      rw [hN]
    have hs_sub : (((s0.card - (zeroMemoryIndices s0).card : ℕ)) : ℤ) =
        (s0.card : ℤ) - ((zeroMemoryIndices s0).card : ℤ) := by
      apply Nat.cast_sub hZs_le
    have ht_sub : (((t0.card - (zeroMemoryIndices t0).card : ℕ)) : ℤ) =
        (t0.card : ℤ) - ((zeroMemoryIndices t0).card : ℤ) := by
      apply Nat.cast_sub hZt_le
    have hs_u : (((s0.card - u.card : ℕ)) : ℤ) = (s0.card : ℤ) - (u.card : ℤ) := by
      apply Nat.cast_sub hu_s_card
    have ht_u : (((t0.card - u.card : ℕ)) : ℤ) = (t0.card : ℤ) - (u.card : ℤ) := by
      apply Nat.cast_sub hu_t_card
    rw [hs_sub, ht_sub] at h1
    have hDs_int : ((((s0 - u).card : ℕ)) : ℤ) = ((s0.card - u.card : ℕ) : ℤ) := by
      rw [hDs]
    have hMt_int : ((((t0 - u).card : ℕ)) : ℤ) = ((t0.card - u.card : ℕ) : ℤ) := by
      rw [hMt]
    have hZs_s : ((zeroMemoryIndices s0).card : ℤ) - (s0.card : ℤ) =
        ((zeroMemoryIndices t0).card : ℤ) - (t0.card : ℤ) := by
      linarith
    calc ((zeroMemoryIndices s0).card : ℤ) - ((s0.card - u.card : ℕ) : ℤ)
          = (((zeroMemoryIndices s0).card : ℤ) - (s0.card : ℤ)) + (u.card : ℤ) := by
            rw [hs_u]
            ring
        _ = (((zeroMemoryIndices t0).card : ℤ) - (t0.card : ℤ)) + (u.card : ℤ) := by
            rw [hZs_s]
        _ = ((zeroMemoryIndices t0).card : ℤ) - ((t0.card - u.card : ℕ) : ℤ) := by
            rw [ht_u]
            ring
  have hZs_D : (s0.card - u.card) ≤ (zeroMemoryIndices s0).card := by
    rw [← hD_card]
    exact hD_le
  have hZt_M : (t0.card - u.card) ≤ (zeroMemoryIndices t0).card := by
    rw [← hM_card]
    exact hM_le
  have hcast_s : ((((zeroMemoryIndices s0).card - (s0.card - u.card) : ℕ)) : ℤ) =
      ((zeroMemoryIndices s0).card : ℤ) - ((s0.card - u.card : ℕ) : ℤ) := by
    apply Nat.cast_sub hZs_D
  have hcast_t : ((((zeroMemoryIndices t0).card - (t0.card - u.card) : ℕ)) : ℤ) =
      ((zeroMemoryIndices t0).card : ℤ) - ((t0.card - u.card : ℕ) : ℤ) := by
    apply Nat.cast_sub hZt_M
  have h_eq_int : ((((zeroMemoryIndices s0).card - (s0.card - u.card) : ℕ)) : ℤ) =
      ((((zeroMemoryIndices t0).card - (t0.card - u.card) : ℕ)) : ℤ) := by
    rw [hcast_s, hcast_t, hint]
  exact Nat.cast_injective h_eq_int
lemma num_eq (F: FixedData) (n: ℕ) (g: P.BigGroup)
    (s0 t0 u : P.Memory g.val) (hu_s : u ≤ s0) (hu_t : u ≤ t0) :
    ((s0.map (fun w => tiltedMu F P n g.val w.1)).prod *
      (((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod)) =
    ((t0.map (fun w => tiltedMu F P n g.val w.1)).prod *
      (((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod)) := by
  have hmult : s0 + (t0 - u) = t0 + (s0 - u) := by
    apply Multiset.ext.mpr
    intro v
    have hu_s_le : u.count v ≤ s0.count v :=
      Multiset.count_le_of_le v hu_s
    have hu_t_le : u.count v ≤ t0.count v :=
      Multiset.count_le_of_le v hu_t
    simp only [Multiset.count_add, Multiset.count_sub]
    omega
  have hmap : ((s0 + (t0 - u)).map (fun w => tiltedMu F P n g.val w.1)).prod =
      ((t0 + (s0 - u)).map (fun w => tiltedMu F P n g.val w.1)).prod := by
    rw [hmult]
  rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add] at hmap
  exact hmap
lemma mass_denom_eq_univ (g: P.Group) (z: P.Memory g) :
    (∏ u ∈ z.toFinset, (((z.count u).factorial : ℝ))) =
      (∏ v : P.Particle g, (((z.count v).factorial : ℝ))) := by
  have hsub : z.toFinset ⊆ (Finset.univ : Finset (P.Particle g)) :=
    Finset.subset_univ _
  have hzero : ∀ v ∈ (Finset.univ : Finset (P.Particle g)), v ∉ z.toFinset →
      ((((z.count v).factorial : ℕ)) : ℝ) = 1 := by
    intro v _ hv
    have hmem : v ∉ z := by
      intro hm
      exact hv (Multiset.mem_toFinset.mpr hm)
    have hcount : z.count v = 0 :=
      Multiset.count_eq_zero_of_notMem hmem
    rw [hcount]
    simp
  have h := Finset.prod_subset hsub (fun v _ hv => hzero v (Finset.mem_univ v) hv)
  exact h
lemma denom_eq (s0 t0 u: P.Memory g.val) :
    (∏ v : P.Particle g.val,
        (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ)))) *
      (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ))) =
      (∏ v : P.Particle g.val,
        (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ)))) *
      (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ))) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  ring
lemma Sym_eq_skeleton (F: FixedData) (n: ℕ) (g: P.BigGroup)
    (s0 t0 u : P.Memory g.val) (hu_s : u ≤ s0) (hu_t : u ≤ t0) :
    ((s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
      (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) *
      (((∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) /
        (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ)))))) *
      ((((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) /
        (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)))) =
    ((t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
      (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) *
      (((∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
        (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ)))))) *
      ((((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) /
        (∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)))) := by
  have hnum := num_eq F n g s0 t0 u hu_s hu_t
  have hMs_ne : (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hMt_ne : (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hU_D_ne : (∏ v : P.Particle g.val,
      (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ)))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hU_M_ne : (∏ v : P.Particle g.val,
      (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ)))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hD_m0_ne : (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hD_D_ne : (∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcount_D : ∀ v : P.Particle g.val, (s0 - u).count v = s0.count v - u.count v :=
    fun v => Multiset.count_sub v s0 u
  have hcount_M : ∀ v : P.Particle g.val, (t0 - u).count v = t0.count v - u.count v :=
    fun v => Multiset.count_sub v t0 u
  have hD_S_eq : (∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)) =
      ∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ)) :=
    Finset.prod_congr rfl (fun v _ => by rw [hcount_D v])
  have hD_T_eq : (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)) =
      ∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ)) :=
    Finset.prod_congr rfl (fun v _ => by rw [hcount_M v])
  rw [hD_S_eq, hD_T_eq]
  have e1 : ((s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
      (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) *
      (((∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) /
        (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ))))))) =
      (s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
        (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ)))) := by
    field_simp
  have e2 : ((t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
      (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) *
      (((∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
        (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ))))))) =
      (t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
        (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ)))) := by
    field_simp
  rw [e1, e2, div_mul_div_comm, div_mul_div_comm]
  have hDen : (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ)))) *
        (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ))) =
      (∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ)))) *
        (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ))) :=
    denom_eq s0 t0 u
  have hDen' : ((∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((s0.count v - u.count v).factorial : ℝ)))) *
        (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ)))) =
      ((∏ v : P.Particle g.val,
          (((u.count v).factorial : ℝ) * (((t0.count v - u.count v).factorial : ℝ)))) *
        (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ)))) := hDen
  rw [hDen', hnum]
lemma coeff_eq_skeleton (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 u : P.Memory g.val)
    (hV : 0 < P.V g.val) (hd : 0 < d)
    (hu_s : u ≤ s0) (hu_t : u ≤ t0)
    (hQeq : (zeroMemoryIndices s0).card - (s0.card - u.card) =
      (zeroMemoryIndices t0).card - (t0.card - u.card)) :
    ((eta F n i / rho) ^ (s0.card - u.card) *
      (visitQ F.q n i / rho ^ (2 : ℕ)) ^
        ((zeroMemoryIndices s0).card - (s0.card - u.card))) *
      (((eta F n i * P.V g.val / rho) ^ (t0 - u).card *
        d ^ (t0 - u).card)) =
      ((d * P.V g.val) ^ t0.card / ((d * P.V g.val) ^ s0.card)) *
      (((eta F n i / rho) ^ (t0.card - u.card) *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
        (((eta F n i * P.V g.val / rho) ^ (s0 - u).card *
          d ^ (s0 - u).card))) := by
  have hu_s_card : u.card ≤ s0.card := Multiset.card_le_card hu_s
  have hu_t_card : u.card ≤ t0.card := Multiset.card_le_card hu_t
  have hDs : (s0 - u).card = s0.card - u.card := by
    have hadd : u.card + (s0 - u).card = s0.card := by
      have h : u + (s0 - u) = s0 := by
        rw [add_comm]
        exact Multiset.add_sub_cancel hu_s
      have hc := congrArg Multiset.card h
      simpa only [Multiset.card_add] using hc
    omega
  have hMt : (t0 - u).card = t0.card - u.card := by
    have hadd : u.card + (t0 - u).card = t0.card := by
      have h : u + (t0 - u) = t0 := by
        rw [add_comm]
        exact Multiset.add_sub_cancel hu_t
      have hc := congrArg Multiset.card h
      simpa only [Multiset.card_add] using hc
    omega
  rw [hDs, hMt, hQeq]
  have hDV_pos : 0 < d * P.V g.val := mul_pos hd hV
  have hDV_ne : (d * P.V g.val) ≠ 0 := ne_of_gt hDV_pos
  have hDV_s_ne : ((d * P.V g.val) ^ s0.card) ≠ 0 := pow_ne_zero _ hDV_ne
  have hs_eq : u.card + (s0.card - u.card) = s0.card :=
    Nat.add_sub_cancel' hu_s_card
  have ht_eq : u.card + (t0.card - u.card) = t0.card :=
    Nat.add_sub_cancel' hu_t_card
  have hDV_s : (d * P.V g.val) ^ s0.card =
      (d * P.V g.val) ^ u.card * (d * P.V g.val) ^ (s0.card - u.card) := by
    rw [← pow_add, hs_eq]
  have hDV_t : (d * P.V g.val) ^ t0.card =
      (d * P.V g.val) ^ u.card * (d * P.V g.val) ^ (t0.card - u.card) := by
    rw [← pow_add, ht_eq]
  have hC_eq : (eta F n i / rho) * (d * P.V g.val) =
      (eta F n i * P.V g.val / rho) * d := by ring
  have hMain : (eta F n i / rho) ^ (s0.card - u.card) *
        ((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card)) *
        (d * P.V g.val) ^ s0.card =
      (d * P.V g.val) ^ t0.card *
        ((eta F n i / rho) ^ (t0.card - u.card) *
          ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card))) := by
    rw [hDV_s, hDV_t]
    have hBd_s : (eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card) =
        ((eta F n i / rho) * (d * P.V g.val)) ^ (s0.card - u.card) := by
      rw [hC_eq, mul_pow]
    have hBd_t : (eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card) =
        ((eta F n i / rho) * (d * P.V g.val)) ^ (t0.card - u.card) := by
      rw [hC_eq, mul_pow]
    rw [hBd_s, hBd_t, mul_pow, mul_pow]
    ring
  have hMainQ : ((eta F n i / rho) ^ (s0.card - u.card) *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
        ((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card))) *
        (d * P.V g.val) ^ s0.card =
      (d * P.V g.val) ^ t0.card *
        ((eta F n i / rho) ^ (t0.card - u.card) *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
          ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card))) := by
    linear_combination
      (visitQ F.q n i / rho ^ (2 : ℕ)) ^
        ((zeroMemoryIndices t0).card - (t0.card - u.card)) * hMain
  have hdiv : ((d * P.V g.val) ^ t0.card / ((d * P.V g.val) ^ s0.card)) *
        (((eta F n i / rho) ^ (t0.card - u.card) *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
          (((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) *
            d ^ (s0.card - u.card)))) =
      ((d * P.V g.val) ^ t0.card *
        ((eta F n i / rho) ^ (t0.card - u.card) *
          (visitQ F.q n i / rho ^ (2 : ℕ)) ^
            ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
          ((eta F n i * P.V g.val / rho) ^ (s0.card - u.card) * d ^ (s0.card - u.card)))) /
        ((d * P.V g.val) ^ s0.card) := by
    ring
  have hlhs : ((eta F n i / rho) ^ (s0.card - u.card) *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
        (((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) *
          d ^ (t0.card - u.card))) =
      (eta F n i / rho) ^ (s0.card - u.card) *
        (visitQ F.q n i / rho ^ (2 : ℕ)) ^
          ((zeroMemoryIndices t0).card - (t0.card - u.card)) *
        ((eta F n i * P.V g.val / rho) ^ (t0.card - u.card) * d ^ (t0.card - u.card)) := by
    ring
  rw [hlhs, hdiv, eq_div_iff hDV_s_ne]
  linear_combination hMainQ
lemma perU_mass_eq (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 u : P.Memory g.val)
    (hV : 0 < P.V g.val)
    (hd : 0 < d)
    (hagree_st : ∀ v : P.Particle g.val, ¬ isZeroParticle v → s0.count v = t0.count v) :
    P.groupMemoryMass F n g.val s0 * ((fiberA (P := P) (g := g) s0 u).card : ℝ) *
      perU_term F n rho d i g s0 t0 u =
      singleReversal P d g s0 t0 *
      (P.groupMemoryMass F n g.val t0 * ((fiberA (P := P) (g := g) t0 u).card : ℝ) *
        perU_term F n rho d i g t0 s0 u) := by
  by_cases hu_s : u ≤ s0
  · by_cases hu_t : u ≤ t0
    · by_cases hagree_u : nonzeroPreserved (P := P) (g := g) s0 u
      ·
        have hagree_tu : nonzeroPreserved (P := P) (g := g) t0 u := fun v hv =>
          (hagree_u v hv).trans (hagree_st v hv)
        have hvalid_s : nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0 :=
          ⟨hagree_u, hu_s⟩
        have hvalid_t : nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0 :=
          ⟨hagree_tu, hu_t⟩
        have hfib_s := fiberA_real s0 u hvalid_s
        have hfib_t := fiberA_real t0 u hvalid_t
        have hfib_s' : ((fiberA (P := P) (g := g) s0 u).card : ℝ) =
            (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) /
              ((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ)))) := by
          rw [hfib_s, Finset.prod_mul_distrib]
        have hfib_t' : ((fiberA (P := P) (g := g) t0 u).card : ℝ) =
            (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
              ((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ)))) := by
          rw [hfib_t, Finset.prod_mul_distrib]
        have hbirth_Ms : birthValid (P := P) (g := g) (s0 - u) (s0 - u).card := by
          constructor
          · rfl
          · intro v hv
            have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
              unfold isZeroParticle
              exact hv
            have hu_eq := hagree_u v hnz
            have hcount : (s0 - u).count v = s0.count v - u.count v :=
              Multiset.count_sub v s0 u
            rw [hcount, hu_eq, Nat.sub_self]
        have hbirth_Mt : birthValid (P := P) (g := g) (t0 - u) (t0 - u).card := by
          constructor
          · rfl
          · intro v hv
            have hnz : ¬ isZeroParticle (P := P) (g := g) v := by
              unfold isZeroParticle
              exact hv
            have hu_eq := hagree_tu v hnz
            have hcount : (t0 - u).count v = t0.count v - u.count v :=
              Multiset.count_sub v t0 u
            rw [hcount, hu_eq, Nat.sub_self]
        have hperU_fwd : perU_term F n rho d i g s0 t0 u =
            ((eta F n i / rho) ^ (s0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices s0).card - (s0.card - u.card))) *
            (((eta F n i * P.V g.val / rho) ^ (t0 - u).card *
              d ^ (t0 - u).card) *
              ((((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) *
                (((∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)))⁻¹))) := by
          unfold perU_term
          rw [dite_eq_left hu_t, dite_eq_left hbirth_Mt]
        have hperU_rev : perU_term F n rho d i g t0 s0 u =
            ((eta F n i / rho) ^ (t0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
            (((eta F n i * P.V g.val / rho) ^ (s0 - u).card *
              d ^ (s0 - u).card) *
              ((((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) *
                (((∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)))⁻¹))) := by
          unfold perU_term
          rw [dite_eq_left hu_s, dite_eq_left hbirth_Ms]
        have hQeq := Q_exp_eq s0 t0 u hagree_st hagree_u hu_s hu_t
        have hmass_s : P.groupMemoryMass F n g.val s0 =
            (s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) := by
          unfold PrimeGroups.groupMemoryMass
          rw [mass_denom_eq_univ _ _]
        have hmass_t : P.groupMemoryMass F n g.val t0 =
            (t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) := by
          unfold PrimeGroups.groupMemoryMass
          rw [mass_denom_eq_univ _ _]
        have hDV_ne : (d * P.V g.val) ≠ 0 := ne_of_gt (mul_pos hd hV)
        have hRev : singleReversal P d g s0 t0 =
            (d * P.V g.val) ^ t0.card / ((d * P.V g.val) ^ s0.card) := by
          unfold singleReversal
          rw [zpow_sub₀ hDV_ne, zpow_natCast, zpow_natCast]
        have hSym := Sym_eq_skeleton F n g s0 t0 u hu_s hu_t
        simp only [Finset.prod_mul_distrib] at hSym
        have hCoeff := coeff_eq_skeleton F n rho d i g s0 t0 u hV hd hu_s hu_t hQeq
        rw [hmass_s, hmass_t, hfib_s', hfib_t', hperU_fwd, hperU_rev, hRev]
        have hLHS_factor :
            (s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) *
              ((∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) /
                ((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ))))) *
              (((eta F n i / rho) ^ (s0.card - u.card) *
                (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                  ((zeroMemoryIndices s0).card - (s0.card - u.card))) *
                (((eta F n i * P.V g.val / rho) ^ (t0 - u).card * d ^ (t0 - u).card) *
                  (((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
                    ((∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)))⁻¹))) =
            (((s0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) *
              (((∏ v : P.Particle g.val, (((s0.count v).factorial : ℝ))) /
                (((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((s0.count v - u.count v).factorial : ℝ))))))) *
              ((((t0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) /
                (∏ v : P.Particle g.val, (((t0 - u).count v).factorial : ℝ)))) *
            (((eta F n i / rho) ^ (s0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices s0).card - (s0.card - u.card))) *
              (((eta F n i * P.V g.val / rho) ^ (t0 - u).card * d ^ (t0 - u).card)))) := by
          ring
        have hRHS_factor :
            (t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) *
              ((∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
                ((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ))))) *
              (((eta F n i / rho) ^ (t0.card - u.card) *
                (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                  ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
                (((eta F n i * P.V g.val / rho) ^ (s0 - u).card * d ^ (s0 - u).card) *
                  (((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod *
                    ((∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)))⁻¹))) =
            (((t0.map (fun w => tiltedMu F P n g.val w.1)).prod /
              (∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) *
              (((∏ v : P.Particle g.val, (((t0.count v).factorial : ℝ))) /
                (((∏ v : P.Particle g.val, (((u.count v).factorial : ℝ))) *
                  (∏ v : P.Particle g.val, (((t0.count v - u.count v).factorial : ℝ))))))) *
              ((((s0 - u).map (fun w => tiltedMu F P n g.val w.1)).prod) /
                (∏ v : P.Particle g.val, (((s0 - u).count v).factorial : ℝ)))) *
            (((eta F n i / rho) ^ (t0.card - u.card) *
              (visitQ F.q n i / rho ^ (2 : ℕ)) ^
                ((zeroMemoryIndices t0).card - (t0.card - u.card))) *
              (((eta F n i * P.V g.val / rho) ^ (s0 - u).card * d ^ (s0 - u).card)))) := by
          ring
        rw [hLHS_factor, hRHS_factor, hSym, hCoeff]
        ring
      ·
        have hnpres_t : ¬ nonzeroPreserved (P := P) (g := g) t0 u := by
          intro ht
          apply hagree_u
          intro v hv
          have hs_eq := hagree_st v hv
          have ht_eq := ht v hv
          exact ht_eq.trans hs_eq.symm
        have hnvalid_s : ¬ (nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0) :=
          fun h => hagree_u h.1
        have hnvalid_t : ¬ (nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0) :=
          fun h => hnpres_t h.1
        have hfib_s0 : (fiberA (P := P) (g := g) s0 u).card = 0 := by
          have hcard : (fiberA (P := P) (g := g) s0 u).card =
              (if nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0 then
                ∏ v : P.Particle g.val, Nat.choose (s0.count v) (u.count v)
              else 0) := fiberA_card (P := P) (g := g) s0 u
          rw [ite_eq_right hnvalid_s] at hcard
          exact hcard
        have hfib_t0 : (fiberA (P := P) (g := g) t0 u).card = 0 := by
          have hcard : (fiberA (P := P) (g := g) t0 u).card =
              (if nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0 then
                ∏ v : P.Particle g.val, Nat.choose (t0.count v) (u.count v)
              else 0) := fiberA_card (P := P) (g := g) t0 u
          rw [ite_eq_right hnvalid_t] at hcard
          exact hcard
        simp only [hfib_s0, hfib_t0, Nat.cast_zero, mul_zero, zero_mul]
    ·
      have hperU_fwd0 : perU_term F n rho d i g s0 t0 u = 0 := by
        unfold perU_term
        rw [dite_eq_right hu_t]
      have hnvalid_t : ¬ (nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0) :=
        fun h => hu_t h.2
      have hfib_t0 : (fiberA (P := P) (g := g) t0 u).card = 0 := by
        have hcard : (fiberA (P := P) (g := g) t0 u).card =
            (if nonzeroPreserved (P := P) (g := g) t0 u ∧ u ≤ t0 then
              ∏ v : P.Particle g.val, Nat.choose (t0.count v) (u.count v)
            else 0) := fiberA_card (P := P) (g := g) t0 u
        rw [ite_eq_right hnvalid_t] at hcard
        exact hcard
      simp only [hperU_fwd0, hfib_t0, Nat.cast_zero, mul_zero, zero_mul]
  ·
    have hnvalid_s : ¬ (nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0) :=
      fun h => hu_s h.2
    have hfib_s0 : (fiberA (P := P) (g := g) s0 u).card = 0 := by
      have hcard : (fiberA (P := P) (g := g) s0 u).card =
          (if nonzeroPreserved (P := P) (g := g) s0 u ∧ u ≤ s0 then
            ∏ v : P.Particle g.val, Nat.choose (s0.count v) (u.count v)
          else 0) := fiberA_card (P := P) (g := g) s0 u
      rw [ite_eq_right hnvalid_s] at hcard
      exact hcard
    have hperU_rev0 : perU_term F n rho d i g t0 s0 u = 0 := by
      unfold perU_term
      rw [dite_eq_right hu_s]
    simp only [hfib_s0, hperU_rev0, Nat.cast_zero, mul_zero, zero_mul]
end Erdos821.P3Adj
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Adj
open Erdos821.Blueprint.Graph hiding GhostChoice absoluteMemoryGhostKernel absoluteScaledMemoryGhostKernel deleteMemoryIndices ghostBirthCount ghostChoiceValid ghostChoiceWeight ghostReversalFactor memoryEntry memoryGhostKernel zeroBirthBatch zeroMemoryIndices
open Erdos821.S2Core
variable {P: PrimeGroups} {g: P.BigGroup}
lemma fiberA_card_eq_zero_of_not_mem (s u: P.Memory g.val)
    (h : u ∉ Finset.image (fun A : Finset (Fin s.card) => deleteMemoryIndices s A)
      (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s))) :
    (fiberA (P := P) (g := g) s u).card = 0 := by
  by_contra hne
  have hpos : 0 < (fiberA (P := P) (g := g) s u).card :=
    Nat.pos_of_ne_zero hne
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
  have hmem : A ⊆ zeroMemoryIndices s ∧ deleteMemoryIndices s A = u := by
    simpa only [fiberA, Finset.mem_filter, Finset.mem_univ, true_and] using hA
  have hA_mem : A ∈ Finset.univ.filter (fun A : Finset (Fin s.card) => A ⊆ zeroMemoryIndices s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ A, hmem.1⟩
  have hu : deleteMemoryIndices s A ∈ Finset.image
      (fun A : Finset (Fin s.card) => deleteMemoryIndices s A)
      (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s)) :=
    Finset.mem_image_of_mem _ hA_mem
  rw [hmem.2] at hu
  exact h hu
lemma single_mass_kernel_eq (F: FixedData) (n: ℕ) (rho d: ℝ) (i: Fin (n + 1))
    (g : P.BigGroup) (s0 t0 : P.Memory g.val)
    (hrho : 0 < rho) (hV : 0 < P.V g.val)
    (hbase : ∀ q : P.Prime g.val, 0 < baselinePrime F n q.val)
    (hd : 0 < d)
    (hagree_st : ∀ v : P.Particle g.val, ¬ isZeroParticle v → s0.count v = t0.count v) :
    P.groupMemoryMass F n g.val s0 * singleKernel F n rho d i g s0 t0 =
      singleReversal P d g s0 t0 *
        (P.groupMemoryMass F n g.val t0 * singleKernel F n rho d i g t0 s0) := by
  have hker_s := singleKernel_eq_image_sum F n rho d i g s0 t0 hrho hV hbase
  have hker_t := singleKernel_eq_image_sum F n rho d i g t0 s0 hrho hV hbase
  rw [hker_s, hker_t]
  let Ss := Finset.image (fun A : Finset (Fin s0.card) => deleteMemoryIndices s0 A)
    (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices s0))
  let St := Finset.image (fun A : Finset (Fin t0.card) => deleteMemoryIndices t0 A)
    (Finset.univ.filter (fun A => A ⊆ zeroMemoryIndices t0))
  let S := Ss ∪ St
  have hSs_sub : Ss ⊆ S := Finset.subset_union_left
  have hSt_sub : St ⊆ S := Finset.subset_union_right
  have hsum_s : (∑ u ∈ Ss, ((fiberA (P := P) (g := g) s0 u).card : ℝ) *
      perU_term F n rho d i g s0 t0 u) =
      (∑ u ∈ S, ((fiberA (P := P) (g := g) s0 u).card : ℝ) *
        perU_term F n rho d i g s0 t0 u) := by
    apply Finset.sum_subset hSs_sub
    intro u huS huNot
    have hfib0 : (fiberA (P := P) (g := g) s0 u).card = 0 :=
      fiberA_card_eq_zero_of_not_mem s0 u huNot
    simp only [hfib0, Nat.cast_zero, zero_mul]
  have hsum_t : (∑ u ∈ St, ((fiberA (P := P) (g := g) t0 u).card : ℝ) *
      perU_term F n rho d i g t0 s0 u) =
      (∑ u ∈ S, ((fiberA (P := P) (g := g) t0 u).card : ℝ) *
        perU_term F n rho d i g t0 s0 u) := by
    apply Finset.sum_subset hSt_sub
    intro u huS huNot
    have hfib0 : (fiberA (P := P) (g := g) t0 u).card = 0 :=
      fiberA_card_eq_zero_of_not_mem t0 u huNot
    simp only [hfib0, Nat.cast_zero, zero_mul]
  rw [hsum_s, hsum_t, Finset.mul_sum, Finset.mul_sum]
  have hinner : (∑ u ∈ S, P.groupMemoryMass F n g.val s0 *
      (((fiberA (P := P) (g := g) s0 u).card : ℝ) *
        perU_term F n rho d i g s0 t0 u)) =
      (∑ u ∈ S, singleReversal P d g s0 t0 *
        (P.groupMemoryMass F n g.val t0 *
          (((fiberA (P := P) (g := g) t0 u).card : ℝ) *
            perU_term F n rho d i g t0 s0 u))) := by
    apply Finset.sum_congr rfl
    intro u _
    have hpu := perU_mass_eq F n rho d i g s0 t0 u hV hd hagree_st
    linear_combination hpu
  rw [hinner, ← Finset.mul_sum]
theorem GhostAdjointTask_proof: Erdos821.S2Core.GhostAdjointTask := by
  intro F P J n r hV hbase d hd i s t
  have hd_pos : 0 < d := by rcases hd with rfl | rfl <;> norm_num
  have hrho : 0 < r.rho := r.rho_pos
  have hVbig : ∀ g : P.BigGroup, 0 < P.V g.val := fun g => hV g.val
  have hbase_big : ∀ (g : P.BigGroup) (q : P.Prime g.val), 0 < baselinePrime F n q.val :=
    fun g q => hbase g q
  by_cases hcoord : s.1 = t.1 ∧ s.2.1 = t.2.1
  · have hker_st := globalKernel_eq_prod F J n r.rho d i s t hcoord
    have hcoord_symm : t.1 = s.1 ∧ t.2.1 = s.2.1 := ⟨hcoord.1.symm, hcoord.2.symm⟩
    have hker_ts := globalKernel_eq_prod F J n r.rho d i t s hcoord_symm
    have hRevProd : ghostReversalFactor d t s =
        ∏ g : P.BigGroup, singleReversal P d g (s.2.2 g) (t.2.2 g) := rfl
    by_cases hsmall : P.smallPhysical s.1 s.2.1
    · have hsmall_t : P.smallPhysical t.1 t.2.1 := by
        rw [← hcoord.1, ← hcoord.2]
        exact hsmall
      have hmass_s : P.memoryMass F J n s =
          (Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, ∏ k, tiltedMu F P n g.val (s.2.1 g.val k)) *
            (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2.2 g)) := by
        unfold PrimeGroups.memoryMass
        rw [ite_eq_left hsmall]
      have hmass_t : P.memoryMass F J n t =
          (Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, ∏ k, tiltedMu F P n g.val (s.2.1 g.val k)) *
            (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g)) := by
        unfold PrimeGroups.memoryMass
        rw [ite_eq_left hsmall_t]
        rw [← hcoord.2]
      by_cases hmismatch : ∃ g : P.BigGroup, ∃ v : P.Particle g.val,
          ¬ isZeroParticle v ∧ (s.2.2 g).count v ≠ (t.2.2 g).count v
      · obtain ⟨g0, v0, hv0, hne⟩ := hmismatch
        have hmis : ∃ v : P.Particle g0.val,
            ¬ isZeroParticle v ∧ (s.2.2 g0).count v ≠ (t.2.2 g0).count v :=
          ⟨v0, hv0, hne⟩
        have hker_st0 : singleKernel F n r.rho d i g0 (s.2.2 g0) (t.2.2 g0) = 0 :=
          singleKernel_eq_zero_of_mismatch hmis F n r.rho d i
        have hmis_symm : ∃ v : P.Particle g0.val,
            ¬ isZeroParticle v ∧ (t.2.2 g0).count v ≠ (s.2.2 g0).count v :=
          ⟨v0, hv0, fun h => hne h.symm⟩
        have hker_ts0 : singleKernel F n r.rho d i g0 (t.2.2 g0) (s.2.2 g0) = 0 :=
          singleKernel_eq_zero_of_mismatch hmis_symm F n r.rho d i
        have hprod_st0 : (∏ g : P.BigGroup, singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ g0) hker_st0
        have hprod_ts0 : (∏ g : P.BigGroup, singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ g0) hker_ts0
        rw [hmass_s, hmass_t, hker_st, hker_ts, hprod_st0, hprod_ts0]
        ring
      · push Not at hmismatch
        have hagree_all : ∀ (g : P.BigGroup) (v : P.Particle g.val),
            ¬ isZeroParticle v → (s.2.2 g).count v = (t.2.2 g).count v := by
          intro g v hv
          by_contra hne
          exact hne (hmismatch g v hv)
        have hPerGroup : ∀ g : P.BigGroup,
            P.groupMemoryMass F n g.val (s.2.2 g) *
              singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g) =
              singleReversal P d g (s.2.2 g) (t.2.2 g) *
                (P.groupMemoryMass F n g.val (t.2.2 g) *
                  singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)) := by
          intro g
          exact single_mass_kernel_eq F n r.rho d i g (s.2.2 g) (t.2.2 g)
            hrho (hVbig g) (hbase_big g) hd_pos (hagree_all g)
        have hProd : (∏ g : P.BigGroup,
            (P.groupMemoryMass F n g.val (s.2.2 g) *
              singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g))) =
            (∏ g : P.BigGroup,
              (singleReversal P d g (s.2.2 g) (t.2.2 g) *
                (P.groupMemoryMass F n g.val (t.2.2 g) *
                  singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)))) := by
          apply Finset.prod_congr rfl
          intro g _
          exact hPerGroup g
        have hL : (∏ g : P.BigGroup,
            (P.groupMemoryMass F n g.val (s.2.2 g) *
              singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g))) =
            (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2.2 g)) *
              (∏ g : P.BigGroup, singleKernel F n r.rho d i g (s.2.2 g) (t.2.2 g)) := by
          rw [Finset.prod_mul_distrib]
        have hR1 : (∏ g : P.BigGroup,
            (singleReversal P d g (s.2.2 g) (t.2.2 g) *
              (P.groupMemoryMass F n g.val (t.2.2 g) *
                singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)))) =
            (∏ g : P.BigGroup, singleReversal P d g (s.2.2 g) (t.2.2 g)) *
              (∏ g : P.BigGroup, (P.groupMemoryMass F n g.val (t.2.2 g) *
                singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g))) := by
          rw [Finset.prod_mul_distrib]
        have hR2 : (∏ g : P.BigGroup, (P.groupMemoryMass F n g.val (t.2.2 g) *
            singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g))) =
            (∏ g : P.BigGroup, P.groupMemoryMass F n g.val (t.2.2 g)) *
              (∏ g : P.BigGroup, singleKernel F n r.rho d i g (t.2.2 g) (s.2.2 g)) := by
          rw [Finset.prod_mul_distrib]
        rw [hL, hR1, hR2] at hProd
        rw [hmass_s, hmass_t, hker_st, hker_ts, hRevProd]
        have hC : (Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, ∏ k, tiltedMu F P n g.val (s.2.1 g.val k)) =
            (Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, ∏ k, tiltedMu F P n g.val (s.2.1 g.val k)) := rfl
        linear_combination
          ((Fintype.card P.SmallResidues : ℝ)⁻¹ *
            (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ)) *
            (∏ g : P.BigGroup, ∏ k, tiltedMu F P n g.val (s.2.1 g.val k))) * hProd
    · have hsmall_t : ¬ P.smallPhysical t.1 t.2.1 := by
        rw [← hcoord.1, ← hcoord.2]
        exact hsmall
      have hmass_s0 : P.memoryMass F J n s = 0 := by
        unfold PrimeGroups.memoryMass
        rw [ite_eq_right hsmall]
      have hmass_t0 : P.memoryMass F J n t = 0 := by
        unfold PrimeGroups.memoryMass
        rw [ite_eq_right hsmall_t]
      rw [hmass_s0, hmass_t0]
      ring
  · have hcoord_symm : ¬ (t.1 = s.1 ∧ t.2.1 = s.2.1) := by
      rintro ⟨h1, h2⟩
      exact hcoord ⟨h1.symm, h2.symm⟩
    have hker_st0 : absoluteScaledMemoryGhostKernel F J n r.rho d i s t = 0 := by
      unfold absoluteScaledMemoryGhostKernel
      rw [ite_eq_right hcoord]
    have hker_ts0 : absoluteScaledMemoryGhostKernel F J n r.rho d i t s = 0 := by
      unfold absoluteScaledMemoryGhostKernel
      rw [ite_eq_right hcoord_symm]
    rw [hker_st0, hker_ts0]
    ring
end Erdos821.P3Adj
theorem Erdos821.S2Core.GhostAdjointTask_proof: Erdos821.S2Core.GhostAdjointTask :=
  Erdos821.P3Adj.GhostAdjointTask_proof
end
end

section
namespace Erdos408.OneSided
open Filter Finset
theorem mem_band_bounds {x a: ℝ} {p: ℕ} (hp: p ∈ band x a) :
    Real.exp (Real.log x ^ a) ≤ p ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) := by
  unfold band at hp
  rw [mem_filter, mem_Icc] at hp
  exact ⟨Nat.ceil_le.1 hp.1.1, (Nat.le_floor_iff (by positivity)).1 hp.1.2⟩
theorem eventually_two_mul_rpow_lt {g: ℝ} (hg: 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ a a' : ℝ, a + g ≤ a' → 2 * Real.log x ^ a < Real.log x ^ a' := by
  have hLg := (tendsto_rpow_atTop hg).comp Real.tendsto_log_atTop
  filter_upwards [hLg.eventually_gt_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL a a' h
  have hx' : 2 < Real.log x ^ g := hx
  have hLa : 0 < Real.log x ^ a := by positivity
  calc 2 * Real.log x ^ a < Real.log x ^ a * Real.log x ^ g := by nlinarith
    _ = Real.log x ^ (a + g) := (Real.rpow_add (by linarith) a g).symm
    _ ≤ Real.log x ^ a' := Real.rpow_le_rpow_of_exponent_le hL h
theorem eventually_band_disjoint {g: ℝ} (hg: 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ a a' : ℝ, a + g ≤ a' → Disjoint (band x a) (band x a') := by
  filter_upwards [eventually_two_mul_rpow_lt hg] with x hx a a' h
  refine disjoint_left.2 fun p hp hp' => ?_
  have := Real.exp_lt_exp.2 (hx a a' h)
  linarith [(mem_band_bounds hp).2, (mem_band_bounds hp').1]
theorem exp_le_of_mem_band {x a: ℝ} {p: ℕ} (hp: p ∈ band x a) :
    Real.exp (Real.log x ^ a) ≤ p :=
  (mem_band_bounds hp).1
theorem le_exp_of_mem_band {x a: ℝ} {p: ℕ} (hp: p ∈ band x a) :
    (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) :=
  (mem_band_bounds hp).2
theorem eventually_lt_roughLevel {ahi: ℝ} (hahi: ahi < 1 / 5) :
    ∀ᶠ x : ℝ in atTop, ∀ a ≤ ahi, ∀ p ∈ band x a, (p : ℝ) < roughLevel x := by
  filter_upwards [eventually_two_mul_rpow_lt (show 0 < 0.24 - ahi by linarith)]
    with x hx a ha p hp
  have := Real.exp_lt_exp.2 (hx a 0.24 (by linarith))
  unfold roughLevel
  linarith [le_exp_of_mem_band hp]
theorem eventually_not_dvd_of_isRough {ahi: ℝ} (hahi: ahi < 1 / 5) :
    ∀ᶠ x : ℝ in atTop, ∀ a ≤ ahi, ∀ p ∈ band x a, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m := by
  filter_upwards [eventually_lt_roughLevel hahi] with x hx a ha p hp m hm hrough hdvd
  have hpm : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.2 ⟨TypeII.band_prime hp, hdvd, hm⟩
  linarith [hx a ha p hp, hrough p hpm]
theorem eventually_rpow_lt_of_mem_band {alo: ℝ} (halo: 0 < alo) (A: ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ a, alo ≤ a → ∀ p ∈ band x a, Real.log x ^ A < p := by
  have hexp := (tendsto_exp_div_rpow_atTop (A / alo)).comp
    ((tendsto_rpow_atTop halo).comp Real.tendsto_log_atTop)
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL a ha p hp
  have hx' : 1 < Real.exp (Real.log x ^ alo) / (Real.log x ^ alo) ^ (A / alo) := hx
  rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ halo.ne'] at hx'
  rw [one_lt_div (by positivity)] at hx'
  have hle : Real.exp (Real.log x ^ alo) ≤ Real.exp (Real.log x ^ a) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL ha)
  linarith [exp_le_of_mem_band hp]
theorem eventually_harmonicMass_band {alo: ℝ} (halo: 1 / 10 ≤ alo) :
    ∀ᶠ x : ℝ in atTop, ∀ a, alo ≤ a →
      1 / 2 ≤ harmonicMass (band x a) ∧ harmonicMass (band x a) ≤ 1 := by
  obtain ⟨L₀, hL₀⟩ := TypeII.harmonicMass_band_ge
  obtain ⟨E, hE0, hE⟩ := mertens_second
  have hL10 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp Real.tendsto_log_atTop
  filter_upwards [hL10.eventually_ge_atTop (5 + 4 * E),
    Real.tendsto_log_atTop.eventually_ge_atTop (max L₀ 1)] with x hx hL a ha
  have hL1 : 1 ≤ Real.log x := le_of_max_le_right hL
  refine ⟨hL₀ x a (le_of_max_le_left hL) (halo.trans ha), ?_⟩
  set u := Real.log x ^ a with hu
  have hu5 : 5 + 4 * E ≤ u :=
    (show 5 + 4 * E ≤ Real.log x ^ (1 / 10 : ℝ) from hx).trans
      (Real.rpow_le_rpow_of_exponent_le hL1 (halo.trans ha))
  have hsub : band x a ⊆ primesIoc (Real.exp (u - 1)) (Real.exp (2 * u)) := by
    intro p hp
    have := Real.exp_lt_exp.2 (show u - 1 < u by linarith)
    exact mem_primesIoc.2 ⟨TypeII.band_prime hp, by linarith [exp_le_of_mem_band hp],
      le_exp_of_mem_band hp⟩
  have hy2 : 2 ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have hm := hE (Real.exp (u - 1)) (Real.exp (2 * u)) hy2 (Real.exp_le_exp.2 (by linarith))
  rw [Real.log_exp, Real.log_exp, abs_le] at hm
  have hu1 : 0 < u - 1 := by linarith
  have hlog : Real.log (2 * u / (u - 1)) ≤ Real.log 2 + 1 / (u - 1) := by
    have hq : 0 < u / (u - 1) := div_pos (by linarith) hu1
    rw [mul_div_assoc, Real.log_mul two_ne_zero hq.ne']
    have h1 := Real.log_le_sub_one_of_pos hq
    have h2 : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp; ring
    linarith
  have hEdiv : 1 / (u - 1) + E / (u - 1) ≤ 1 / 4 := by
    rw [← add_div, div_le_iff₀ hu1]
    linarith
  have hsum : harmonicMass (band x a) ≤
      ∑ p ∈ primesIoc (Real.exp (u - 1)) (Real.exp (2 * u)), (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  linarith [hm.2, Real.log_two_lt_d9]
theorem sum_band_inv_sq_le (x a: ℝ) :
    ∑ p ∈ band x a, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * Real.exp (-Real.log x ^ a) := by
  set N := ⌈Real.exp (Real.log x ^ a)⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos _)).ne'
  have hsub : band x a ⊆ Ioo (N - 1) (⌊Real.exp (2 * Real.log x ^ a)⌋₊ + 1) := by
    intro p hp
    unfold band at hp
    rw [mem_filter, mem_Icc] at hp
    rw [mem_Ioo]
    omega
  have hcast : (((N - 1 : ℕ) : ℝ) + 1) = N := by
    rw [Nat.cast_sub hN1, Nat.cast_one, sub_add_cancel]
  calc ∑ p ∈ band x a, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ Ioo (N - 1) (⌊Real.exp (2 * Real.log x ^ a)⌋₊ + 1), ((p : ℝ) ^ 2)⁻¹ := by
        simp_rw [one_div]
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 / (((N - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ ≤ 2 / Real.exp (Real.log x ^ a) := by
        rw [hcast]
        exact div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) (Nat.le_ceil _)
    _ = 2 * Real.exp (-Real.log x ^ a) := by rw [Real.exp_neg, div_eq_mul_inv]
theorem card_band_le (x a: ℝ): ((band x a).card: ℝ) ≤ Real.exp (2 * Real.log x ^ a) := by
  have hN1 : 1 ≤ ⌈Real.exp (Real.log x ^ a)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.exp_pos _)).ne'
  have hcard : (band x a).card ≤ ⌊Real.exp (2 * Real.log x ^ a)⌋₊ := by
    unfold band
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    omega
  calc ((band x a).card : ℝ) ≤ ⌊Real.exp (2 * Real.log x ^ a)⌋₊ := by exact_mod_cast hcard
    _ ≤ Real.exp (2 * Real.log x ^ a) := Nat.floor_le (Real.exp_pos _).le
theorem labelProduct_bounds {K: ℕ} {x: ℝ} {a: Fin K → ℝ} {p: Fin K → ℕ}
    (hp : ∀ i, p i ∈ band x (a i)) :
    Real.exp (∑ i, Real.log x ^ a i) ≤ ∏ i, (p i : ℝ) ∧
      ∏ i, (p i : ℝ) ≤ Real.exp (2 * ∑ i, Real.log x ^ a i) := by
  constructor
  · rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => exp_le_of_mem_band (hp i)
  · rw [mul_sum, Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => le_exp_of_mem_band (hp i)
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
