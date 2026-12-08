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
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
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
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma groupMemoryMass_translateMemory (F: FixedData) (n: ℕ) (d: ℤ) (g: P.Group)
    (z : P.Memory g) :
    P.groupMemoryMass F n g (Erdos821.S2Core.translateMemory d z) = P.groupMemoryMass F n g z := by
  rw [groupMemoryMass_eq_div_multFact, groupMemoryMass_eq_div_multFact,
    multFact_translateMemory]
  congr 1
  unfold Erdos821.S2Core.translateMemory
  rw [Multiset.map_map]
  rfl
lemma multFact_cons {α: Type*} [Fintype α] [DecidableEq α] (a: α) (u: Multiset α) :
    multFact (a ::ₘ u) = ((u.count a + 1 : ℕ) : ℝ) * multFact u := by
  rw [multFact_eq_prod_univ, multFact_eq_prod_univ]
  have h1 := Finset.mul_prod_erase (Finset.univ : Finset α)
    (fun x => (((a ::ₘ u).count x).factorial : ℝ)) (Finset.mem_univ a)
  have h2 := Finset.mul_prod_erase (Finset.univ : Finset α)
    (fun x => ((u.count x).factorial : ℝ)) (Finset.mem_univ a)
  rw [← h1, ← h2]
  have hca : (((a ::ₘ u).count a).factorial : ℝ) =
      ((u.count a + 1 : ℕ) : ℝ) * ((u.count a).factorial : ℝ) := by
    rw [Multiset.count_cons_self, Nat.factorial_succ, Nat.cast_mul]
  have hrest : (∏ x ∈ Finset.univ.erase a, (((a ::ₘ u).count x).factorial : ℝ)) =
      ∏ x ∈ Finset.univ.erase a, ((u.count x).factorial : ℝ) := by
    apply Finset.prod_congr rfl
    intro x hx
    have hne : x ≠ a := Finset.ne_of_mem_erase hx
    rw [Multiset.count_cons_of_ne hne]
  rw [hca, hrest]
  ring
lemma count_eq_card_filter {g: P.Group} (z: P.Memory g) (v: P.Particle g) :
    z.count v = (Finset.univ.filter (fun i : Fin z.card => Erdos821.S2Core.memoryEntry z i = v)).card := by
  conv_lhs => rw [← memoryEntry_enumeration z]
  rw [Multiset.count_map]
  have hflt : ((Finset.univ : Finset (Fin z.card)).val.filter (fun i => v = Erdos821.S2Core.memoryEntry z i)) =
      (Finset.univ.filter (fun i : Fin z.card => Erdos821.S2Core.memoryEntry z i = v)).val := by
    rw [Finset.filter_val]
    apply Multiset.filter_congr
    intro i _
    exact eq_comm
  rw [hflt, Finset.card_def]
def retrievalFibre {M: ℕ} {g: P.Group} (z: P.Memory g)
    (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    Finset ({idx : Fin M // idx ∈ S} → Fin z.card) :=
  Finset.univ.filter (fun f =>
    Function.Injective f ∧ ∀ idx : {idx : Fin M // idx ∈ S}, Erdos821.S2Core.memoryEntry z (f idx) = w idx.val)
lemma retrievalFibre_empty_card {M: ℕ} {g: P.Group} (z: P.Memory g)
    (w : Fin M → P.Particle g) :
    (retrievalFibre z (∅ : Finset (Fin M)) w).card = 1 := by
  have heq : retrievalFibre z (∅ : Finset (Fin M)) w = Finset.univ := by
    ext f
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun idx _ _ => False.elim (Finset.notMem_empty idx.1 idx.2),
      fun idx => False.elim (Finset.notMem_empty idx.1 idx.2)⟩
  have hempty : Fintype.card {idx : Fin M // idx ∈ (∅ : Finset (Fin M))} = 0 := by simp
  rw [heq, Finset.card_univ, Fintype.card_fun, hempty, Nat.pow_zero]
lemma finset_filter_card_eq_map_count {M: ℕ} {α: Type*} [DecidableEq α]
    (S : Finset (Fin M)) (w : Fin M → α) (v : α) :
    (Finset.univ.filter (fun idx : {idx : Fin M // idx ∈ S} => w idx.val = v)).card =
      (S.val.map w).count v := by
  rw [Multiset.count_map]
  have h1 : ((S.val.filter (fun idx => v = w idx)).card) =
      (S.filter (fun idx => w idx = v)).card := by
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    apply Multiset.filter_congr
    intro idx _
    exact eq_comm
  rw [h1]
  apply Finset.card_bij (fun (idx : {idx : Fin M // idx ∈ S}) _ => idx.val)
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact ⟨idx.2, hidx⟩
  · intro i₁ _ i₂ _ h
    exact Subtype.ext h
  · intro idx hidx
    simp only [Finset.mem_filter] at hidx
    exact ⟨⟨idx, hidx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx.2⟩, rfl⟩
lemma retrievalFibre_insert_card {M: ℕ} {g: P.Group} (z: P.Memory g)
    (S : Finset (Fin M)) (a : Fin M) (ha : a ∉ S) (w : Fin M → P.Particle g) :
    (retrievalFibre z (insert a S) w).card =
      (retrievalFibre z S w).card * (z.count (w a) - (S.val.map w).count (w a)) := by
  classical
  let restrict (f : {idx : Fin M // idx ∈ insert a S} → Fin z.card) :
      {idx : Fin M // idx ∈ S} → Fin z.card :=
    fun idx => f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩
  let extFibre (f' : {idx : Fin M // idx ∈ S} → Fin z.card) :
      Finset ({idx : Fin M // idx ∈ insert a S} → Fin z.card) :=
    (retrievalFibre z (insert a S) w).filter (fun f => restrict f = f')
  have hrestrict_mem : ∀ f ∈ retrievalFibre z (insert a S) w,
      restrict f ∈ retrievalFibre z S w := by
    intro f hf
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    refine ⟨fun i₁ i₂ heq => ?_, fun idx => hf.2 ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩⟩
    have hinj := hf.1 heq
    exact Subtype.ext (Subtype.mk.inj hinj)
  have hbiUnion : retrievalFibre z (insert a S) w =
      (retrievalFibre z S w).biUnion extFibre := by
    ext f
    simp only [Finset.mem_biUnion, extFibre, Finset.mem_filter]
    constructor
    · intro hf
      exact ⟨restrict f, hrestrict_mem f hf, hf, rfl⟩
    · rintro ⟨_, _, hf, _⟩
      exact hf
  have hdisj : Set.PairwiseDisjoint (↑(retrievalFibre z S w)) extFibre := by
    intro f₁ _ f₂ _ hne
    apply Finset.disjoint_filter.mpr
    intro f _ h₁ h₂
    exact hne (h₁.symm.trans h₂)
  rw [hbiUnion, Finset.card_biUnion hdisj]
  let Z_a : Finset (Fin z.card) := Finset.univ.filter (fun j => Erdos821.S2Core.memoryEntry z j = w a)
  have hZa_card : Z_a.card = z.count (w a) := (count_eq_card_filter z (w a)).symm
  have hfibre_card : ∀ f' ∈ retrievalFibre z S w,
      (extFibre f').card = z.count (w a) - (S.val.map w).count (w a) := by
    intro f' hf'
    have hf'_prop : Function.Injective f' ∧
        ∀ idx : {idx : Fin M // idx ∈ S}, Erdos821.S2Core.memoryEntry z (f' idx) = w idx.val := by
      simpa only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] using hf'
    let I_f' : Finset (Fin z.card) := Finset.univ.image f'
    let avail : Finset (Fin z.card) := Z_a \ I_f'
    have hbij : (extFibre f').card = avail.card := by
      apply Finset.card_bij (fun f _ => f ⟨a, Finset.mem_insert_self a S⟩)
      · intro f hf
        simp only [extFibre, retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        obtain ⟨⟨hfinj, hfval⟩, hres⟩ := hf
        simp only [avail, Z_a, I_f', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, not_exists]
        refine ⟨hfval ⟨a, Finset.mem_insert_self a S⟩, fun idx hcon => ?_⟩
        have hres_idx : f ⟨idx.1, Finset.mem_insert_of_mem idx.2⟩ = f' idx :=
          congrFun hres idx
        rw [← hres_idx] at hcon
        have heq := hfinj hcon
        have hval_eq : idx.1 = a := Subtype.mk.inj heq
        exact ha (hval_eq ▸ idx.2)
      · intro f₁ hf₁ f₂ hf₂ heq_a
        simp only [extFibre, Finset.mem_filter] at hf₁ hf₂
        funext idx
        by_cases hia : idx.1 = a
        · have hidx_eq : idx = ⟨a, Finset.mem_insert_self a S⟩ := Subtype.ext hia
          rw [hidx_eq, heq_a]
        · have his : idx.1 ∈ S := Finset.mem_of_mem_insert_of_ne idx.2 hia
          have hidx_eq : idx = ⟨idx.1, Finset.mem_insert_of_mem his⟩ := Subtype.ext rfl
          rw [hidx_eq]
          have h1 : restrict f₁ ⟨idx.1, his⟩ = f' ⟨idx.1, his⟩ := congrFun hf₁.2 ⟨idx.1, his⟩
          have h2 : restrict f₂ ⟨idx.1, his⟩ = f' ⟨idx.1, his⟩ := congrFun hf₂.2 ⟨idx.1, his⟩
          exact h1.trans h2.symm
      · intro j₀ hj₀
        simp only [avail, Z_a, I_f', Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, not_exists] at hj₀
        let f : {idx : Fin M // idx ∈ insert a S} → Fin z.card :=
          fun idx => if h : idx.1 = a then j₀
            else f' ⟨idx.1, Finset.mem_of_mem_insert_of_ne idx.2 h⟩
        have hfa : f ⟨a, Finset.mem_insert_self a S⟩ = j₀ := dite_eq_left rfl
        have hres : restrict f = f' := by
          funext idx
          have hne : idx.1 ≠ a := fun h => ha (h ▸ idx.2)
          exact dite_eq_right hne
        have hfval : ∀ idx : {idx : Fin M // idx ∈ insert a S},
            Erdos821.S2Core.memoryEntry z (f idx) = w idx.val := by
          intro idx
          by_cases h : idx.1 = a
          · dsimp [f]
            rw [dite_eq_left h, hj₀.1, h]
          · dsimp [f]
            rw [dite_eq_right h]
            exact hf'_prop.2 ⟨idx.1, Finset.mem_of_mem_insert_of_ne idx.2 h⟩
        have hfinj : Function.Injective f := by
          intro i₁ i₂ heq
          dsimp [f] at heq
          by_cases h₁ : i₁.1 = a <;> by_cases h₂ : i₂.1 = a
          · exact Subtype.ext (h₁.trans h₂.symm)
          · rw [dite_eq_left h₁, dite_eq_right h₂] at heq
            exact False.elim (hj₀.2 _ heq.symm)
          · rw [dite_eq_right h₁, dite_eq_left h₂] at heq
            exact False.elim (hj₀.2 _ heq)
          · rw [dite_eq_right h₁, dite_eq_right h₂] at heq
            have hinj := hf'_prop.1 heq
            exact Subtype.ext (Subtype.mk.inj hinj)
        refine ⟨f, ?_, hfa⟩
        simp only [extFibre, retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hfinj, hfval⟩, hres⟩
    rw [hbij]
    have hinter_eq : I_f' ∩ Z_a =
        (Finset.univ.filter (fun idx : {idx : Fin M // idx ∈ S} => w idx.val = w a)).image f' := by
      ext j
      simp only [I_f', Z_a, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨idx, rfl⟩, hj⟩
        exact ⟨idx, (hf'_prop.2 idx).symm.trans hj, rfl⟩
      · rintro ⟨idx, hidx, rfl⟩
        exact ⟨⟨idx, rfl⟩, (hf'_prop.2 idx).trans hidx⟩
    have hinter_card : (I_f' ∩ Z_a).card = (S.val.map w).count (w a) := by
      rw [hinter_eq, Finset.card_image_of_injective _ hf'_prop.1]
      exact finset_filter_card_eq_map_count S w (w a)
    dsimp [avail]
    rw [Finset.card_sdiff, hinter_card, hZa_card]
  rw [Finset.sum_congr rfl hfibre_card, Finset.sum_const, smul_eq_mul]
lemma retrievalFibre_card_mul_multFact {M: ℕ} {g: P.Group}
    (u : P.Memory g) (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((retrievalFibre (u + S.val.map w) S w).card : ℝ) * multFact u =
      multFact (u + S.val.map w) := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    have hmap : (∅ : Finset (Fin M)).val.map w = 0 := rfl
    have hcard : (retrievalFibre (u + (∅ : Finset (Fin M)).val.map w) ∅ w).card = 1 :=
      retrievalFibre_empty_card _ w
    rw [hcard, hmap, add_zero, Nat.cast_one, one_mul]
  | @insert a S ha ih =>
    set z := u + (insert a S).val.map w
    have hcard := retrievalFibre_insert_card z S a ha w
    have hz_eq : z = (w a ::ₘ u) + S.val.map w := by
      change u + (insert a S).val.map w = (w a ::ₘ u) + S.val.map w
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, add_comm u _,
        Multiset.cons_add, add_comm (S.val.map w) u, ← Multiset.cons_add]
    have hcount : z.count (w a) - (S.val.map w).count (w a) = u.count (w a) + 1 := by
      rw [hz_eq, Multiset.count_add, Multiset.count_cons_self, Nat.add_sub_cancel]
    have hcard_z : (retrievalFibre z S w).card =
        (retrievalFibre ((w a ::ₘ u) + S.val.map w) S w).card :=
      congrArg (fun m => (retrievalFibre m S w).card) hz_eq
    rw [hcount, hcard_z] at hcard
    have hcast : ((retrievalFibre z (insert a S) w).card : ℝ) =
        ((retrievalFibre ((w a ::ₘ u) + S.val.map w) S w).card : ℝ) *
          ((u.count (w a) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [hcast, mul_assoc, ← multFact_cons (w a) u, ih (w a ::ₘ u), ← hz_eq]
lemma groupMemoryMass_add_map (F: FixedData) (n: ℕ) {M: ℕ} {g: P.Group}
    (u : P.Memory g) (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((u + S.val.map w).map (fun p => tiltedMu F P n g p.1)).prod =
      (u.map (fun p => tiltedMu F P n g p.1)).prod *
        ∏ idx ∈ S, tiltedMu F P n g (w idx).1 := by
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map]
  congr 1
lemma retrievalFibre_card_mul_groupMemoryMass (F: FixedData) (n: ℕ)
    {M : ℕ} {g : P.Group} (u : P.Memory g)
    (S : Finset (Fin M)) (w : Fin M → P.Particle g) :
    ((retrievalFibre (u + S.val.map w) S w).card : ℝ) *
      P.groupMemoryMass F n g (u + S.val.map w) =
    P.groupMemoryMass F n g u *
      ∏ idx ∈ S, tiltedMu F P n g (w idx).1 := by
  set z := u + S.val.map w
  rw [groupMemoryMass_eq_div_multFact, groupMemoryMass_eq_div_multFact]
  have hprod := groupMemoryMass_add_map F n u S w
  have hfact := retrievalFibre_card_mul_multFact u S w
  have hfu : multFact u ≠ 0 := ne_of_gt (multFact_pos u)
  have hfz : multFact z ≠ 0 := ne_of_gt (multFact_pos z)
  change ((retrievalFibre z S w).card : ℝ) *
      ((z.map (fun p => tiltedMu F P n g p.1)).prod / multFact z) =
    ((u.map (fun p => tiltedMu F P n g p.1)).prod / multFact u) *
      ∏ idx ∈ S, tiltedMu F P n g (w idx).1
  rw [hprod, mul_div_assoc', div_mul_eq_mul_div, div_eq_div_iff hfz hfu]
  calc ((retrievalFibre z S w).card : ℝ) *
        ((u.map (fun p => tiltedMu F P n g p.1)).prod *
          ∏ idx ∈ S, tiltedMu F P n g (w idx).1) * multFact u
      = (((retrievalFibre z S w).card : ℝ) * multFact u) *
          ((u.map (fun p => tiltedMu F P n g p.1)).prod *
            ∏ idx ∈ S, tiltedMu F P n g (w idx).1) := by ring
    _ = (u.map (fun p => tiltedMu F P n g p.1)).prod *
          (∏ idx ∈ S, tiltedMu F P n g (w idx).1) * multFact z := by
        rw [hfact]
        ring
lemma storedMemory_eq_val_map {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g)
    (B : Finset (Fin M)) :
    Erdos821.S2Core.storedMemory a B = B.val.map (fun i => (⟨a i, 0⟩ : P.Particle g)) := by
  unfold Erdos821.S2Core.storedMemory
  rw [← Multiset.map_coe, Finset.coe_toList]
lemma translateMemory_storedMemory (delta: ℤ) {M: ℕ} {g: P.Group}
    (a : Fin M → P.Prime g) (B : Finset (Fin M)) :
    Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.storedMemory a B) =
      B.val.map (fun i => (⟨a i, (delta : ZMod (a i).val)⟩ : P.Particle g)) := by
  rw [storedMemory_eq_val_map]
  unfold Erdos821.S2Core.translateMemory
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i _
  dsimp [Erdos821.S2Core.translateParticle]
  rw [zero_add]
lemma subtype_univ_map_eq {M: ℕ} {α: Type*} (S: Finset (Fin M)) (w: Fin M → α) :
    (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map (fun idx => w idx.val) =
      S.val.map w := by
  have h := congrArg (fun t : Finset (Fin M) => t.val.map w) (Finset.attach_map_val (s := S))
  simpa [Finset.map_val, Multiset.map_map] using h
lemma sdiff_val_add_val {α: Type*} [Fintype α] [DecidableEq α] (B: Finset α) :
    (Finset.univ \ B).val + B.val = (Finset.univ : Finset α).val := by
  ext x
  rw [Multiset.count_add,
    Multiset.count_eq_one_of_mem (Finset.univ : Finset α).nodup (Finset.mem_univ x)]
  by_cases hx : x ∈ B
  · have hnot : x ∉ Finset.univ \ B := by simp [hx]
    rw [Multiset.count_eq_zero.mpr hnot, Multiset.count_eq_one_of_mem B.nodup hx]
  · have hmem : x ∈ Finset.univ \ B := by simp [hx]
    rw [Multiset.count_eq_one_of_mem (Finset.univ \ B).nodup hmem,
      Multiset.count_eq_zero.mpr hx]
lemma deleteMemoryIndices_add_selected {M: ℕ} {g: P.Group} (z: P.Memory g)
    (S : Finset (Fin M)) (f : {idx : Fin M // idx ∈ S} → Fin z.card)
    (hf : Function.Injective f) :
    Erdos821.S2Core.deleteMemoryIndices z (Finset.univ.image f) +
      (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map
        (fun idx => Erdos821.S2Core.memoryEntry z (f idx)) = z := by
  rw [deleteMemoryIndices_eq_map]
  have himg : (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map f =
      (Finset.univ.image f).val := by
    symm
    exact Finset.image_val_of_injOn hf.injOn
  have hmap : (Finset.univ : Finset {idx : Fin M // idx ∈ S}).val.map
      (fun idx => Erdos821.S2Core.memoryEntry z (f idx)) =
      (Finset.univ.image f).val.map (Erdos821.S2Core.memoryEntry z) := by
    rw [← himg, Multiset.map_map]
    rfl
  rw [hmap, ← Multiset.map_add, sdiff_val_add_val, memoryEntry_enumeration]
lemma valid_bigGroup_decomp (delta: ℤ) (g: P.BigGroup)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (s_g t_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin s_g.card)
    (hinj : Function.Injective f_g)
    (hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      (Erdos821.S2Core.memoryEntry s_g (f_g idx)).1 = b_g idx.val ∧
      (Erdos821.S2Core.memoryEntry s_g (f_g idx)).2 + (delta : ZMod (Erdos821.S2Core.memoryEntry s_g (f_g idx)).1.val) = 0)
    (ht_eq : t_g = Erdos821.S2Core.translateMemory delta
      (Erdos821.S2Core.deleteMemoryIndices s_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g)) :
    let u_g := Erdos821.S2Core.deleteMemoryIndices s_g (Finset.univ.image f_g)
    let w_A : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨b_g idx, -(delta : ZMod (b_g idx).val)⟩
    let w_B : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨a_g idx, (delta : ZMod (a_g idx).val)⟩
    f_g ∈ retrievalFibre s_g A_g w_A ∧
    s_g = u_g + A_g.val.map w_A ∧
    t_g = Erdos821.S2Core.translateMemory delta u_g + B_g.val.map w_B ∧
    u_g = Erdos821.S2Core.translateMemory (-delta) t_g - Erdos821.S2Core.storedMemory a_g B_g ∧
    s_g = (Erdos821.S2Core.translateMemory (-delta) t_g - Erdos821.S2Core.storedMemory a_g B_g) + A_g.val.map w_A := by
  intro u_g w_A w_B
  have hentry : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      Erdos821.S2Core.memoryEntry s_g (f_g idx) = w_A idx.val := by
    intro idx
    rcases hret idx with ⟨h1, h2⟩
    rcases hp : Erdos821.S2Core.memoryEntry s_g (f_g idx) with ⟨p, r⟩
    rw [hp] at h1 h2
    dsimp only [] at h1 h2
    subst h1
    have hr : r = -(delta : ZMod (b_g idx.val).val) := eq_neg_of_add_eq_zero_left h2
    subst hr
    rfl
  have hf_mem : f_g ∈ retrievalFibre s_g A_g w_A := by
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hinj, hentry⟩
  have hs_eq : s_g = u_g + A_g.val.map w_A := by
    have hdel := deleteMemoryIndices_add_selected s_g A_g f_g hinj
    have hmap : (Finset.univ : Finset {idx : Fin (J + F.ell) // idx ∈ A_g}).val.map
        (fun idx => Erdos821.S2Core.memoryEntry s_g (f_g idx)) = A_g.val.map w_A := by
      rw [Multiset.map_congr rfl (fun idx _ => hentry idx)]
      exact subtype_univ_map_eq A_g w_A
    rw [hmap] at hdel
    exact hdel.symm
  have ht_decomp : t_g = Erdos821.S2Core.translateMemory delta u_g + B_g.val.map w_B := by
    rw [ht_eq, translateMemory_add, translateMemory_storedMemory]
  have hu_eq : u_g = Erdos821.S2Core.translateMemory (-delta) t_g - Erdos821.S2Core.storedMemory a_g B_g := by
    have h1 := congrArg (Erdos821.S2Core.translateMemory (-delta)) ht_eq
    rw [translateMemory_neg_cancel] at h1
    rw [h1, Multiset.add_sub_cancel_right]
  refine ⟨hf_mem, hs_eq, ht_decomp, hu_eq, ?_⟩
  rw [← hu_eq, hs_eq]
lemma active_fresh_prod_swap (F: FixedData) (n: ℕ)
    (ν : Pattern P J F.ell m) (g : P.BigGroup)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    (hsh : ∀ idx : Fin (J + F.ell), ν.shared g.val idx → a_g idx = b_g idx) :
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      (∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx)) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) =
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      (∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx)) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
  have hcombine : ∀ (c_g : Fin (J + F.ell) → P.Prime g.val) (S_g : Finset (Fin (J + F.ell))),
      (∀ idx ∈ S_g, ¬ ν.shared g.val idx) →
      (∏ idx ∈ S_g, tiltedMu F P n g.val (c_g idx)) *
        (∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ S_g then 1 else tiltedMu F P n g.val (c_g idx)) =
      ∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx then 1 else tiltedMu F P n g.val (c_g idx) := by
    intro c_g S_g hS
    have hprod_S : (∏ idx ∈ S_g, tiltedMu F P n g.val (c_g idx)) =
        ∏ idx : Fin (J + F.ell), if idx ∈ S_g then tiltedMu F P n g.val (c_g idx) else 1 := by
      rw [← Finset.prod_filter, Finset.filter_univ_mem]
    rw [hprod_S, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro idx _
    by_cases hm : idx ∈ S_g
    · have hnsh : ¬ ν.shared g.val idx := hS idx hm
      simp [hm, hnsh]
    · by_cases hsh_idx : ν.shared g.val idx <;> simp [hm, hsh_idx]
  rw [mul_assoc, hcombine b_g A_g hA, mul_assoc, hcombine a_g B_g hB,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro idx _
  by_cases hsh_idx : ν.shared g.val idx
  · simp [hsh_idx, hsh idx hsh_idx]
  · simp [hsh_idx, mul_comm]
def colRevConst (F: FixedData) (m: ℕ): ℝ :=
  max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * max 1 ((F.vMax) ^ (F.ell + m))
lemma colRevConst_ge_one (F: FixedData) (m: ℕ): 1 ≤ colRevConst F m := by
  unfold colRevConst
  have h1 : 1 ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) := le_max_left _ _
  have h2 : 1 ≤ max 1 ((F.vMax) ^ (F.ell + m)) := le_max_left _ _
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * max 1 ((F.vMax) ^ (F.ell + m)) :=
      mul_le_mul h1 h2 zero_le_one (le_trans zero_le_one h1)
lemma colRevConst_pos (F: FixedData) (m: ℕ): 0 < colRevConst F m :=
  lt_of_lt_of_le zero_lt_one (colRevConst_ge_one F m)
lemma groupMemoryMass_nonneg (F: FixedData) (n: ℕ) {g: P.Group}
    (htilted : ∀ p : P.Prime g, 0 ≤ tiltedMu F P n g p) (z : P.Memory g) :
    0 ≤ P.groupMemoryMass F n g z := by
  rw [groupMemoryMass_eq_div_multFact]
  apply div_nonneg _ (multFact_pos z).le
  refine Multiset.prod_nonneg ?_
  intro r hr
  rcases Multiset.mem_map.mp hr with ⟨p, _, rfl⟩
  exact htilted p.1
lemma V_zpow_swap_le (ν: Pattern P J F.ell m) (g: P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val) (hVhi : P.V g.val ≤ F.vMax)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx) :
    (P.V g.val) ^ (-(A_g.card : ℤ)) ≤
      colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)) := by
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hB_card : B_g.card ≤ F.ell + m := prom_card_le ν g B_g hB
  have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
  have hA_le : (P.V g.val) ^ (-(A_g.card : ℤ)) ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) := by
    calc (P.V g.val) ^ (-(A_g.card : ℤ))
        ≤ ((P.V g.val)⁻¹) ^ A_g.card := by rw [zpow_neg, zpow_natCast, inv_pow]
      _ ≤ (F.vMin⁻¹) ^ A_g.card :=
          pow_le_pow_left₀ (inv_nonneg.mpr hVpos.le) (inv_anti₀ F.vMin_pos hVlo) _
      _ ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) := by
          rcases le_or_gt (F.vMin⁻¹) 1 with hle1 | hgt1
          · exact le_trans (pow_le_one₀ (inv_nonneg.mpr F.vMin_pos.le) hle1) (le_max_left _ _)
          · exact le_trans (pow_le_pow_right₀ hgt1.le hA_card) (le_max_right _ _)
  have hB_le : (P.V g.val) ^ (B_g.card : ℤ) ≤ max 1 ((F.vMax) ^ (F.ell + m)) := by
    rw [zpow_natCast]
    calc (P.V g.val) ^ B_g.card
        ≤ (F.vMax) ^ B_g.card := pow_le_pow_left₀ hVpos.le hVhi _
      _ ≤ max 1 ((F.vMax) ^ (F.ell + m)) := by
          rcases le_or_gt F.vMax 1 with hle1 | hgt1
          · exact le_trans (pow_le_one₀ (le_trans hVpos.le hVhi) hle1) (le_max_left _ _)
          · exact le_trans (pow_le_pow_right₀ hgt1.le hB_card) (le_max_right _ _)
  have hB_pos : 0 < (P.V g.val) ^ (-(B_g.card : ℤ)) := zpow_pos hVpos _
  have hB_cancel : (P.V g.val) ^ (B_g.card : ℤ) * (P.V g.val) ^ (-(B_g.card : ℤ)) = 1 := by
    rw [← zpow_add₀ (ne_of_gt hVpos), add_neg_cancel, zpow_zero]
  calc (P.V g.val) ^ (-(A_g.card : ℤ))
      = (P.V g.val) ^ (-(A_g.card : ℤ)) *
          ((P.V g.val) ^ (B_g.card : ℤ) * (P.V g.val) ^ (-(B_g.card : ℤ))) := by
        rw [hB_cancel, mul_one]
    _ = ((P.V g.val) ^ (-(A_g.card : ℤ)) * (P.V g.val) ^ (B_g.card : ℤ)) *
          (P.V g.val) ^ (-(B_g.card : ℤ)) := by ring
    _ ≤ colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)) := by
        apply mul_le_mul_of_nonneg_right _ hB_pos.le
        unfold colRevConst
        exact mul_le_mul hA_le hB_le (zpow_nonneg hVpos.le _)
          (le_trans zero_le_one (le_max_left _ _))
lemma col_bigGroup_reversal_le (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val) (hVhi : P.V g.val ≤ F.vMax)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (a_g b_g : Fin (J + F.ell) → P.Prime g.val)
    (s_g t_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f₀ : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin s_g.card)
    (hB : ∀ idx ∈ B_g, ¬ ν.shared g.val idx)
    (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    (hsh : ∀ idx : Fin (J + F.ell), ν.shared g.val idx → a_g idx = b_g idx)
    (hinj : Function.Injective f₀)
    (hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
      (Erdos821.S2Core.memoryEntry s_g (f₀ idx)).1 = b_g idx.val ∧
      (Erdos821.S2Core.memoryEntry s_g (f₀ idx)).2 + (delta : ZMod (Erdos821.S2Core.memoryEntry s_g (f₀ idx)).1.val) = 0)
    (ht_eq : t_g = Erdos821.S2Core.translateMemory delta
      (Erdos821.S2Core.deleteMemoryIndices s_g (Finset.univ.image f₀) + Erdos821.S2Core.storedMemory a_g B_g)) :
    let w_A : Fin (J + F.ell) → P.Particle g.val :=
      fun idx => ⟨b_g idx, -(delta : ZMod (b_g idx).val)⟩
    ((retrievalFibre s_g A_g w_A).card : ℝ) *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      P.groupMemoryMass F n g.val s_g *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
      (P.V g.val) ^ (-(A_g.card : ℤ)) *
      r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) ≤
    colRevConst F m *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g *
      ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
        if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
          bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
        else 0 := by
  intro w_A
  set u_g := Erdos821.S2Core.deleteMemoryIndices s_g (Finset.univ.image f₀)
  let w_B : Fin (J + F.ell) → P.Particle g.val :=
    fun idx => ⟨a_g idx, (delta : ZMod (a_g idx).val)⟩
  obtain ⟨_, hs_eq, ht_decomp, _, _⟩ :=
    valid_bigGroup_decomp delta g a_g b_g s_g t_g B_g A_g f₀ hinj hret ht_eq
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hrev_s : ((retrievalFibre s_g A_g w_A).card : ℝ) * P.groupMemoryMass F n g.val s_g =
      P.groupMemoryMass F n g.val u_g * ∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx) := by
    have h := retrievalFibre_card_mul_groupMemoryMass F n u_g A_g w_A
    have h1 : (retrievalFibre s_g A_g w_A).card =
        (retrievalFibre (u_g + A_g.val.map w_A) A_g w_A).card :=
      congrArg (fun m => (retrievalFibre m A_g w_A).card) hs_eq
    rw [h1]
    conv_lhs => rw [hs_eq]
    exact h
  have hrev_t : ((retrievalFibre t_g B_g w_B).card : ℝ) * P.groupMemoryMass F n g.val t_g =
      P.groupMemoryMass F n g.val u_g * ∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx) := by
    have h := retrievalFibre_card_mul_groupMemoryMass F n (Erdos821.S2Core.translateMemory delta u_g) B_g w_B
    have h1 : (retrievalFibre t_g B_g w_B).card =
        (retrievalFibre (Erdos821.S2Core.translateMemory delta u_g + B_g.val.map w_B) B_g w_B).card :=
      congrArg (fun m => (retrievalFibre m B_g w_B).card) ht_decomp
    rw [h1]
    conv_lhs => rw [ht_decomp]
    rw [h, groupMemoryMass_translateMemory]
  have hswap := active_fresh_prod_swap F n ν g a_g b_g B_g A_g hB hA hsh
  have hmass_eq : ((retrievalFibre s_g A_g w_A).card : ℝ) *
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
      P.groupMemoryMass F n g.val s_g *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) =
      (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g *
      ((retrievalFibre t_g B_g w_B).card : ℝ) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
    calc ((retrievalFibre s_g A_g w_A).card : ℝ) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
          P.groupMemoryMass F n g.val s_g *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
        = (((retrievalFibre s_g A_g w_A).card : ℝ) * P.groupMemoryMass F n g.val s_g) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) := by ring
      _ = P.groupMemoryMass F n g.val u_g *
          ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
            (∏ idx ∈ A_g, tiltedMu F P n g.val (b_g idx)) *
            (∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))) := by
        rw [hrev_s]
        ring
      _ = (P.groupMemoryMass F n g.val u_g * ∏ idx ∈ B_g, tiltedMu F P n g.val (a_g idx)) *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
        rw [hswap]
        ring
      _ = (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          ((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) := by
        rw [← hrev_t]
        ring
  have hV_swap := V_zpow_swap_le ν g hVlo hVhi B_g A_g hB hA
  have hfibre_term : ∀ f'_g ∈ retrievalFibre t_g B_g w_B,
      bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g ∧
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      (P.V g.val) ^ (-(B_g.card : ℤ)) *
      r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) =
      bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g := by
    intro f'_g hf'_g
    simp only [retrievalFibre, Finset.mem_filter, Finset.mem_univ, true_and] at hf'_g
    obtain ⟨hf'_inj, hf'_val⟩ := hf'_g
    have hval : bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g := by
      refine ⟨hA, hB, fun j hj => hsh (ν.slot j) ⟨j, rfl, hj⟩, fun idx => ?_⟩
      have he := hf'_val idx
      rw [he]
      dsimp [w_B]
      refine ⟨rfl, ?_⟩
      push_cast
      exact add_neg_cancel _
    have hdel_t : Erdos821.S2Core.deleteMemoryIndices t_g (Finset.univ.image f'_g) =
        Erdos821.S2Core.translateMemory delta u_g := by
      have h1 := deleteMemoryIndices_add_selected t_g B_g f'_g hf'_inj
      have hmap : (Finset.univ : Finset {idx : Fin (J + F.ell) // idx ∈ B_g}).val.map
          (fun idx => Erdos821.S2Core.memoryEntry t_g (f'_g idx)) = B_g.val.map w_B := by
        rw [Multiset.map_congr rfl (fun idx _ => hf'_val idx)]
        exact subtype_univ_map_eq B_g w_B
      rw [hmap] at h1
      exact add_right_cancel (h1.trans ht_decomp)
    have hmem_s : Erdos821.S2Core.translateMemory (-delta)
        (Erdos821.S2Core.deleteMemoryIndices t_g (Finset.univ.image f'_g) + Erdos821.S2Core.storedMemory b_g A_g) = s_g := by
      rw [hdel_t, translateMemory_add, translateMemory_neg_cancel,
        translateMemory_storedMemory]
      simp only [Int.cast_neg]
      exact hs_eq.symm
    refine ⟨hval, ?_⟩
    unfold bigGroupWeight
    rw [hmem_s]
  have hfibre_sum_le : ((retrievalFibre t_g B_g w_B).card : ℝ) *
      ((∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      (P.V g.val) ^ (-(B_g.card : ℤ)) *
      r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card)) ≤
      ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
        if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
          bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
        else 0 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    have hsub_eq : (∑ f'_g ∈ retrievalFibre t_g B_g w_B,
        ((∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
        (P.V g.val) ^ (-(B_g.card : ℤ)) *
        r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
        (r.v ^ A_g.card / r.v ^ B_g.card))) =
        ∑ f'_g ∈ retrievalFibre t_g B_g w_B,
          if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
            bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
          else 0 := by
      apply Finset.sum_congr rfl
      intro f'_g hf'_g
      obtain ⟨hval, hwt⟩ := hfibre_term f'_g hf'_g
      rw [ite_eq_left hval, hwt]
    rw [hsub_eq]
    apply Finset.sum_le_univ_sum_of_nonneg
    intro f'_g
    split_ifs
    · exact bigGroupWeight_nonneg F r n ν (-delta) g hVpos htilted_nn _ _ _ _ _ _
    · exact le_refl 0
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  have hP_t_nn : 0 ≤ (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
      P.groupMemoryMass F n g.val t_g :=
    mul_nonneg (Finset.prod_nonneg (fun idx _ => htilted_nn _))
      (groupMemoryMass_nonneg F n htilted_nn t_g)
  have hrest_nn : 0 ≤ ((retrievalFibre t_g B_g w_B).card : ℝ) *
      (∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
      r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
      (r.v ^ A_g.card / r.v ^ B_g.card) := by
    apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (Nat.cast_nonneg _)
        apply Finset.prod_nonneg (fun idx _ => ?_)
        split_ifs
        · exact zero_le_one
        · exact htilted_nn _
      · exact pow_nonneg r.rho_pos.le _
    · exact div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
  calc ((retrievalFibre s_g A_g w_A).card : ℝ) *
        (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (a_g idx)) *
        P.groupMemoryMass F n g.val s_g *
        (∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
        (P.V g.val) ^ (-(A_g.card : ℤ)) *
        r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
        (r.v ^ A_g.card / r.v ^ B_g.card)
      = ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g) *
        ((((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
          r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
          (r.v ^ A_g.card / r.v ^ B_g.card)) *
          (P.V g.val) ^ (-(A_g.card : ℤ))) := by
        rw [hmass_eq]
        ring
    _ ≤ ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g) *
        ((((retrievalFibre t_g B_g w_B).card : ℝ) *
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
          r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
          (r.v ^ A_g.card / r.v ^ B_g.card)) *
          (colRevConst F m * (P.V g.val) ^ (-(B_g.card : ℤ)))) := by
        apply mul_le_mul_of_nonneg_left _ hP_t_nn
        exact mul_le_mul_of_nonneg_left hV_swap hrest_nn
    _ = colRevConst F m *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          (((retrievalFibre t_g B_g w_B).card : ℝ) *
            ((∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ B_g then 1 else tiltedMu F P n g.val (a_g idx)) *
            (P.V g.val) ^ (-(B_g.card : ℤ)) *
            r.rho ^ (Erdos821.S2Core.zeroMemoryIndices s_g).card *
            (r.v ^ A_g.card / r.v ^ B_g.card))) := by ring
    _ ≤ colRevConst F m *
          (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
          P.groupMemoryMass F n g.val t_g *
          ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ B_g} → Fin t_g.card,
            if bigGroupValid ν (-delta) g b_g t_g A_g B_g f'_g a_g then
              bigGroupWeight F r n ν (-delta) g b_g t_g A_g B_g f'_g a_g
            else 0 := by
        apply mul_le_mul_of_nonneg_left hfibre_sum_le
        have h1 : colRevConst F m *
            (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
            P.groupMemoryMass F n g.val t_g =
            colRevConst F m *
            ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (b_g idx)) *
              P.groupMemoryMass F n g.val t_g) := by ring
        rw [h1]
        exact mul_nonneg (colRevConst_pos F m).le hP_t_nn
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma card_le_of_valid (s t b c: ℕ) (M: ℕ) (hb: b ≤ M)
    (h : t = s - b + c) : s ≤ t + M := by
  omega
lemma source_card_bound (A: Model F P J m) {n: ℕ} (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s)
    (h : Erdos821.S2Core.edgeChoiceValid A .all i s t c) (g : P.BigGroup) :
    (s.2.2 g).card ≤ (t.2.2 g).card + (J + F.ell) := by
  have h2 : Erdos821.S2Core.rawEdgeValid A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) c.2.2.2.1
      (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [Erdos821.S2Core.edgeChoiceValid] using h.1
  have hcard := rawEdgeValid_memory_card A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i)
    c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 h2 g
  have ht : ((Erdos821.S2Core.permuteActive c.2.1 t).2.2 g).card = (t.2.2 g).card := rfl
  have hs : ((Erdos821.S2Core.permuteActive c.1 s).2.2 g).card = (s.2.2 g).card := rfl
  rw [ht, hs] at hcard
  have hb : (c.2.2.2.2.2.1 g).card ≤ J + F.ell := by
    calc (c.2.2.2.2.2.1 g).card ≤ Fintype.card (Fin (J + F.ell)) := Finset.card_le_univ _
      _ = J + F.ell := Fintype.card_fin _
  have hc : (c.2.2.2.2.1 g).card ≤ J + F.ell := by
    calc (c.2.2.2.2.1 g).card ≤ Fintype.card (Fin (J + F.ell)) := Finset.card_le_univ _
      _ = J + F.ell := Fintype.card_fin _
  exact card_le_of_valid _ _ _ _ _ hb hcard
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma col_valid_set_finite (A: Model F P J m) {n: ℕ} (i: Fin n)
    (t : P.MemoryState (J + F.ell)) :
    Set.Finite {s : P.MemoryState (J + F.ell) | ∃ c : Erdos821.S2Core.EdgeChoice A s, Erdos821.S2Core.edgeChoiceValid A .all i s t c} := by
  classical
  let bound : (g : P.BigGroup) → ℕ := fun g => (t.2.2 g).card + (J + F.ell)
  have hmem_fin : ∀ g : P.BigGroup, Set.Finite {z : P.Memory (g : P.Group) | z.card ≤ bound g} := by
    intro g
    exact finite_multiset_bounded (P.Particle (g : P.Group)) (bound g)
  have hpi : Set.Finite (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g})) :=
    Set.Finite.pi (fun g => hmem_fin g)
  have hsmall : Set.Finite (Set.univ : Set P.SmallResidues) := Set.finite_univ
  have hlabels : Set.Finite (Set.univ : Set (P.Labels (J + F.ell))) := Set.finite_univ
  have hprod_labels : Set.Finite ((Set.univ : Set (P.Labels (J + F.ell))) ×ˢ (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g}))) :=
    hlabels.prod hpi
  have hprod : Set.Finite ((Set.univ : Set P.SmallResidues) ×ˢ ((Set.univ : Set (P.Labels (J + F.ell))) ×ˢ (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g})))) :=
    hsmall.prod hprod_labels
  have hsub : {s : P.MemoryState (J + F.ell) | ∃ c : Erdos821.S2Core.EdgeChoice A s, Erdos821.S2Core.edgeChoiceValid A .all i s t c} ⊆
      (Set.univ : Set P.SmallResidues) ×ˢ ((Set.univ : Set (P.Labels (J + F.ell))) ×ˢ (Set.univ.pi (fun g : P.BigGroup => {z : P.Memory (g : P.Group) | z.card ≤ bound g}))) := by
    intro s hs
    obtain ⟨c, hc⟩ := hs
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_pi, Set.mem_ofPred_eq, true_and] at ⊢
    intro g _
    have hb := source_card_bound A i s t c hc g
    simp only [bound] at hb ⊢
    exact hb
  exact hprod.subset hsub
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma col_kernel_support_subset (A: Model F P J m) {n: ℕ} (rho theta: ℝ) (i: Fin n)
    (t : P.MemoryState (J + F.ell)) :
    {s | Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} ⊆
      {s | ∃ c : Erdos821.S2Core.EdgeChoice A s, Erdos821.S2Core.edgeChoiceValid A .all i s t c} := by
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs ⊢
  rw [absKernel_eq] at hs
  have hfac := edgeSymmetryFactor_ne_zero P (J + F.ell)
  have hsum : (∑ c : Erdos821.S2Core.EdgeChoice A s, if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 := by
    intro h0
    apply hs
    rw [h0, mul_zero]
  by_contra hnone
  push Not at hnone
  have hall : ∀ c : Erdos821.S2Core.EdgeChoice A s, (if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    intro c
    have hn := hnone c
    simp [hn]
  have hsum0 : (∑ c : Erdos821.S2Core.EdgeChoice A s, if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    simp [hall]
  exact hsum hsum0
lemma col_kernel_set_finite (A: Model F P J m) {n: ℕ} (rho theta: ℝ) (i: Fin n)
    (t : P.MemoryState (J + F.ell)) :
    Set.Finite {s | Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := by
  exact (col_valid_set_finite A i t).subset (col_kernel_support_subset A rho theta i t)
lemma col_summable (F: FixedData) (r: MemoryParameters F)
    (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (t : P.MemoryState (J + F.ell)) :
    Summable (fun s => P.memoryMass F J n s * ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) := by
  classical
  have hfin := col_kernel_set_finite A r.rho theta i t
  have hsup : Function.support (fun s => P.memoryMass F J n s * ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) ⊆
      {s | Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t ≠ 0} := by
    intro s hs
    simp only [Function.support, Set.mem_ofPred_eq] at hs ⊢
    intro h0
    apply hs
    rw [h0]
    simp
  have hfin2 : Function.HasFiniteSupport (fun s => P.memoryMass F J n s * ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) :=
    hfin.subset hsup
  exact summable_of_hasFiniteSupport hfin2
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma smallPhysical_permuteActive_iff {M: ℕ} (π: P.Permutations M)
    (y : P.SmallResidues) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  unfold PrimeGroups.smallPhysical PrimeGroups.act
  refine forall_congr' (fun g => and_congr ?_ ?_)
  · constructor
    · intro h i j hij
      have h' : (π g.val).symm i = (π g.val).symm j := by
        apply h
        dsimp
        rw [(π g.val).apply_symm_apply, (π g.val).apply_symm_apply]
        exact hij
      exact (π g.val).symm.injective h'
    · intro h i j hij
      exact (π g.val).injective (h hij)
  · constructor
    · intro h i
      have h' := h ((π g.val).symm i)
      rwa [(π g.val).apply_symm_apply] at h'
    · intro h i
      exact h (π g.val i)
def smallBaseMass (F: FixedData) (P: PrimeGroups) (J: ℕ): ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    (∏ g : P.SmallGroup, (P.V g.val) ^ (-(J + F.ell : ℕ) : ℤ))
lemma smallBaseMass_nonneg (F: FixedData) (P: PrimeGroups) (J: ℕ)
    (hV : ∀ g : P.Group, 0 < P.V g) :
    0 ≤ smallBaseMass F P J := by
  unfold smallBaseMass
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
lemma memoryMass_eq_of_smallPhysical (F: FixedData) (J n: ℕ)
    (π : P.Permutations (J + F.ell)) (z : P.MemoryState (J + F.ell))
    (hphys : P.smallPhysical z.1 (P.act π z.2.1)) :
    P.memoryMass F J n z =
      smallBaseMass F P J *
        ∏ g : P.BigGroup,
          ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val ((P.act π z.2.1) g.val idx)) *
            P.groupMemoryMass F n g.val (z.2.2 g)) := by
  have hphys0 : P.smallPhysical z.1 z.2.1 :=
    (smallPhysical_permuteActive_iff π z.1 z.2.1).mp hphys
  unfold PrimeGroups.memoryMass smallBaseMass
  rw [ite_eq_left hphys0, Finset.prod_mul_distrib, ← mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro g _
  symm
  exact Equiv.prod_comp (π g.val) (fun idx => tiltedMu F P n g.val (z.2.1 g.val idx))
lemma memoryMass_nonneg (F: FixedData) (J n: ℕ)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (z : P.MemoryState (J + F.ell)) :
    0 ≤ P.memoryMass F J n z := by
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
      · exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => htilted g _))
    · exact Finset.prod_nonneg (fun g _ => groupMemoryMass_nonneg F n (htilted g) (z.2.2 g))
  · exact le_refl 0
lemma edgeDelta_eq_of_compatible (A: Model F P J m) (ν: Pattern P J F.ell m)
    (forward : Bool) (a b : P.Labels (J + F.ell)) (u : P.Aux J)
    (hcomp : ν.compatible a b) :
    Erdos821.S2Core.edgeDelta A ν forward a u = Erdos821.S2Core.edgeDelta A ν forward b u := by
  have hD : ν.D a u = ν.D b u := by
    unfold Pattern.D
    apply Finset.prod_congr rfl
    intro g _
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ ν.changed g
    · simp [hi]
    · have hsh : ν.shared g (ν.slot i) := ⟨i, rfl, hi⟩
      rw [ite_eq_right hi, ite_eq_right hi, hcomp g (ν.slot i) hsh]
  unfold Erdos821.S2Core.edgeDelta
  rw [hD]
lemma translateSmallResidues_neg_cancel (d: ℤ) (y: P.SmallResidues) :
    Erdos821.S2Core.translateSmallResidues (-d) (Erdos821.S2Core.translateSmallResidues d y) = y := by
  funext g p
  unfold Erdos821.S2Core.translateSmallResidues
  push_cast
  exact add_neg_cancel_right (y g p) (d : ZMod p.val)
lemma edgeChoiceCoefficient_indep_f (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell))
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (f₁ f₂ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card) :
    Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₁⟩)) =
      Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₂⟩)) := rfl
def colBigMapSum (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B'_g A'_g : Finset (Fin (J + F.ell)))
    (a_g : Fin (J + F.ell) → P.Prime g.val) : ℝ :=
  ∑ f'_g : {idx : Fin (J + F.ell) // idx ∈ A'_g} → Fin (tt.2.2 g).card,
    if bigGroupValid ν delta' g (tt.2.1 g.val) (tt.2.2 g) B'_g A'_g f'_g a_g then
      bigGroupWeight F r n ν delta' g (tt.2.1 g.val) (tt.2.2 g) B'_g A'_g f'_g a_g
    else 0
lemma colBigMapSum_nonneg (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (hV : 0 < P.V g.val)
    (htilted : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (B'_g A'_g : Finset (Fin (J + F.ell)))
    (a_g : Fin (J + F.ell) → P.Prime g.val) :
    0 ≤ colBigMapSum F r n ν delta' tt g B'_g A'_g a_g := by
  unfold colBigMapSum
  apply Finset.sum_nonneg
  intro f'_g _
  split_ifs
  · exact bigGroupWeight_nonneg F r n ν delta' g hV htilted _ _ _ _ _ _
  · exact le_refl 0
def colLabelTerm (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (B' A' : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) : ℝ :=
  (∏ g : P.BigGroup, colBigMapSum F r n ν delta' tt g (B' g) (A' g) (a g.val)) *
  (∏ g : P.SmallGroup,
    if a g.val ∈ smallPrefixFibre J F.ell
        (Erdos821.S2Core.translateSmallResidues delta' tt.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta' tt.1 g)
    else 0)
lemma colLabelTerm_nonneg (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell))
    (B' A' : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (a : P.Labels (J + F.ell)) :
    0 ≤ colLabelTerm F r n ν delta' tt B' A' a := by
  unfold colLabelTerm
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun g _ =>
      colBigMapSum_nonneg F r n ν delta' tt g (hV g.val) (htilted g) (B' g) (A' g) (a g.val))
  · apply Finset.prod_nonneg (fun g _ => ?_)
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hV g.val) _
    · exact le_refl 0
lemma sum_colLabelTerm_le (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (ν : Pattern P J F.ell m) (delta' : ℤ) (tt : P.MemoryState (J + F.ell)) :
    (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ a : P.Labels (J + F.ell),
          colLabelTerm F r n ν delta' tt A_retr B a) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
  classical
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun g a_g =>
      if a_g ∈ smallPrefixFibre J F.ell
          (Erdos821.S2Core.translateSmallResidues delta' tt.1 g)
          (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta' tt.1 g)
      else 0
  have hmap_eq : ∀ (g : P.BigGroup) (B'_g A'_g : Finset (Fin (J + F.ell))),
      (∑ a_g : Fin (J + F.ell) → P.Prime g.val,
        colBigMapSum F r n ν delta' tt g B'_g A'_g a_g) =
      bigChoiceMapSum F r n ν delta' tt g B'_g A'_g := by
    intro g B'_g A'_g
    unfold colBigMapSum bigChoiceMapSum bigChoiceLabelSum
    exact Finset.sum_comm
  have ha_sum : ∀ (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell))),
      (∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν delta' tt A_retr B a) =
      (∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) *
      (∏ g : P.SmallGroup, ∑ a_g : Fin (J + F.ell) → P.Prime g.val, F_small g a_g) := by
    intro B A_retr
    unfold colLabelTerm
    rw [sum_labels_split (fun g a_g => colBigMapSum F r n ν delta' tt g (A_retr g) (B g) a_g) F_small]
    congr 1
    apply Finset.prod_congr rfl
    intro g _
    exact hmap_eq g (A_retr g) (B g)
  simp_rw [ha_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have hB_sum : ∀ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) =
      ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta' tt g (A_retr g) := by
    intro A_retr
    exact sum_pi_prod (fun g B_g => bigChoiceMapSum F r n ν delta' tt g (A_retr g) B_g)
  have hAB_sum : (∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
      ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta' tt g (A_retr g) (B g)) =
      ∏ g : P.BigGroup, ∑ A_g : Finset (Fin (J + F.ell)),
        bigChoiceRetrSum F r n ν delta' tt g A_g := by
    rw [Finset.sum_congr rfl (fun A_retr _ => hB_sum A_retr)]
    exact sum_pi_prod (fun g A_g => bigChoiceRetrSum F r n ν delta' tt g A_g)
  rw [hAB_sum]
  have hbig_prod_le : (∏ g : P.BigGroup,
      ∑ A_g : Finset (Fin (J + F.ell)), bigChoiceRetrSum F r n ν delta' tt g A_g) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup := by
    apply prod_le_const_pow
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      refine Finset.sum_nonneg (fun B_g _ => Finset.sum_nonneg (fun A_g _ =>
        Finset.sum_nonneg (fun f_g _ => Finset.sum_nonneg (fun b_g _ => ?_))))
      split_ifs
      · exact bigGroupWeight_nonneg F r n ν delta' g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
      · exact le_refl 0
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      exact bigGroup_sum_le F r n Cprom hCprom ν delta' g (hVlo g.val)
        (htilted_nn g) (htilted_sum g) (tt.2.1 g.val) (tt.2.2 g)
  have hsmall_prod_le : (∏ g : P.SmallGroup,
      ∑ a_g : Fin (J + F.ell) → P.Prime g.val, F_small g a_g) ≤
      (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
    apply prod_le_const_pow
    · intro g
      refine Finset.sum_nonneg (fun a_g _ => ?_)
      dsimp [F_small]
      split_ifs
      · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
      · exact le_refl 0
    · intro g
      exact smallPrefixFibre_sum_le F J m Csmall0 hCsmall0 g (hVlo g.val) _ _
  apply mul_le_mul hbig_prod_le hsmall_prod_le
  · refine Finset.prod_nonneg (fun g _ => Finset.sum_nonneg (fun a_g _ => ?_))
    dsimp [F_small]
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    · exact le_refl 0
  · exact pow_nonneg (bigGroupConst_pos F r m Cprom).le _
def colSourceMapSum (F: FixedData) (r: MemoryParameters F) (n: ℕ) (theta: ℝ)
    (i : Fin n) (A : Model F P J m) (t : P.MemoryState (J + F.ell))
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s : P.MemoryState (J + F.ell)) : ℝ :=
  ∑ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card,
    if Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)) then
      P.memoryMass F J n s *
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
        P.memoryWeight r.v s
    else 0
lemma source_choice_sum_eq_colSourceMapSum (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (theta : ℝ) (i : Fin n) (A : Model F P J m)
    (s t : P.MemoryState (J + F.ell)) :
    P.memoryMass F J n s *
      Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t *
      P.memoryWeight r.v s =
    Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
      ∑ π : P.Permutations (J + F.ell),
        ∑ τ : P.Permutations (J + F.ell),
          ∑ v : Fin A.patternCount,
            ∑ u : P.Aux J,
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
  classical
  have h1 : P.memoryMass F J n s *
        Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t *
        P.memoryWeight r.v s =
      Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
        ∑ c : Erdos821.S2Core.EdgeChoice A s,
          if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
            P.memoryMass F J n s *
              ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ *
              P.memoryWeight r.v s
          else 0 := by
    unfold Erdos821.S2Core.absoluteMemoryEdgeKernel
    rw [mul_left_comm (P.memoryMass F J n s) (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)),
      mul_assoc (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell)),
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    split_ifs <;> ring
  rw [h1]
  congr 1
  unfold Erdos821.S2Core.EdgeChoice Erdos821.S2Core.TransferChoice colSourceMapSum
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun π _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun v _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl (fun B _ => ?_)
  rw [Fintype.sum_sigma]
lemma col_rawEdge_reversal_le (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f₀ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hval₀ : Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))) :
    let ν := A.pattern v
    let ss := Erdos821.S2Core.permuteActive π s
    let tt := Erdos821.S2Core.permuteActive τ t
    let delta := Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) tt.2.1 u
    (∏ g : P.BigGroup,
      ((retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
      (P.memoryMass F J n s *
        |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
        P.memoryWeight r.v s) ≤
    ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
      (colRevConst F m ^ Fintype.card P.BigGroup) *
      colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1 := by
  classical
  intro ν ss tt delta
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  obtain ⟨hs_phys, ht_phys, hcomp, _, ht_small_raw, hg_raw⟩ := hval₀.1
  have hdelta_eq : Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u = delta :=
    edgeDelta_eq_of_compatible A ν (Erdos821.S2Core.edgeForward i) ss.2.1 tt.2.1 u hcomp
  have ht_small : t.1 = Erdos821.S2Core.translateSmallResidues delta s.1 := by
    have h1 : t.1 = Erdos821.S2Core.translateSmallResidues (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u) s.1 :=
      ht_small_raw
    rwa [hdelta_eq] at h1
  have hs_small : s.1 = Erdos821.S2Core.translateSmallResidues (-delta) t.1 := by
    rw [ht_small, translateSmallResidues_neg_cancel]
  have hsg_mem : ∀ g : P.SmallGroup,
      ss.2.1 g.val ∈ smallPrefixFibre J F.ell
        (Erdos821.S2Core.translateSmallResidues (-delta) t.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) := by
    intro g
    simp only [smallPrefixFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hs_phys g).1, ?_, ?_⟩
    · intro idx
      rw [← hs_small]
      exact (hs_phys g).2 idx
    · intro j
      have hch : j ∉ ν.changed g.val := by
        rw [ν.small g.val g.property]
        exact Finset.notMem_empty j
      exact hcomp g.val (ν.slot j) ⟨j, rfl, hch⟩
  set S_prod := ∏ g : P.SmallGroup,
    if ss.2.1 g.val ∈ smallPrefixFibre J F.ell
        (Erdos821.S2Core.translateSmallResidues (-delta) tt.1 g)
        (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues (-delta) tt.1 g)
    else 0
  have hsmall_prod : Erdos821.S2Core.smallTargetFactor (P := P) F * Erdos821.S2Core.smallDamping F J s.1 = S_prod := by
    have h1 : S_prod = ∏ g : P.SmallGroup, smallGroupWeight F J g (s.1 g) := by
      apply Finset.prod_congr rfl
      intro g _
      change (if ss.2.1 g.val ∈ smallPrefixFibre J F.ell
          (Erdos821.S2Core.translateSmallResidues (-delta) t.1 g)
          (fun j => tt.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues (-delta) t.1 g) else 0) = _
      rw [ite_eq_left (hsg_mem g), ← hs_small]
    rw [h1, prod_smallGroupWeight_eq]
  have hw_eq : P.memoryWeight r.v s =
      P.memoryWeight r.v t * ∏ g : P.BigGroup, (r.v ^ (A_retr g).card / r.v ^ (B g).card) := by
    unfold PrimeGroups.memoryWeight PrimeGroups.memorySize
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    have hcard := rawEdgeValid_memory_card A ν (Erdos821.S2Core.edgeForward i) u ss tt (B, ⟨A_retr, f₀⟩) hval₀.1 g
    have hinj : Function.Injective (f₀ g) := (hg_raw g).2.2.1
    have hle : (A_retr g).card ≤ (s.2.2 g).card := by
      have hc := Fintype.card_le_of_injective (f₀ g) hinj
      simpa using hc
    have hvne : r.v ≠ 0 := ne_of_gt (lt_trans zero_lt_one r.v_gt)
    change r.v ^ (s.2.2 g).card =
      r.v ^ (t.2.2 g).card * (r.v ^ (A_retr g).card / r.v ^ (B g).card)
    have hcard' : (t.2.2 g).card = (s.2.2 g).card - (A_retr g).card + (B g).card := hcard
    rw [hcard', pow_add]
    have hsub : r.v ^ ((s.2.2 g).card - (A_retr g).card) =
        r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card := by
      rw [eq_div_iff (pow_ne_zero _ hvne), ← pow_add, Nat.sub_add_cancel hle]
    have hA_ne : r.v ^ (A_retr g).card ≠ 0 := pow_ne_zero _ hvne
    have hB_ne : r.v ^ (B g).card ≠ 0 := pow_ne_zero _ hvne
    rw [hsub]
    calc r.v ^ (s.2.2 g).card
        = (r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card * r.v ^ (A_retr g).card) *
            (r.v ^ (B g).card / r.v ^ (B g).card) := by
          rw [div_mul_cancel₀ _ hA_ne, div_self hB_ne, mul_one]
      _ = r.v ^ (s.2.2 g).card / r.v ^ (A_retr g).card * r.v ^ (B g).card *
            (r.v ^ (A_retr g).card / r.v ^ (B g).card) := by ring
  have hmass_s := memoryMass_eq_of_smallPhysical F J n π s hs_phys
  have hmass_t := memoryMass_eq_of_smallPhysical F J n τ t ht_phys
  let LHS_g (g : P.BigGroup) : ℝ :=
    ((retrievalFibre (s.2.2 g) (A_retr g)
      (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ) *
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx)) *
    P.groupMemoryMass F n g.val (s.2.2 g) *
    (∏ idx : Fin (J + F.ell),
      if ν.shared g.val idx ∨ idx ∈ A_retr g then 1 else tiltedMu F P n g.val (tt.2.1 g.val idx)) *
    (P.V g.val) ^ (-((A_retr g).card : ℤ)) *
    r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (s.2.2 g)).card *
    (r.v ^ (A_retr g).card / r.v ^ (B g).card)
  let RHS_g (g : P.BigGroup) : ℝ :=
    colRevConst F m *
    (∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (tt.2.1 g.val idx)) *
    P.groupMemoryMass F n g.val (t.2.2 g) *
    colBigMapSum F r n ν (-delta) tt g (A_retr g) (B g) (ss.2.1 g.val)
  have hg_le : ∀ g : P.BigGroup, LHS_g g ≤ RHS_g g := by
    intro g
    obtain ⟨hB_g, hA_g, hinj_g, hprom_g, hmem_g⟩ := hg_raw g
    have hret_g : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
        (Erdos821.S2Core.memoryEntry (s.2.2 g) (f₀ g idx)).1 = tt.2.1 g.val idx.val ∧
        (Erdos821.S2Core.memoryEntry (s.2.2 g) (f₀ g idx)).2 +
          (delta : ZMod (Erdos821.S2Core.memoryEntry (s.2.2 g) (f₀ g idx)).1.val) = 0 := by
      intro idx
      refine ⟨(hprom_g idx).1, ?_⟩
      have h2 : (Erdos821.S2Core.memoryEntry (s.2.2 g) (f₀ g idx)).2 +
          (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u : ZMod (Erdos821.S2Core.memoryEntry (s.2.2 g) (f₀ g idx)).1.val) = 0 :=
        (hprom_g idx).2.1
      rwa [hdelta_eq] at h2
    have ht_eq_g : t.2.2 g = Erdos821.S2Core.translateMemory delta
        (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f₀ g)) +
          Erdos821.S2Core.storedMemory (ss.2.1 g.val) (B g)) := by
      have hm : t.2.2 g = Erdos821.S2Core.translateMemory (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u)
          (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f₀ g)) +
            Erdos821.S2Core.storedMemory (ss.2.1 g.val) (B g)) := hmem_g
      rwa [hdelta_eq] at hm
    exact col_bigGroup_reversal_le F r n ν delta g (hVlo g.val) (hVhi g.val)
      (htilted_nn g) (ss.2.1 g.val) (tt.2.1 g.val) (s.2.2 g) (t.2.2 g)
      (B g) (A_retr g) (f₀ g)
      (fun idx hidx => (hB_g idx hidx).1) hA_g (fun idx hsh => hcomp g.val idx hsh)
      hinj_g hret_g ht_eq_g
  have hLHS_g_nn : ∀ g : P.BigGroup, 0 ≤ LHS_g g := by
    intro g
    dsimp [LHS_g]
    have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
    have hfresh_nn : 0 ≤ ∏ idx : Fin (J + F.ell),
        if ν.shared g.val idx ∨ idx ∈ A_retr g then 1 else tiltedMu F P n g.val (tt.2.1 g.val idx) := by
      apply Finset.prod_nonneg (fun idx _ => ?_)
      split_ifs
      · exact zero_le_one
      · exact htilted_nn g _
    have hact_nn : 0 ≤ ∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx) :=
      Finset.prod_nonneg (fun idx _ => htilted_nn g _)
    have hgm_nn : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) :=
      groupMemoryMass_nonneg F n (htilted_nn g) (s.2.2 g)
    have hV_nn : 0 ≤ (P.V g.val) ^ (-((A_retr g).card : ℤ)) := zpow_nonneg (hVpos g.val).le _
    have hrho_nn : 0 ≤ r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (s.2.2 g)).card := pow_nonneg r.rho_pos.le _
    have hv_nn : 0 ≤ r.v ^ (A_retr g).card / r.v ^ (B g).card :=
      div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg _) hact_nn)
              hgm_nn)
            hfresh_nn)
          hV_nn)
        hrho_nn)
      hv_nn
  have hprod_le : (∏ g : P.BigGroup, LHS_g g) ≤ ∏ g : P.BigGroup, RHS_g g := by
    have hind : ∀ s : Finset P.BigGroup, (∏ g ∈ s, LHS_g g) ≤ ∏ g ∈ s, RHS_g g := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hg_le a) ih (Finset.prod_nonneg (fun x _ => hLHS_g_nn x))
          (le_trans (hLHS_g_nn a) (hg_le a))
    exact hind Finset.univ
  have hprod_LHS_eq : (∏ g : P.BigGroup,
      ((retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
      (∏ g : P.BigGroup,
        ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (ss.2.1 g.val idx)) *
          P.groupMemoryMass F n g.val (s.2.2 g))) *
      Erdos821.S2Core.freshBigFactor F n ν A_retr tt.2.1 *
      (∏ g : P.BigGroup, (P.V g.val) ^ (-((A_retr g).card : ℤ))) *
      r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (s.2.2 g)).card) *
      (∏ g : P.BigGroup, (r.v ^ (A_retr g).card / r.v ^ (B g).card)) =
      ∏ g : P.BigGroup, LHS_g g := by
    unfold Erdos821.S2Core.freshBigFactor
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [LHS_g, Finset.prod_mul_distrib]
    ring
  have hprod_RHS_eq : (∏ g : P.BigGroup, RHS_g g) =
      (colRevConst F m ^ Fintype.card P.BigGroup) *
      (∏ g : P.BigGroup,
        ((∏ idx : Fin (J + F.ell), tiltedMu F P n g.val (tt.2.1 g.val idx)) *
          P.groupMemoryMass F n g.val (t.2.2 g))) *
      (∏ g : P.BigGroup, colBigMapSum F r n ν (-delta) tt g (A_retr g) (B g) (ss.2.1 g.val)) := by
    simp only [RHS_g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have hdamp_t : Erdos821.S2Core.smallDamping F J t.1 *
      r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (t.2.2 g)).card) ≤ 1 :=
    source_damp_le_one F r J t.1 tt.2.1 ht_phys _
  have haux_nn : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
  have hS_nn : 0 ≤ S_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    · exact le_refl 0
  have hbase_nn : 0 ≤ smallBaseMass F P J := smallBaseMass_nonneg F P J hVpos
  have hwt_t_nn : 0 ≤ P.memoryWeight r.v t := memoryWeight_nonneg r t
  have hfactor_lhs :
      (∏ g : P.BigGroup,
        ((retrievalFibre (s.2.2 g) (A_retr g)
          (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
        (P.memoryMass F J n s *
          |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
          P.memoryWeight r.v s) =
      (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
        (∏ g : P.BigGroup, LHS_g g)) *
        (Erdos821.S2Core.smallDamping F J t.1 *
          r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (t.2.2 g)).card)) := by
    rw [abs_of_nonneg (rawEdgeWeight_nonneg r n A ν u ss tt (B, ⟨A_retr, f₀⟩) hVpos htilted_nn),
      hmass_s, hw_eq]
    unfold Erdos821.S2Core.rawEdgeWeight
    have htd : Erdos821.S2Core.smallDamping F J tt.1 = Erdos821.S2Core.smallDamping F J t.1 := rfl
    have hsd : Erdos821.S2Core.smallDamping F J ss.1 = Erdos821.S2Core.smallDamping F J s.1 := rfl
    have htz : (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (tt.2.2 g)).card) =
        ∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (t.2.2 g)).card := rfl
    have hsz : (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (ss.2.2 g)).card) =
        ∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (s.2.2 g)).card := rfl
    rw [htd, hsd, htz, hsz, pow_add, ← hprod_LHS_eq, ← hsmall_prod]
    dsimp [ss, tt, Erdos821.S2Core.permuteActive]
    ring
  rw [hfactor_lhs]
  calc (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          (∏ g : P.BigGroup, LHS_g g)) *
          (Erdos821.S2Core.smallDamping F J t.1 *
            r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (t.2.2 g)).card))
      ≤ (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod *
          (∏ g : P.BigGroup, LHS_g g)) * 1 := by
        apply mul_le_mul_of_nonneg_left hdamp_t
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg haux_nn hbase_nn) hwt_t_nn) hS_nn)
          (Finset.prod_nonneg (fun g _ => hLHS_g_nn g))
    _ = (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod) *
          (∏ g : P.BigGroup, LHS_g g) := mul_one _
    _ ≤ (ν.auxMass u * smallBaseMass F P J * P.memoryWeight r.v t * S_prod) *
          (∏ g : P.BigGroup, RHS_g g) := by
        apply mul_le_mul_of_nonneg_left hprod_le
        exact mul_nonneg (mul_nonneg (mul_nonneg haux_nn hbase_nn) hwt_t_nn) hS_nn
    _ = ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
          (colRevConst F m ^ Fintype.card P.BigGroup) *
          colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1 := by
        rw [hprod_RHS_eq, hmass_t]
        unfold colLabelTerm
        dsimp [S_prod, tt, ss, Erdos821.S2Core.permuteActive]
        ring
lemma colSourceMapSum_le_of_valid (F: FixedData) (r: MemoryParameters F) (n: ℕ) (theta: ℝ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f₀ : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hval₀ : Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))) :
    colSourceMapSum F r n theta i A t π τ v u B A_retr s ≤
      patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
        (colRevConst F m ^ Fintype.card P.BigGroup) *
        colLabelTerm F r n (A.pattern v)
          (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
          (Erdos821.S2Core.permuteActive τ t) A_retr B (P.act π s.2.1) := by
  classical
  let ν := A.pattern v
  let ss := Erdos821.S2Core.permuteActive π s
  let tt := Erdos821.S2Core.permuteActive τ t
  let delta := Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) tt.2.1 u
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let FibSet : Finset ((g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card) :=
    Fintype.piFinset (fun g : P.BigGroup =>
      retrievalFibre (s.2.2 g) (A_retr g)
        (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩))
  have hsub : Finset.univ.filter (fun f => Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))) ⊆
      FibSet := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [FibSet, Fintype.mem_piFinset]
    intro g
    obtain ⟨_, _, hcomp, _, _, hg⟩ := hf.1
    obtain ⟨_, _, hinj, hprom, hmem⟩ := hg g
    have hdelta_eq : Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u = delta :=
      edgeDelta_eq_of_compatible A ν (Erdos821.S2Core.edgeForward i) ss.2.1 tt.2.1 u hcomp
    have hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
        (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).1 = tt.2.1 g.val idx.val ∧
        (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).2 +
          (delta : ZMod (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 := by
      intro idx
      refine ⟨(hprom idx).1, ?_⟩
      have h2 : (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).2 +
          (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u : ZMod (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 :=
        (hprom idx).2.1
      rwa [hdelta_eq] at h2
    have ht_eq : t.2.2 g = Erdos821.S2Core.translateMemory delta
        (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
          Erdos821.S2Core.storedMemory (ss.2.1 g.val) (B g)) := by
      have hm : t.2.2 g = Erdos821.S2Core.translateMemory (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u)
          (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
            Erdos821.S2Core.storedMemory (ss.2.1 g.val) (B g)) := hmem
      rwa [hdelta_eq] at hm
    exact (valid_bigGroup_decomp delta g (ss.2.1 g.val) (tt.2.1 g.val)
      (s.2.2 g) (t.2.2 g) (B g) (A_retr g) (f g) hinj hret ht_eq).1
  have hcard_le : ((Finset.univ.filter (fun f =>
        Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card : ℝ) ≤
      ∏ g : P.BigGroup,
        ((retrievalFibre (s.2.2 g) (A_retr g)
          (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ) := by
    have hc : (Finset.univ.filter (fun f =>
        Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card ≤
        ∏ g : P.BigGroup,
          (retrievalFibre (s.2.2 g) (A_retr g)
            (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card := by
      calc (Finset.univ.filter (fun f =>
            Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card
          ≤ FibSet.card := Finset.card_le_card hsub
        _ = ∏ g : P.BigGroup,
              (retrievalFibre (s.2.2 g) (A_retr g)
                (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card :=
            Fintype.card_piFinset _
    exact_mod_cast hc
  let K₀ : ℝ := P.memoryMass F J n s *
    |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)| *
    P.memoryWeight r.v s
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (memoryMass_nonneg F J n hVpos htilted_nn s) (abs_nonneg _))
      (memoryWeight_nonneg r s)
  have hterm_le : ∀ f ∈ Finset.univ.filter (fun f =>
        Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
      P.memoryMass F J n s *
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
        P.memoryWeight r.v s ≤
      patternSup A v * K₀ := by
    intro f _
    rw [edgeChoiceCoefficient_indep_f A n r.rho theta i s t π τ v u B A_retr f f₀]
    have hcoeff := edgeChoiceCoefficient_norm_le_patternSup A n r.rho theta i s t
      (π, τ, v, u, (B, ⟨A_retr, f₀⟩))
    calc P.memoryMass F J n s *
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f₀⟩))‖ *
          P.memoryWeight r.v s
        ≤ P.memoryMass F J n s *
            (patternSup A v * |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt (B, ⟨A_retr, f₀⟩)|) *
            P.memoryWeight r.v s := by
          apply mul_le_mul_of_nonneg_right _ (memoryWeight_nonneg r s)
          exact mul_le_mul_of_nonneg_left hcoeff (memoryMass_nonneg F J n hVpos htilted_nn s)
      _ = patternSup A v * K₀ := by
          dsimp [K₀]
          ring
  have hrev := col_rawEdge_reversal_le F r n i A hVlo hVhi htilted_nn π τ v u B A_retr s t f₀ hval₀
  calc colSourceMapSum F r n theta i A t π τ v u B A_retr s
      = ∑ f ∈ Finset.univ.filter (fun f =>
          Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
          P.memoryMass F J n s *
            ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))‖ *
            P.memoryWeight r.v s := by
        unfold colSourceMapSum
        rw [← Finset.sum_filter]
    _ ≤ ∑ _f ∈ Finset.univ.filter (fun f =>
          Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))),
          (patternSup A v * K₀) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.univ.filter (fun f =>
          Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))).card : ℝ) *
          (patternSup A v * K₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ g : P.BigGroup,
          ((retrievalFibre (s.2.2 g) (A_retr g)
            (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
          (patternSup A v * K₀) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (patternSup_nonneg A v) hK₀_nn)
    _ = patternSup A v *
          ((∏ g : P.BigGroup,
            ((retrievalFibre (s.2.2 g) (A_retr g)
              (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩)).card : ℝ)) *
            K₀) := by ring
    _ ≤ patternSup A v *
          (ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
            (colRevConst F m ^ Fintype.card P.BigGroup) *
            colLabelTerm F r n ν (-delta) tt A_retr B ss.2.1) :=
        mul_le_mul_of_nonneg_left hrev (patternSup_nonneg A v)
    _ = patternSup A v * ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
          (colRevConst F m ^ Fintype.card P.BigGroup) *
          colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
        dsimp [ss, Erdos821.S2Core.permuteActive]
        ring
lemma valid_source_small_and_mem (A: Model F P J m) {n: ℕ} (i: Fin n)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (s t : P.MemoryState (J + F.ell))
    (f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card)
    (hv : Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩))) :
    let ν := A.pattern v
    let tt := Erdos821.S2Core.permuteActive τ t
    let delta := Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) tt.2.1 u
    s.1 = Erdos821.S2Core.translateSmallResidues (-delta) t.1 ∧
    ∀ g : P.BigGroup,
      s.2.2 g = (Erdos821.S2Core.translateMemory (-delta) (t.2.2 g) - Erdos821.S2Core.storedMemory ((P.act π s.2.1) g.val) (B g)) +
        (A_retr g).val.map (fun idx => ⟨tt.2.1 g.val idx, -(delta : ZMod (tt.2.1 g.val idx).val)⟩) := by
  intro ν tt delta
  let ss := Erdos821.S2Core.permuteActive π s
  obtain ⟨_, _, hcomp, _, ht_small_raw, hg⟩ := hv.1
  have hd : Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u = delta :=
    edgeDelta_eq_of_compatible A ν (Erdos821.S2Core.edgeForward i) ss.2.1 tt.2.1 u hcomp
  have ht_small : t.1 = Erdos821.S2Core.translateSmallResidues delta s.1 := by
    have h1 : t.1 = Erdos821.S2Core.translateSmallResidues (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u) s.1 :=
      ht_small_raw
    rwa [hd] at h1
  refine ⟨by rw [ht_small, translateSmallResidues_neg_cancel], fun g => ?_⟩
  obtain ⟨_, _, hinj, hprom, hmem⟩ := hg g
  have hret : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_retr g},
      (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).1 = tt.2.1 g.val idx.val ∧
      (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).2 +
        (delta : ZMod (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 := by
    intro idx
    refine ⟨(hprom idx).1, ?_⟩
    have h2 : (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).2 +
        (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u : ZMod (Erdos821.S2Core.memoryEntry (s.2.2 g) (f g idx)).1.val) = 0 :=
      (hprom idx).2.1
    rwa [hd] at h2
  have ht_eq : t.2.2 g = Erdos821.S2Core.translateMemory delta
      (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
        Erdos821.S2Core.storedMemory (ss.2.1 g.val) (B g)) := by
    have hm : t.2.2 g = Erdos821.S2Core.translateMemory (Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u)
        (Erdos821.S2Core.deleteMemoryIndices (s.2.2 g) (Finset.univ.image (f g)) +
          Erdos821.S2Core.storedMemory (ss.2.1 g.val) (B g)) := hmem
    rwa [hd] at hm
  exact (valid_bigGroup_decomp delta g (ss.2.1 g.val) (tt.2.1 g.val)
    (s.2.2 g) (t.2.2 g) (B g) (A_retr g) (f g) hinj hret ht_eq).2.2.2.2
lemma sum_source_colSourceMapSum_le (F: FixedData) (r: MemoryParameters F) (n: ℕ) (theta: ℝ)
    (i : Fin n) (A : Model F P J m)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (hVhi : ∀ g : P.Group, P.V g ≤ F.vMax)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J)
    (B A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)))
    (t : P.MemoryState (J + F.ell))
    (S : Finset (P.MemoryState (J + F.ell))) :
    (∑ s ∈ S, colSourceMapSum F r n theta i A t π τ v u B A_retr s) ≤
      patternSup A v * (A.pattern v).auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
        (colRevConst F m ^ Fintype.card P.BigGroup) *
        ∑ a : P.Labels (J + F.ell),
          colLabelTerm F r n (A.pattern v)
            (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
            (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
  classical
  set ν := A.pattern v
  set tt := Erdos821.S2Core.permuteActive τ t
  set delta := Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) tt.2.1 u
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let S_val := S.filter (fun s =>
    ∃ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ A_retr g} → Fin (s.2.2 g).card,
      Erdos821.S2Core.edgeChoiceValid A .all i s t (π, τ, v, u, (B, ⟨A_retr, f⟩)))
  have hsum_filter : (∑ s ∈ S, colSourceMapSum F r n theta i A t π τ v u B A_retr s) =
      ∑ s ∈ S_val, colSourceMapSum F r n theta i A t π τ v u B A_retr s := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ S)
    intro s hs hnot
    simp only [Finset.mem_filter, hs, true_and, not_exists] at hnot
    unfold colSourceMapSum
    apply Finset.sum_eq_zero
    intro f _
    rw [ite_eq_right (hnot f)]
  have hinj : Set.InjOn (fun s : P.MemoryState (J + F.ell) => P.act π s.2.1) S_val := by
    intro s₁ hs₁ s₂ hs₂ heq
    simp only [] at heq
    obtain ⟨f₁, hv₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
    obtain ⟨f₂, hv₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
    obtain ⟨hs₁_sm, hs₁_mem⟩ := valid_source_small_and_mem A i π τ v u B A_retr s₁ t f₁ hv₁
    obtain ⟨hs₂_sm, hs₂_mem⟩ := valid_source_small_and_mem A i π τ v u B A_retr s₂ t f₂ hv₂
    have h1 : s₁.1 = s₂.1 := hs₁_sm.trans hs₂_sm.symm
    have h2 : s₁.2.1 = s₂.2.1 := by
      funext g j
      have hj := congrArg (fun a : P.Labels (J + F.ell) => a g ((π g).symm j)) heq
      simpa [PrimeGroups.act] using hj
    have h3 : s₁.2.2 = s₂.2.2 := by
      funext g
      have hm₁ := hs₁_mem g
      have hm₂ := hs₂_mem g
      rw [heq] at hm₁
      exact hm₁.trans hm₂.symm
    cases s₁ with
    | mk y₁ p₁ =>
      cases p₁ with
      | mk a₁ m₁ =>
        cases s₂ with
        | mk y₂ p₂ =>
          cases p₂ with
          | mk a₂ m₂ =>
            dsimp at h1 h2 h3
            subst h1 h2 h3
            rfl
  let C_pref : ℝ := patternSup A v * ν.auxMass u * P.memoryMass F J n t * P.memoryWeight r.v t *
    (colRevConst F m ^ Fintype.card P.BigGroup)
  have hC_pref_nn : 0 ≤ C_pref := by
    dsimp [C_pref]
    have haux_nn : 0 ≤ ν.auxMass u := by
      unfold Pattern.auxMass
      exact Finset.prod_nonneg (fun g _ =>
        Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (patternSup_nonneg A v) haux_nn)
      (memoryMass_nonneg F J n hVpos htilted_nn t)) (memoryWeight_nonneg r t))
      (pow_nonneg (colRevConst_pos F m).le _)
  have hsum_img : (∑ s ∈ S_val, colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1)) ≤
      ∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν (-delta) tt A_retr B a := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_univ_sum_of_nonneg (colLabelTerm_nonneg F r n hVpos htilted_nn ν (-delta) tt A_retr B)
  rw [hsum_filter]
  calc (∑ s ∈ S_val, colSourceMapSum F r n theta i A t π τ v u B A_retr s)
      ≤ ∑ s ∈ S_val, C_pref * colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
        apply Finset.sum_le_sum
        intro s hs
        obtain ⟨f₀, hv₀⟩ := (Finset.mem_filter.mp hs).2
        exact colSourceMapSum_le_of_valid F r n theta i A hVlo hVhi htilted_nn
          π τ v u B A_retr s t f₀ hv₀
    _ = C_pref * ∑ s ∈ S_val, colLabelTerm F r n ν (-delta) tt A_retr B (P.act π s.2.1) := by
        rw [← Finset.mul_sum]
    _ ≤ C_pref * ∑ a : P.Labels (J + F.ell), colLabelTerm F r n ν (-delta) tt A_retr B a :=
        mul_le_mul_of_nonneg_left hsum_img hC_pref_nn
theorem col_tsum_le (F: FixedData) (r: MemoryParameters F) (m: ℕ) (C₁: ℝ) :
    ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x : ℝ, x ≥ x₀ → ∀ P : PrimeGroups,
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      ∀ (theta : ℝ) (i : Fin (N x)) (t : P.MemoryState (J + F.ell)),
        ∑' s, P.memoryMass F J (N x) s *
          ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v s ≤
          (L x) ^ Ca * P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
  classical
  obtain ⟨Cprom, hCprom_pos, hCprom⟩ :=
    promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
    small_count_damp F.q F.q_pos F.q_lt F.ell
  let Cbig := colRevConst F m * bigGroupConst F r m Cprom
  have hCbig_ge : 1 ≤ Cbig := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ colRevConst F m * bigGroupConst F r m Cprom :=
        mul_le_mul (colRevConst_ge_one F m) (bigGroupConst_ge_one F r m Cprom)
          zero_le_one (colRevConst_pos F m).le
  have hCbig_pos : 0 < Cbig := lt_of_lt_of_le zero_lt_one hCbig_ge
  let Csmall := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCsmall_ge : 1 ≤ Csmall := le_max_left _ _
  have hCsmall_pos : 0 < Csmall := lt_of_lt_of_le zero_lt_one hCsmall_ge
  let Kbig : ℝ := F.C₀ * Real.log Cbig
  let Ksmall : ℝ := F.C₀ * Real.log Csmall
  have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCbig_ge)
  have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCsmall_ge)
  refine ⟨C₁ + Kbig + Ksmall, fun J => ?_⟩
  let xfact : ℝ := 10 * ((taylorTerms F).factorial : ℝ)
  refine ⟨max 3 (Real.exp xfact), fun x hx P hP A hA theta i t => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx
  have hL1 : 1 < L x := one_lt_L hx3
  have hLpos : 0 < L x := lt_trans zero_lt_one hL1
  have hLfact : xfact ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hx1 : 1 ≤ L x := hL1.le
  have hL10 : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x := hLfact
  have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
  have hVhi : ∀ g : P.Group, P.V g ≤ F.vMax := fun g => (hP.2.2.2.2.1 g).2
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_adm hP g
  have hVne : ∀ g : P.Group, P.V g ≠ 0 := fun g => ne_of_gt (hVpos g)
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (tiltedMu_pos hx1 hP (N x) rfl hL10 g p).le
  have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2 :=
    fun g => tiltedMu_sum_le_two hx1 hP (N x) rfl hL10 g
  have hcard_big : ((Fintype.card P.BigGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.bigGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.2.2.1
    have hcard_eq : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
      rw [PrimeGroups.bigGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hcard_small : ((Fintype.card P.SmallGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.smallGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.1
    have hcard_eq : (Fintype.card P.SmallGroup : ℝ) = (P.smallGroups.card : ℝ) := by
      rw [PrimeGroups.smallGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hbig_pow : Cbig ^ Fintype.card P.BigGroup ≤ (L x) ^ Kbig :=
    pow_groups_le_rpow Cbig hCbig_pos _ F.C₀ (L x) Kbig
      F.C₀_pos hL1 hKbig_nn (le_refl _) hcard_big
  have hsmall_pow : Csmall ^ Fintype.card P.SmallGroup ≤ (L x) ^ Ksmall :=
    pow_groups_le_rpow Csmall hCsmall_pos _ F.C₀ (L x) Ksmall
      F.C₀_pos hL1 hKsmall_nn (le_refl _) hcard_small
  have hfin : Set.Finite {s : P.MemoryState (J + F.ell) |
      Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
    col_kernel_set_finite A r.rho theta i t
  have htsum_eq : (∑' s, P.memoryMass F J (N x) s *
        ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
        P.memoryWeight r.v s) =
      ∑ s ∈ hfin.toFinset,
        P.memoryMass F J (N x) s *
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
          P.memoryWeight r.v s := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro s _
      rw [norm_cast_absolute]
    · intro s hs
      have hnot : s ∉ {s : P.MemoryState (J + F.ell) |
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
        fun hcon => hs (hfin.mem_toFinset.mpr hcon)
      simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hnot
      rw [norm_cast_absolute, hnot, mul_zero, zero_mul]
  let P_base : ℝ := (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
    Csmall ^ Fintype.card P.SmallGroup
  let MW_t : ℝ := P.memoryMass F J (N x) t * P.memoryWeight r.v t *
    (colRevConst F m ^ Fintype.card P.BigGroup)
  have hMW_t_nn : 0 ≤ MW_t :=
    mul_nonneg (mul_nonneg (memoryMass_nonneg F J (N x) hVpos htilted_nn t) (memoryWeight_nonneg r t))
      (pow_nonneg (colRevConst_pos F m).le _)
  have hcol_fin_le : ∑ s ∈ hfin.toFinset,
        P.memoryMass F J (N x) s *
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
          P.memoryWeight r.v s ≤
      A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
        (Csmall ^ Fintype.card P.SmallGroup) *
        P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
    have hswap : (∑ s ∈ hfin.toFinset,
          P.memoryMass F J (N x) s *
            Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
            P.memoryWeight r.v s) =
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τ : P.Permutations (J + F.ell),
              ∑ v : Fin A.patternCount,
                ∑ u : P.Aux J,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ s ∈ hfin.toFinset,
                        colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s := by
      simp_rw [source_choice_sum_eq_colSourceMapSum F r (N x) theta i A _ t, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun π _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl (fun B _ => Finset.sum_comm)
    rw [hswap]
    have hBA_le : ∀ (π τ : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J),
        (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            ∑ s ∈ hfin.toFinset,
              colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s) ≤
        (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base := by
      intro π τ v u
      have haux_nn : 0 ≤ (A.pattern v).auxMass u := by
        unfold Pattern.auxMass
        exact Finset.prod_nonneg (fun g _ =>
          Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
      calc (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
            ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ s ∈ hfin.toFinset,
                colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s)
          ≤ ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
              ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                (patternSup A v * (A.pattern v).auxMass u * MW_t) *
                  ∑ a : P.Labels (J + F.ell),
                    colLabelTerm F r (N x) (A.pattern v)
                      (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                      (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
            apply Finset.sum_le_sum (fun B _ => Finset.sum_le_sum (fun A_retr _ => ?_))
            have h := sum_source_colSourceMapSum_le F r (N x) theta i A hVlo hVhi htilted_nn
              π τ v u B A_retr t hfin.toFinset
            dsimp [MW_t]
            linarith [h]
        _ = (patternSup A v * (A.pattern v).auxMass u * MW_t) *
              ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ a : P.Labels (J + F.ell),
                    colLabelTerm F r (N x) (A.pattern v)
                      (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                      (Erdos821.S2Core.permuteActive τ t) A_retr B a := by
            simp_rw [← Finset.mul_sum]
        _ ≤ (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base := by
            apply mul_le_mul_of_nonneg_left
              (sum_colLabelTerm_le F r (N x) Cprom Csmall0 hCprom hCsmall0
                hVlo htilted_nn htilted_sum (A.pattern v)
                (-Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive τ t).2.1 u)
                (Erdos821.S2Core.permuteActive τ t))
            exact mul_nonneg (mul_nonneg (patternSup_nonneg A v) haux_nn) hMW_t_nn
    have hc_sum : (∑ π : P.Permutations (J + F.ell),
          ∑ τ : P.Permutations (J + F.ell),
            ∑ v : Fin A.patternCount,
              ∑ u : P.Aux J,
                ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                  ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ s ∈ hfin.toFinset,
                      colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s) ≤
        ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
          (A.patternMass * MW_t * P_base) := by
      calc (∑ π : P.Permutations (J + F.ell),
            ∑ τ : P.Permutations (J + F.ell),
              ∑ v : Fin A.patternCount,
                ∑ u : P.Aux J,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ s ∈ hfin.toFinset,
                        colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s)
          ≤ ∑ _π : P.Permutations (J + F.ell),
              ∑ _τ : P.Permutations (J + F.ell),
                ∑ v : Fin A.patternCount,
                  ∑ u : P.Aux J,
                    (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base :=
            Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun τ _ =>
              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => hBA_le π τ v u))))
        _ = ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * MW_t * P_base) := by
            have hu : ∀ v : Fin A.patternCount,
                (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base) =
                patternSup A v * (MW_t * P_base) := by
              intro v
              have h1 : (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * MW_t) * P_base) =
                  patternSup A v * (∑ u : P.Aux J, (A.pattern v).auxMass u) * (MW_t * P_base) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl (fun u _ => by ring)
              rw [h1, auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
            simp_rw [hu, ← Finset.sum_mul, sum_patternSup_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    calc Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
          ∑ π : P.Permutations (J + F.ell),
            ∑ τ : P.Permutations (J + F.ell),
              ∑ v : Fin A.patternCount,
                ∑ u : P.Aux J,
                  ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                    ∑ A_retr : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
                      ∑ s ∈ hfin.toFinset,
                        colSourceMapSum F r (N x) theta i A t π τ v u B A_retr s
        ≤ Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
            (((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * MW_t * P_base)) :=
          mul_le_mul_of_nonneg_left hc_sum (edgeSymmetryFactor_nonneg P (J + F.ell))
      _ = A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) *
            P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
          unfold Erdos821.S2Core.edgeSymmetryFactor
          have hcard_pos : (0 : ℝ) < (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) := by
            positivity
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
          dsimp [MW_t, P_base, Cbig]
          rw [mul_pow]
          ring
  rw [htsum_eq]
  calc ∑ s ∈ hfin.toFinset,
        P.memoryMass F J (N x) s *
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t *
          P.memoryWeight r.v s
      ≤ A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
          (Csmall ^ Fintype.card P.SmallGroup) *
          P.memoryMass F J (N x) t * P.memoryWeight r.v t := hcol_fin_le
    _ ≤ ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) *
          P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
        have hCb0 : 0 ≤ Cbig ^ Fintype.card P.BigGroup := pow_nonneg hCbig_pos.le _
        have hCs0 : 0 ≤ Csmall ^ Fintype.card P.SmallGroup := pow_nonneg hCsmall_pos.le _
        have hL10' : 0 ≤ (L x) ^ C₁ := Real.rpow_nonneg hLpos.le _
        have hL20 : 0 ≤ (L x) ^ Kbig := Real.rpow_nonneg hLpos.le _
        have hL30 : 0 ≤ (L x) ^ Ksmall := Real.rpow_nonneg hLpos.le _
        have hmid : A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) ≤
            ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) := by
          apply mul_le_mul _ hsmall_pow hCs0 (mul_nonneg hL10' hL20)
          exact mul_le_mul hA hbig_pow hCb0 hL10'
        have hmw_nn : 0 ≤ P.memoryMass F J (N x) t * P.memoryWeight r.v t :=
          mul_nonneg (memoryMass_nonneg F J (N x) hVpos htilted_nn t) (memoryWeight_nonneg r t)
        have h1 := mul_le_mul_of_nonneg_right hmid hmw_nn
        linarith [h1]
    _ = (L x) ^ (C₁ + Kbig + Ksmall) * P.memoryMass F J (N x) t * P.memoryWeight r.v t := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
theorem memoryEdgeAbsoluteTask_holds (F: FixedData) (r: MemoryParameters F) :
    MemoryEdgeAbsoluteTask F r := by
  intro m C₁
  obtain ⟨Ca_row, hrow⟩ := row_tsum_le F r m C₁
  obtain ⟨Ca_col, hcol⟩ := col_tsum_le F r m C₁
  let Ca : ℝ := max Ca_row Ca_col
  refine ⟨Ca, fun J => ?_⟩
  obtain ⟨x₀_row, hrow_J⟩ := hrow J
  obtain ⟨x₀_col, hcol_J⟩ := hcol J
  let xfact : ℝ := 10 * ((taylorTerms F).factorial : ℝ)
  let x₀ : ℝ := max (max 3 (Real.exp xfact)) (max x₀_row x₀_col)
  refine ⟨x₀, fun x hx P hP A hA theta i => ?_⟩
  have hx_base : max 3 (Real.exp xfact) ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx_base
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx_base
  have hx_rc : max x₀_row x₀_col ≤ x := le_trans (le_max_right _ _) hx
  have hx_row : x ≥ x₀_row := le_trans (le_max_left _ _) hx_rc
  have hx_col : x ≥ x₀_col := le_trans (le_max_right _ _) hx_rc
  have hL1 : 1 ≤ L x := (one_lt_L hx3).le
  have hL10 : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hCa_row : (L x) ^ Ca_row ≤ (L x) ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hCa_col : (L x) ^ Ca_col ≤ (L x) ^ Ca :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_adm hP g
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (tiltedMu_pos hL1 hP (N x) rfl hL10 g p).le
  refine ⟨fun s => ⟨row_summable F r A (N x) theta i s, ?_⟩,
    fun t => ⟨col_summable F r A (N x) theta i t, ?_⟩⟩
  · calc ∑' t, ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v t
        ≤ (L x) ^ Ca_row * P.memoryWeight r.v s := hrow_J x hx_row P hP A hA theta i s
      _ ≤ (L x) ^ Ca * P.memoryWeight r.v s :=
          mul_le_mul_of_nonneg_right hCa_row (memoryWeight_nonneg r s)
  · have hmass_nn : 0 ≤ P.memoryMass F J (N x) t :=
      memoryMass_nonneg F J (N x) hVpos htilted_nn t
    have hw_nn : 0 ≤ P.memoryWeight r.v t := memoryWeight_nonneg r t
    calc ∑' s, P.memoryMass F J (N x) s *
          ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v s
        ≤ (L x) ^ Ca_col * P.memoryMass F J (N x) t * P.memoryWeight r.v t :=
          hcol_J x hx_col P hP A hA theta i t
      _ ≤ (L x) ^ Ca * P.memoryMass F J (N x) t * P.memoryWeight r.v t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa_col hmass_nn) hw_nn
end Erdos821.P3Edge
open Erdos821.Blueprint.Graph Erdos821.S2Core Erdos821.P3Edge in
theorem Erdos821.S2Core.MemoryEdgeAbsoluteTask_proof (F: FixedData) (r: MemoryParameters F) :
    Erdos821.S2Core.MemoryEdgeAbsoluteTask F r :=
  memoryEdgeAbsoluteTask_holds F r
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {P: PrimeGroups} {F: FixedData} {J m: ℕ}
def emptyTransfer {M: ℕ} (s: P.MemoryState M): Erdos821.S2Core.TransferChoice s :=
  ⟨fun _ => ∅, ⟨fun _ => ∅,
    fun _ (i : {i : Fin M // i ∈ (∅ : Finset (Fin M))}) =>
      False.elim (Finset.notMem_empty i.val i.property)⟩⟩
theorem clean_transfer_iff {M: ℕ} {s: P.MemoryState M} (c: Erdos821.S2Core.TransferChoice s) :
    Erdos821.S2Core.transferModeAccept .clean c ↔ c = emptyTransfer s := by
  constructor
  · intro h
    rcases c with ⟨B, A, f⟩
    have hB : B = fun _ => ∅ := funext (fun g => (h g).1)
    have hA : A = fun _ => ∅ := funext (fun g => (h g).2)
    subst B A
    congr 2
    funext g i
    exact False.elim (Finset.notMem_empty i.val i.property)
  · rintro rfl
    exact fun _ => ⟨rfl, rfl⟩
theorem sum_clean_transfer {M: ℕ} (s: P.MemoryState M)
    (h : Erdos821.S2Core.TransferChoice s → Prop) (f : Erdos821.S2Core.TransferChoice s → ℂ) :
    (∑ c : Erdos821.S2Core.TransferChoice s, if h c ∧ Erdos821.S2Core.transferModeAccept .clean c then f c else 0) =
      if h (emptyTransfer s) then f (emptyTransfer s) else 0 := by
  classical
  simp_rw [clean_transfer_iff]
  rw [Finset.sum_eq_single (emptyTransfer s)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp
def cleanEdgeKernel (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) : ℂ :=
  (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) : ℂ) *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        if Erdos821.S2Core.rawEdgeValid A (A.pattern v) (Erdos821.S2Core.edgeForward i) u
            (Erdos821.S2Core.permuteActive π s) (Erdos821.S2Core.permuteActive τ t) (emptyTransfer s) then
          Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t ⟨π, τ, v, u, emptyTransfer s⟩
        else 0
theorem memoryEdgeKernel_clean (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) :
    Erdos821.S2Core.memoryEdgeKernel A n rho theta i .clean (fun _ _ _ => 1) s t =
      cleanEdgeKernel A n rho theta i s t := by
  classical
  unfold Erdos821.S2Core.memoryEdgeKernel cleanEdgeKernel
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Erdos821.S2Core.edgeChoiceValid, mul_one]
  exact sum_clean_transfer s _ _
theorem deleteMemoryIndices_empty {g: P.Group} (z: P.Memory g) :
    Erdos821.S2Core.deleteMemoryIndices z ∅ = z := by
  classical
  simp only [Erdos821.S2Core.deleteMemoryIndices, Finset.sdiff_empty]
  rw [← Multiset.map_coe, Finset.coe_toList, Fin.univ_val_map]
  unfold Erdos821.S2Core.memoryEntry
  have h (l : List (P.Particle g)) (n : ℕ) (hn : l.length = n) :
      List.ofFn (fun i : Fin n => l.get ⟨i.val, by omega⟩) = l := by
    subst n
    exact List.ofFn_get l
  rw [h z.toList z.card (Multiset.length_toList z), Multiset.coe_toList]
theorem retrievedIndices_empty {M: ℕ} (s: P.MemoryState M) (g: P.BigGroup) :
    Erdos821.S2Core.retrievedIndices (emptyTransfer s) g = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨j, _, _⟩ := Finset.mem_image.mp hi
  exact False.elim (Finset.notMem_empty j.val j.property)
theorem storedMemory_empty {M: ℕ} {g: P.Group} (a: Fin M → P.Prime g) :
    Erdos821.S2Core.storedMemory a ∅ = 0 := by simp [Erdos821.S2Core.storedMemory]
theorem rawEdgeValid_empty (A: Model F P J m) (ν: Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState (J + F.ell)) :
    Erdos821.S2Core.rawEdgeValid A ν forward u s t (emptyTransfer s) ↔
      P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
      ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
      t.1 = Erdos821.S2Core.translateSmallResidues (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u) s.1 ∧
      ∀ g : P.BigGroup,
        t.2.2 g = Erdos821.S2Core.translateMemory (Erdos821.S2Core.edgeDelta A ν forward s.2.1 u) (s.2.2 g) := by
  classical
  unfold Erdos821.S2Core.rawEdgeValid
  have hr (g : P.BigGroup) : Erdos821.S2Core.retrievedIndices (emptyTransfer s) g = ∅ :=
    retrievedIndices_empty s g
  simp only [hr]
  simp [emptyTransfer, storedMemory_empty, deleteMemoryIndices_empty, Function.Injective]
def particleTranslation (delta: ℤ) (g: P.Group): P.Particle g ≃ P.Particle g where
  toFun := Erdos821.S2Core.translateParticle delta
  invFun := Erdos821.S2Core.translateParticle (-delta)
  left_inv := by
    intro z
    rcases z with ⟨p, r⟩
    simp only [Erdos821.S2Core.translateParticle]
    congr 1
    change r + (delta : ZMod p.val) + ((-delta : ℤ) : ZMod p.val) = r
    simp
  right_inv := by
    intro z
    rcases z with ⟨p, r⟩
    simp only [Erdos821.S2Core.translateParticle]
    congr 1
    change r + ((-delta : ℤ) : ZMod p.val) + (delta : ZMod p.val) = r
    simp
theorem translateMemory_groupMass (F: FixedData) (n: ℕ) (delta: ℤ)
    (g : P.Group) (z : P.Memory g) :
    P.groupMemoryMass F n g (Erdos821.S2Core.translateMemory delta z) = P.groupMemoryMass F n g z := by
  classical
  have hinj : Function.Injective (Erdos821.S2Core.translateParticle (P := P) delta (g := g)) :=
    (particleTranslation delta g).injective
  unfold PrimeGroups.groupMemoryMass Erdos821.S2Core.translateMemory
  simp only [Multiset.map_map]
  congr 1
  rw [Multiset.toFinset_map, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro u _
    rw [Multiset.count_map_eq_count' _ _ hinj]
  · intro a _ b _ h
    exact hinj h
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
theorem normBound_mono {α: Type*} {mass: α → ℝ} {K: α → α → ℂ}
    {C D : ℝ} (hK : NormBound mass K C) (hCD : C ≤ D) : NormBound mass K D := by
  intro s t f g
  exact (hK s t f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
theorem normBound_mul_endpoints {α: Type*} {mass: α → ℝ} {K: α → α → ℂ}
    {C : ℝ} (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C) (hK : NormBound mass K C)
    (u v : α → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (hv : ∀ a, ‖v a‖ ≤ 1) :
    NormBound mass (fun a b => u a * K a b * v b) C := by
  intro s t f g
  have hf : (∑ a ∈ s, mass a * ‖star (u a) * f a‖ ^ 2) ≤
      ∑ a ∈ s, mass a * ‖f a‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_left _ (hm a)
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [norm_mul, norm_star, one_mul] using
      mul_le_mul_of_nonneg_right (hu a) (norm_nonneg (f a))
  have hg : (∑ b ∈ t, mass b * ‖v b * g b‖ ^ 2) ≤
      ∑ b ∈ t, mass b * ‖g b‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro b _
    apply mul_le_mul_of_nonneg_left _ (hm b)
    apply pow_le_pow_left₀ (norm_nonneg _) _
    simpa only [norm_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hv b) (norm_nonneg (g b))
  have h := hK s t (fun a => star (u a) * f a) (fun b => v b * g b)
  simp only [star_mul, star_star] at h
  have heq : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * (star (f a) * u a) * K a b * (v b * g b)) =
      ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * (u a * K a b * v b) * g b := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [heq] at h
  exact h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf) hC)
    (Real.sqrt_le_sqrt hg) (Real.sqrt_nonneg _)
    (mul_nonneg hC (Real.sqrt_nonneg _)))
theorem normBound_iff_univ {α: Type*} [Fintype α] (mass: α → ℝ)
    (K : α → α → ℂ) (C : ℝ) : NormBound mass K C ↔
      ∀ f g : α → ℂ,
        ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
          C * Real.sqrt (∑ a, mass a * ‖f a‖ ^ 2) *
            Real.sqrt (∑ b, mass b * ‖g b‖ ^ 2) := by
  classical
  constructor
  · intro h f g
    exact h Finset.univ Finset.univ f g
  · intro h s t f g
    have hh := h (fun a => if a ∈ s then f a else 0)
      (fun b => if b ∈ t then g b else 0)
    simpa [apply_ite, ite_pow, mul_ite, ite_mul, Finset.sum_ite_mem, Finset.univ_inter] using hh
theorem sum_fibre_forms_bound {α β: Type*} [Fintype α] [Fintype β]
    (mass : α → ℝ) (K : β → α → α → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hK : ∀ j, NormBound mass (K j) C) (f g : β → α → ℂ) :
    ‖∑ j, ∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ ≤
      C * Real.sqrt (∑ j, ∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ j, ∑ b, mass b * ‖g j b‖ ^ 2) := by
  have hf (j : β) : 0 ≤ ∑ a, mass a * ‖f j a‖ ^ 2 :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (hm a) (sq_nonneg _))
  have hg (j : β) : 0 ≤ ∑ b, mass b * ‖g j b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => mul_nonneg (hm b) (sq_nonneg _))
  calc
    _ ≤ ∑ j, ‖∑ a, ∑ b, (mass a : ℂ) * star (f j a) * K j a b * g j b‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j, C * Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact hK j Finset.univ Finset.univ (f j) (g j)
    _ = C * ∑ j, Real.sqrt (∑ a, mass a * ‖f j a‖ ^ 2) *
        Real.sqrt (∑ b, mass b * ‖g j b‖ ^ 2) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg) hC
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {P: PrimeGroups} {F: FixedData}
def pendingDamping {M: ℕ} (rho: ℝ) (s: P.MemoryState M): ℝ :=
  rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (s.2.2 g)).card)
theorem pendingDamping_nonneg {M: ℕ} (r: MemoryParameters F) (s: P.MemoryState M) :
    0 ≤ pendingDamping r.rho s := pow_nonneg r.rho_pos.le _
theorem pendingDamping_le_one {M: ℕ} (r: MemoryParameters F) (s: P.MemoryState M) :
    pendingDamping r.rho s ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le
theorem rawEdgeWeight_rho {J m: ℕ} (A: Model F P J m) (n: ℕ) (rho: ℝ)
    (ν : Pattern P J F.ell m) (u : P.Aux J)
    (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.TransferChoice s) :
    Erdos821.S2Core.rawEdgeWeight A n rho ν u s t c =
      pendingDamping rho s * Erdos821.S2Core.rawEdgeWeight A n 1 ν u s t c * pendingDamping rho t := by
  simp only [Erdos821.S2Core.rawEdgeWeight, one_pow, mul_one, pendingDamping, pow_add]
  ring
theorem edgeChoiceCoefficient_rho {J m: ℕ} (A: Model F P J m) (n: ℕ)
    (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) :
    Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c =
      (pendingDamping rho s : ℂ) * Erdos821.S2Core.edgeChoiceCoefficient A n 1 theta i s t c *
        (pendingDamping rho t : ℂ) := by
  simp only [Erdos821.S2Core.edgeChoiceCoefficient]
  rw [rawEdgeWeight_rho A n rho (A.pattern c.2.2.1) c.2.2.2.1
    (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2]
  simp only [Complex.ofReal_mul]
  change ((pendingDamping rho s : ℂ) * _ * (pendingDamping rho t : ℂ)) * _ * _ = _
  ring
theorem memoryEdgeKernel_rho {J m: ℕ} (A: Model F P J m) (n: ℕ)
    (rho theta : ℝ) (i : Fin n) (mode : Erdos821.S2Core.TransferMode)
    (phi : (s t : P.MemoryState (J + F.ell)) → Erdos821.S2Core.EdgeChoice A s → ℂ)
    (s t : P.MemoryState (J + F.ell)) :
    Erdos821.S2Core.memoryEdgeKernel A n rho theta i mode phi s t =
      (pendingDamping rho s : ℂ) * Erdos821.S2Core.memoryEdgeKernel A n 1 theta i mode phi s t *
        (pendingDamping rho t : ℂ) := by
  classical
  have hc (c : Erdos821.S2Core.EdgeChoice A s) :
      (if Erdos821.S2Core.edgeChoiceValid A mode i s t c then
        Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0) =
      (pendingDamping rho s : ℂ) *
        (if Erdos821.S2Core.edgeChoiceValid A mode i s t c then
          Erdos821.S2Core.edgeChoiceCoefficient A n 1 theta i s t c * phi s t c else 0) *
        (pendingDamping rho t : ℂ) := by
    by_cases h : Erdos821.S2Core.edgeChoiceValid A mode i s t c
    · rw [ite_eq_left h, ite_eq_left h, edgeChoiceCoefficient_rho]
      ring
    · simp only [ite_eq_right h, mul_zero, zero_mul]
  simp only [Erdos821.S2Core.memoryEdgeKernel]
  simp_rw [hc]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
theorem memoryMass_nonneg (J n: ℕ)
    (hV : ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (s : P.MemoryState (J + F.ell)) : 0 ≤ P.memoryMass F J n s := by
  classical
  have ht (g : P.BigGroup) (p : P.Prime g.val) : 0 ≤ tiltedMu F P n g.val p := by
    unfold tiltedMu
    apply inv_nonneg.mpr
    exact (mul_pos (mul_pos (hV g.val)
      (by exact_mod_cast (P.prime g.val p.val p.property).pos)) (hb g p)).le
  have hg (g : P.BigGroup) : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) := by
    unfold PrimeGroups.groupMemoryMass
    apply div_nonneg
    · apply Multiset.prod_nonneg
      intro z hz
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hz
      exact ht g p.1
    · positivity
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
      · exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => ht g _))
    · exact Finset.prod_nonneg (fun g _ => hg g)
  · exact le_refl 0
end Erdos821.P3Clean
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Clean
open Erdos821.Blueprint.Graph
variable {P: PrimeGroups} {g: P.Group}
def smallPrefixFibre (J ell: ℕ) (y: (p: P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) : Finset (Fin (J + ell) → P.Prime g) :=
  Finset.univ.filter (fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j : Fin J, a (Fin.castAdd ell j) = d j)
theorem smallPrefixFibre_nonempty (J ell: ℕ) (y: (p: P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (h : (smallPrefixFibre J ell y d).Nonempty) :
    Function.Injective d ∧ (∀ j, y (d j) = 0) ∧
      J + ell ≤ (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨hinj, hzero, hprefix⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val (hinj ((hprefix i).trans (hij.trans (hprefix j).symm)))
    exact hh
  · intro j
    rw [← hprefix j]
    exact hzero _
  · have hcard : (Finset.univ.image a).card = J + ell := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩
theorem smallPrefixFibre_card (J ell: ℕ) (y: (p: P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (hd : Function.Injective d) (hy : ∀ j, y (d j) = 0) :
    (smallPrefixFibre J ell y d).card ≤
      ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card - J).descFactorial ell := by
  classical
  let Z := Finset.univ.filter (fun p : P.Prime g => y p = 0)
  let D := Finset.univ.image d
  let B := Z \ D
  have hDZ : D ⊆ Z := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩
  have hD : D.card = J := by
    rw [Finset.card_image_of_injective _ hd]
    simp
  have hB : B.card = Z.card - J := by
    rw [Finset.card_sdiff_of_subset hDZ, hD]
  let suffix : {a // a ∈ smallPrefixFibre J ell y d} → (Fin ell ↪ {p // p ∈ B}) :=
    fun a => {
      toFun := fun i => ⟨a.val (Fin.natAdd J i), by
        obtain ⟨ha, hzero, hprefix⟩ := (Finset.mem_filter.mp a.property).2
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
        intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        have heq : Fin.castAdd ell j = Fin.natAdd J i := ha ((hprefix j).trans hj)
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega⟩
      inj' := by
        intro i j hij
        obtain ⟨ha, _, _⟩ := (Finset.mem_filter.mp a.property).2
        have hh := ha (congrArg Subtype.val hij)
        apply Fin.ext
        have hv := congrArg Fin.val hh
        simp only [Fin.val_natAdd] at hv
        omega
    }
  have hinj : Function.Injective suffix := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have ha := ((Finset.mem_filter.mp a.property).2).2.2 j
      have hb := ((Finset.mem_filter.mp b.property).2).2.2 j
      exact ha.trans hb.symm
    · exact congrArg Subtype.val (congrArg (fun f : Fin ell ↪ {p // p ∈ B} => f j) hab)
  have hc := Fintype.card_le_of_injective suffix hinj
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hB] using hc
end Erdos821.P3Clean
end
end

section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
theorem dyadicBump_nonneg (y: ℝ): 0 ≤ dyadicBump y := by
  unfold dyadicBump
  rcases le_or_gt 0 y with hy | hy
  · exact sub_nonneg.2 (smoothTransition.monotone (by linarith))
  · rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
theorem dyadicBump_le_one (y: ℝ): dyadicBump y ≤ 1 := by
  unfold dyadicBump
  linarith [smoothTransition.le_one (y - 1), smoothTransition.nonneg (y / 2 - 1)]
theorem lt_of_dyadicBump_ne_zero {y: ℝ} (h: dyadicBump y ≠ 0): 1 < y ∧ y < 4 := by
  unfold dyadicBump at h
  constructor
  · by_contra hy
    rw [not_lt] at hy
    rw [smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero] at h
    exact h rfl
  · by_contra hy
    rw [not_lt] at hy
    rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self] at h
    exact h rfl
theorem sum_dyadicBump (b: ℝ) (J: ℕ) :
    ∑ j ∈ range J, dyadicBump (b / 2 ^ j) =
      smoothTransition (b - 1) - smoothTransition (b / 2 ^ J - 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, dyadicBump, pow_succ, div_div]
    ring
theorem sum_dyadicBump_eq_one {b: ℝ} {J: ℕ} (hb: 2 ≤ b) (hbJ: b ≤ 2 ^ J) :
    ∑ j ∈ range J, dyadicBump (b / 2 ^ j) = 1 := by
  rw [sum_dyadicBump, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos, sub_zero]
  rw [sub_nonpos, div_le_one (by positivity)]
  exact hbJ
end Erdos408.OneSided
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
