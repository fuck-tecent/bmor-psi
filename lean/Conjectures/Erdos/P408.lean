import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit14
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit58
import Conjectures.Erdos.P408.Unit59
import Conjectures.Erdos.P408.Unit60
import Conjectures.Erdos.P408.Unit61
import Conjectures.Erdos.P408.Unit62
import Conjectures.Erdos.P408.Unit63
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Real.Lemmas

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} {J: ℕ}
variable [Fintype ι] [DecidableEq ι]
lemma sum_Icc_eq_sum_mul {R: Type*} [AddCommMonoid R] {D N: ℕ} (hD: 0 < D) (f: ℕ → R)
    (hf : ∀ n, f n ≠ 0 → D ∣ n) :
    ∑ n ∈ Icc 1 N, f n = ∑ w ∈ Icc 1 N, if D * w ≤ N then f (D * w) else 0 := by
  symm
  rw [← sum_filter, ← sum_image fun w₁ _ w₂ _ h => Nat.eq_of_mul_eq_mul_left hD h]
  refine sum_subset (fun n hn => ?_) fun n hn hn' => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hn
    obtain ⟨hw, hwN⟩ := mem_filter.1 hw
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hD.ne' (by
      have := (mem_Icc.1 hw).1; omega)), hwN⟩
  · by_contra h
    obtain ⟨w, rfl⟩ := hf _ h
    refine hn' (mem_image.2 ⟨w, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, (mem_Icc.1 hn).2⟩, rfl⟩)
    · have := (mem_Icc.1 hn).1
      rcases Nat.eq_zero_or_pos w with hw | hw
      · rw [hw, mul_zero] at this
        omega
      · exact hw
    · exact (Nat.le_mul_of_pos_left w hD).trans (mem_Icc.1 hn).2
noncomputable def physValue (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    ℂ :=
  ((∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
      (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
      (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) * K p p' a *
    ((Ψ (n / (x * edgeProduct C p a)) / n * F n * G (n + edgeProduct C p a) *
      q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
      q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) - (J + 1) * Fintype.card ι) : ℝ) : ℂ)
noncomputable def physSum (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x ^ 2⌋₊, ∑ p ∈ physicalLists P (J + 1) n, ∑ a ∈ auxLabels P C,
    ∑ p' ∈ (physicalLists P (J + 1) (n + edgeProduct C p a)).filter (fun p' =>
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j),
      physValue x q₀ P C K F G Ψ n p p' a
def PhysCond (C: ι → Finset (Fin J)) (n: ℕ) (p p' : ι → Fin (J + 1) → ℕ)
    (a : ι → Fin J → ℕ) : Prop :=
  (∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n) ∧
    (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
    ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
      ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j
open Classical in
noncomputable def physTerm (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    ℂ :=
  if PhysCond C n p p' a then physValue x q₀ P C K F G Ψ n p p' a else 0
lemma physSum_eq_sum_allLists (x q₀: ℝ) (P: ι → Finset ℕ) (C: ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) :
    physSum x q₀ P C K F G Ψ =
      ∑ n ∈ Icc 1 ⌊x ^ 2⌋₊, ∑ p ∈ allLists P (J + 1), ∑ a ∈ auxLabels P C,
        ∑ p' ∈ allLists P (J + 1), physTerm x q₀ P C K F G Ψ n p p' a := by
  unfold physSum physicalLists allLists
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : ∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun a _ => ?_
    rw [filter_filter, sum_filter]
    refine sum_congr rfl fun p' _ => ?_
    unfold physTerm PhysCond
    by_cases hp' : (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j
    · rw [ite_eq_left hp', ite_eq_left ⟨hp, hp'⟩]
    · rw [ite_eq_right hp', ite_eq_right fun h => hp' h.2]
  · rw [ite_eq_right hp]
    exact (sum_eq_zero fun a _ => sum_eq_zero fun p' _ =>
      ite_eq_right fun h => hp h.1).symm
theorem physSum_eq_sum_strip (x q₀: ℝ) {P: ι → Finset ℕ}
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime) (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h))
    (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) :
    physSum x q₀ P C K F G Ψ =
      ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C), ∑ l ∈ unsharedLists P C,
        ∑ l' ∈ unsharedLists P C, ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊,
          if sharedProduct C s * w ≤ ⌊x ^ 2⌋₊ then
            physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l) (merge C s l') a
          else 0 := by
  set T := physTerm x q₀ P C K F G Ψ
  rw [physSum_eq_sum_allLists, sum_comm]
  rw [sum_congr rfl fun p _ => sum_comm]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun a _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_allLists_eq P C]
  refine sum_congr rfl fun s hs => sum_congr rfl fun l _ => ?_
  rw [sum_allLists_eq P C, sum_eq_single_of_mem s hs]
  · refine sum_congr rfl fun l' _ => ?_
    refine sum_Icc_eq_sum_mul (sharedProduct_pos hprime hs) _ fun n hn => ?_
    have hc : PhysCond C n (merge C s l) (merge C s l') a := by
      by_contra hc
      exact hn (ite_eq_right hc)
    refine sharedProduct_dvd hprime hdisj hs (fun g i hi j hj hij => ?_) fun g i hi => ?_
    · have hi' : i ∉ C g := by simpa [sharedSlots] using hi
      have hj' : j ∉ C g := by simpa [sharedSlots] using hj
      have := (hc.1 g).1 (a₁ := i.castSucc) (a₂ := j.castSucc)
        (by rw [merge_castSucc_of_notMem hi', merge_castSucc_of_notMem hj']; exact hij)
      exact Fin.castSucc_injective _ this
    · have hi' : i ∉ C g := by simpa [sharedSlots] using hi
      have := (hc.1 g).2 i.castSucc
      rwa [merge_castSucc_of_notMem hi'] at this
  · intro s' hs' hne
    refine sum_eq_zero fun l' _ => sum_eq_zero fun n _ => ite_eq_right fun hc => hne ?_
    exact eq_of_merge_castSucc hs hs' fun g i hi => (hc.2.2 g).1 i hi
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} [Fintype ι] [DecidableEq ι] {J: ℕ}
noncomputable def slotMass (P : ι → Finset ℕ) (S : ι → Finset (Fin J)) (g : ι) (i : Fin J)
    (v : ℕ) : ℝ :=
  if i ∈ S g then (harmonicMass (P g) * v)⁻¹ else 1
omit [DecidableEq ι] in
lemma labelMass_eq_prod (P: ι → Finset ℕ) (S: ι → Finset (Fin J)) (a: ι → Fin J → ℕ) :
    labelMass P S a = ∏ g, ∏ i, slotMass P S g i (a g i) := by
  unfold labelMass slotMass
  exact prod_congr rfl fun g _ => (Fintype.prod_ite_mem (S g) _).symm
lemma sum_auxLabels_prod (P: ι → Finset ℕ) (S: ι → Finset (Fin J))
    (f : ι → Fin J → ℕ → ℝ) :
    ∑ a ∈ auxLabels P S, ∏ g, ∏ i, f g i (a g i) =
      ∏ g, ∏ i, ∑ v ∈ (if i ∈ S g then P g else {1}), f g i v := by
  unfold auxLabels
  calc _ = ∏ g, ∑ y ∈ Fintype.piFinset (fun i => if i ∈ S g then P g else {1}),
        ∏ i, f g i (y i) := (prod_univ_sum _ _).symm
    _ = _ := prod_congr rfl fun g _ => (prod_univ_sum _ _).symm
omit [Fintype ι] [DecidableEq ι] in
lemma sum_slotMass {P: ι → Finset ℕ} (hV: ∀ g, harmonicMass (P g) ≠ 0)
    (S : ι → Finset (Fin J)) (g : ι) (i : Fin J) :
    ∑ v ∈ (if i ∈ S g then P g else {1}), slotMass P S g i v = 1 := by
  unfold slotMass
  by_cases hi : i ∈ S g
  · simp only [hi, ite_true, mul_inv]
    rw [← mul_sum]
    have h : ∑ p ∈ P g, (p : ℝ)⁻¹ = harmonicMass (P g) := by simp [harmonicMass]
    rw [h]
    exact inv_mul_cancel₀ (hV g)
  · simp [hi]
lemma sum_labelMass_mul_prod_ite {P: ι → Finset ℕ} (hV: ∀ g, harmonicMass (P g) ≠ 0)
    (S : ι → Finset (Fin J)) {g₀ : ι} {R : Finset (Fin J)} (hR : R ⊆ S g₀) {p : ℕ}
    (hp : p ∈ P g₀) :
    ∑ a ∈ auxLabels P S, labelMass P S a * ∏ i ∈ R, (if a g₀ i = p then 1 else 0) =
      (harmonicMass (P g₀) * p)⁻¹ ^ R.card := by
  set e : ι → Fin J → ℕ → ℝ := fun g i v =>
    if g = g₀ ∧ i ∈ R then (if v = p then 1 else 0) else 1
  have hprod : ∀ a : ι → Fin J → ℕ,
      ∏ i ∈ R, (if a g₀ i = p then (1 : ℝ) else 0) = ∏ g, ∏ i, e g i (a g i) := by
    intro a
    rw [Fintype.prod_eq_single g₀ fun g hg => prod_eq_one fun i _ => by simp [e, hg]]
    rw [← Fintype.prod_ite_mem R]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ R <;> simp [e, hi]
  simp_rw [hprod, labelMass_eq_prod, ← prod_mul_distrib]
  rw [sum_auxLabels_prod P S fun g i v => slotMass P S g i v * e g i v]
  rw [Fintype.prod_eq_single g₀ fun g hg => prod_eq_one fun i _ => by
    simp only [e, hg, false_and, ite_false, mul_one]; exact sum_slotMass hV S g i]
  rw [← prod_const, ← Fintype.prod_ite_mem R]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · simp only [hi, ite_true, e, and_self, mul_ite, mul_one, mul_zero]
    rw [ite_eq_left (hR hi), sum_ite_eq' (P g₀) p, ite_eq_left hp, slotMass, ite_eq_left (hR hi)]
  · simp only [hi, ite_false, e, and_false, mul_one]
    exact sum_slotMass hV S g₀ i
lemma sum_labelMass_mul_ite {P: ι → Finset ℕ} (hV: ∀ g, harmonicMass (P g) ≠ 0)
    (S : ι → Finset (Fin J)) {g₀ : ι} {i₀ : Fin J} (hi₀ : i₀ ∈ S g₀) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ a ∈ auxLabels P S, labelMass P S a * (if Q (a g₀ i₀) then 1 else 0) =
      ∑ p ∈ (P g₀).filter Q, (harmonicMass (P g₀) * p)⁻¹ := by
  have hsplit : ∀ a ∈ auxLabels P S, (if Q (a g₀ i₀) then (1 : ℝ) else 0) =
      ∑ p ∈ (P g₀).filter Q, ∏ i ∈ {i₀}, (if a g₀ i = p then 1 else 0) := by
    intro a ha
    have hmem : a g₀ i₀ ∈ P g₀ := by
      have := mem_auxLabels.1 ha g₀ i₀
      rwa [ite_eq_left hi₀] at this
    simp only [prod_singleton]
    rw [sum_ite_eq]
    by_cases hQ : Q (a g₀ i₀)
    · rw [ite_eq_left hQ, ite_eq_left (mem_filter.2 ⟨hmem, hQ⟩)]
    · rw [ite_eq_right hQ, ite_eq_right fun h => hQ (mem_filter.1 h).2]
  rw [sum_congr rfl fun a ha => by rw [hsplit a ha], sum_congr rfl fun a _ => mul_sum _ _ _,
    sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_labelMass_mul_prod_ite hV S (singleton_subset_iff.2 hi₀) (mem_filter.1 hp).1,
    card_singleton, pow_one]
lemma sum_labelMass_mul_ite_eq {P: ι → Finset ℕ} (hV: ∀ g, harmonicMass (P g) ≠ 0)
    (S : ι → Finset (Fin J)) {g₀ : ι} {i₀ j₀ : Fin J} (hi₀ : i₀ ∈ S g₀) (hj₀ : j₀ ∈ S g₀)
    (hij : i₀ ≠ j₀) :
    ∑ a ∈ auxLabels P S, labelMass P S a * (if a g₀ i₀ = a g₀ j₀ then 1 else 0) =
      ∑ p ∈ P g₀, (harmonicMass (P g₀) * p)⁻¹ ^ 2 := by
  have hsplit : ∀ a ∈ auxLabels P S, (if a g₀ i₀ = a g₀ j₀ then (1 : ℝ) else 0) =
      ∑ p ∈ P g₀, ∏ i ∈ {i₀, j₀}, (if a g₀ i = p then 1 else 0) := by
    intro a ha
    have hmem : a g₀ j₀ ∈ P g₀ := by
      have := mem_auxLabels.1 ha g₀ j₀
      rwa [ite_eq_left hj₀] at this
    simp only [prod_pair hij, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left hmem]
  rw [sum_congr rfl fun a ha => by rw [hsplit a ha], sum_congr rfl fun a _ => mul_sum _ _ _,
    sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_labelMass_mul_prod_ite hV S (by
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hi₀
    · rw [mem_singleton.1 hi]; exact hj₀) hp, card_pair hij]
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} [Fintype ι] [DecidableEq ι] {J: ℕ}
noncomputable def listDamping (P : ι → Finset ℕ) (q₀ : ℝ) (C : ι → Finset (Fin J)) (n : ℕ) :
    ℝ :=
  q₀ ^ ((groupPrimeCount P n : ℤ) - ∑ g, ((unsharedSlots C g).card : ℤ)) *
    ∏ g, (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card
noncomputable def stripSum (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) : ℂ :=
  ∑ a ∈ auxLabels P C, (labelMass P C a : ℂ) *
    ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊,
      ((Ψ (w / (x * slotProduct C a)) / w * F w * G (w + slotProduct C a) *
          (listDamping P q₀ C w * listDamping P q₀ C (w + slotProduct C a)) : ℝ) : ℂ) *
        ∑ l ∈ slotLists P (unsharedSlots C) w,
          ∑ l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a), K l l' a
open Classical in
noncomputable def stripTerm (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (a s : ι → Fin J → ℕ) (l l' : ι → Fin (J + 1) → ℕ) (w : ℕ) :
    ℂ :=
  ((labelMass P (sharedSlots C) s * labelMass P C a *
      (Ψ (w / (x * slotProduct C a)) / w * F w * G (w + slotProduct C a) *
        (listDamping P q₀ C w * listDamping P q₀ C (w + slotProduct C a))) : ℝ) : ℂ) *
    if l ∈ slotLists P (unsharedSlots C) w ∧
        l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) then K l l' a else 0
lemma slotLists_eq_filter (P: ι → Finset ℕ) (C: ι → Finset (Fin J)) (n: ℕ) :
    slotLists P (unsharedSlots C) n = (unsharedLists P C).filter fun l =>
      ∀ g, Set.InjOn (l g) (unsharedSlots C g) ∧ ∀ j ∈ unsharedSlots C g, l g j ∣ n :=
  rfl
lemma slotLists_subset (P: ι → Finset ℕ) (C: ι → Finset (Fin J)) (n: ℕ) :
    slotLists P (unsharedSlots C) n ⊆ unsharedLists P C :=
  filter_subset _ _
lemma stripSum_eq_sum (x q₀: ℝ) {P: ι → Finset ℕ} (hV: ∀ g, harmonicMass (P g) ≠ 0)
    (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) :
    stripSum x q₀ P C K F G Ψ =
      ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C), ∑ l ∈ unsharedLists P C,
        ∑ l' ∈ unsharedLists P C, ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊,
          stripTerm x q₀ P C K F G Ψ a s l l' w := by
  unfold stripSum
  refine sum_congr rfl fun a _ => ?_
  set X : ℕ → ℝ := fun w => Ψ (w / (x * slotProduct C a)) / w * F w *
    G (w + slotProduct C a) *
    (listDamping P q₀ C w * listDamping P q₀ C (w + slotProduct C a))
  have hterm : ∀ s l l' w, stripTerm x q₀ P C K F G Ψ a s l l' w =
      (labelMass P (sharedSlots C) s : ℂ) * ((labelMass P C a : ℂ) * ((X w : ℝ) : ℂ) *
        if l ∈ slotLists P (unsharedSlots C) w ∧
          l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) then K l l' a else 0) := by
    intro s l l' w
    rw [stripTerm]
    simp only [X, Complex.ofReal_mul]
    ring
  calc _ = ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊, (labelMass P C a : ℂ) * ((X w : ℝ) : ℂ) *
        ∑ l ∈ slotLists P (unsharedSlots C) w,
          ∑ l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a), K l l' a := by
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by ring
    _ = ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊, ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
        (labelMass P C a : ℂ) * ((X w : ℝ) : ℂ) *
          if l ∈ slotLists P (unsharedSlots C) w ∧
            l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) then K l l' a else 0 := by
        refine sum_congr rfl fun w _ => ?_
        simp_rw [← mul_sum]
        congr 1
        symm
        simp_rw [ite_and, sum_ite_irrel, sum_const_zero]
        rw [sum_ite_mem, inter_eq_right.2 (slotLists_subset P C _)]
        refine sum_congr rfl fun l _ => ?_
        rw [sum_ite_mem, inter_eq_right.2 (slotLists_subset P C _)]
    _ = ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C, ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊,
        (labelMass P C a : ℂ) * ((X w : ℝ) : ℂ) *
          if l ∈ slotLists P (unsharedSlots C) w ∧
            l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) then K l l' a else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_comm
    _ = ∑ s ∈ auxLabels P (sharedSlots C), (labelMass P (sharedSlots C) s : ℂ) *
        ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C, ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊,
          (labelMass P C a : ℂ) * ((X w : ℝ) : ℂ) *
            if l ∈ slotLists P (unsharedSlots C) w ∧
              l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) then K l l' a else 0 := by
        rw [← sum_mul, ← Complex.ofReal_sum, sum_labelMass hV, Complex.ofReal_one, one_mul]
    _ = _ := by
        simp_rw [mul_sum, hterm]
lemma dvd_sharedProduct_iff {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) {g : ι} {p : ℕ}
    (hp : p ∈ P g) : p ∣ sharedProduct C s ↔ ∃ i ∈ sharedSlots C g, s g i = p := by
  have hpp := hprime g p hp
  constructor
  · intro h
    obtain ⟨g', -, hg'⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 h
    obtain ⟨i, hi, hi'⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hg'
    have hsi : s g' i ∈ P g' :=
      mem_of_mem_sharedLabels hs (by simpa [sharedSlots] using hi)
    have heq : p = s g' i :=
      (Nat.prime_dvd_prime_iff_eq hpp (hprime g' _ hsi)).1 hi'
    obtain rfl : g = g' := by
      by_contra hne
      exact disjoint_left.1 (hdisj g g' hne) hp (heq ▸ hsi)
    exact ⟨i, hi, heq.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact (dvd_prod_of_mem _ hi).trans (dvd_prod_of_mem (fun g => ∏ i ∈ sharedSlots C g, s g i)
      (mem_univ g))
lemma primeCount_sharedProduct_mul {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (hinj : ∀ g, Set.InjOn (s g) (sharedSlots C g)) {m : ℕ}
    (hm : ∀ g, ∀ i ∈ sharedSlots C g, ¬ s g i ∣ m) (g : ι) :
    primeCount (P g) (sharedProduct C s * m) = (sharedSlots C g).card + primeCount (P g) m := by
  unfold primeCount
  have hsplit : (P g).filter (· ∣ sharedProduct C s * m) =
      (sharedSlots C g).image (s g) ∪ (P g).filter (· ∣ m) := by
    ext p
    simp only [mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨hp, hdvd⟩
      rcases (Nat.Prime.dvd_mul (hprime g p hp)).1 hdvd with h | h
      · exact Or.inl ((dvd_sharedProduct_iff hprime hdisj hs hp).1 h)
      · exact Or.inr ⟨hp, h⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨hp, h⟩)
      · have hsi : s g i ∈ P g :=
          mem_of_mem_sharedLabels hs (by simpa [sharedSlots] using hi)
        exact ⟨hsi, ((dvd_sharedProduct_iff hprime hdisj hs hsi).2 ⟨i, hi, rfl⟩).mul_right m⟩
      · exact ⟨hp, h.mul_left _⟩
  rw [hsplit, card_union_of_disjoint, card_image_of_injOn (hinj g)]
  rw [disjoint_left]
  rintro p hp hp'
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
  exact hm g i hi (mem_filter.1 hp').2
lemma groupPrimeCount_sharedProduct_mul {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (hinj : ∀ g, Set.InjOn (s g) (sharedSlots C g)) {m : ℕ}
    (hm : ∀ g, ∀ i ∈ sharedSlots C g, ¬ s g i ∣ m) :
    groupPrimeCount P (sharedProduct C s * m) =
      ∑ g, (sharedSlots C g).card + groupPrimeCount P m := by
  unfold groupPrimeCount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun g _ => primeCount_sharedProduct_mul hprime hdisj hs hinj hm g
omit [Fintype ι] [DecidableEq ι] in
lemma card_sharedSlots_add (C: ι → Finset (Fin J)) (g: ι) :
    (sharedSlots C g).card + (unsharedSlots C g).card = J + 1 := by
  have h₁ : (sharedSlots C g).card = J - (C g).card := by
    rw [sharedSlots, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have h₂ : (C g).card ≤ J := by
    simpa using card_le_univ (C g)
  rw [h₁, card_unsharedSlots]
  omega
omit [DecidableEq ι] in
lemma edgeProduct_merge (C: ι → Finset (Fin J)) (s: ι → Fin J → ℕ)
    (l : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    edgeProduct C (merge C s l) a = sharedProduct C s * slotProduct C a := by
  unfold edgeProduct sharedProduct slotProduct
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun g _ => ?_
  have h : ∀ i, (if i ∈ C g then a g i else merge C s l g i.castSucc) =
      if i ∈ C g then a g i else s g i := fun i => by
    by_cases hi : i ∈ C g
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi, merge_castSucc_of_notMem hi]
  simp_rw [h]
  rw [prod_ite, mul_comm]
  congr 1
  · refine prod_congr ?_ fun _ _ => rfl
    ext i
    simp [sharedSlots]
  · refine prod_congr ?_ fun _ _ => rfl
    ext i
    simp
lemma unshared_of_physical {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) {l : ι → Fin (J + 1) → ℕ}
    (hl : l ∈ unsharedLists P C) {m : ℕ}
    (h : ∀ g, Function.Injective (merge C s l g) ∧ ∀ j, merge C s l g j ∣ sharedProduct C s * m)
    (g : ι) : Set.InjOn (l g) (unsharedSlots C g) ∧ ∀ j ∈ unsharedSlots C g, l g j ∣ m := by
  refine ⟨fun j₁ hj₁ j₂ hj₂ he => (h g).1 ?_, fun j hj => ?_⟩
  · rwa [merge_of_mem hj₁, merge_of_mem hj₂]
  · have hlj := mem_of_mem_unsharedLists hl hj
    have hdvd := (h g).2 j
    rw [merge_of_mem hj] at hdvd
    rcases (Nat.Prime.dvd_mul (hprime g _ hlj)).1 hdvd with h' | h'
    · obtain ⟨i, hi, hsi⟩ := (dvd_sharedProduct_iff hprime hdisj hs hlj).1 h'
      have hi' : i ∉ C g := by simpa [sharedSlots] using hi
      have := (h g).1 (a₁ := i.castSucc) (a₂ := j)
        (by rw [merge_castSucc_of_notMem hi', merge_of_mem hj, hsi])
      exact absurd (this ▸ hj) fun h'' => hi' (castSucc_mem_unsharedSlots.1 h'')
    · exact h'
omit [DecidableEq ι] in
lemma physical_of_unshared {C: ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hinj : ∀ g, Set.InjOn (s g) (sharedSlots C g))
    {l : ι → Fin (J + 1) → ℕ} {m : ℕ} (hm : ∀ g, ∀ i ∈ sharedSlots C g, ¬ s g i ∣ m)
    (hl : ∀ g, Set.InjOn (l g) (unsharedSlots C g) ∧ ∀ j ∈ unsharedSlots C g, l g j ∣ m)
    (g : ι) :
    Function.Injective (merge C s l g) ∧ ∀ j, merge C s l g j ∣ sharedProduct C s * m := by
  have hsh : ∀ {i}, i ∉ C g → i ∈ sharedSlots C g := fun hi => by simpa [sharedSlots] using hi
  constructor
  · intro j₁ j₂ he
    by_cases hj₁ : j₁ ∈ unsharedSlots C g <;> by_cases hj₂ : j₂ ∈ unsharedSlots C g
    · rw [merge_of_mem hj₁, merge_of_mem hj₂] at he
      exact (hl g).1 hj₁ hj₂ he
    · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj₂
      rw [merge_of_mem hj₁, merge_castSucc_of_notMem hi] at he
      exact absurd (he ▸ (hl g).2 j₁ hj₁) (hm g i (hsh hi))
    · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj₁
      rw [merge_of_mem hj₂, merge_castSucc_of_notMem hi] at he
      exact absurd (he ▸ (hl g).2 j₂ hj₂) (hm g i (hsh hi))
    · obtain ⟨i₁, hi₁, rfl⟩ := exists_castSucc_of_notMem hj₁
      obtain ⟨i₂, hi₂, rfl⟩ := exists_castSucc_of_notMem hj₂
      rw [merge_castSucc_of_notMem hi₁, merge_castSucc_of_notMem hi₂] at he
      rw [hinj g (hsh hi₁) (hsh hi₂) he]
  · intro j
    by_cases hj : j ∈ unsharedSlots C g
    · rw [merge_of_mem hj]
      exact ((hl g).2 j hj).mul_left _
    · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj
      rw [merge_castSucc_of_notMem hi]
      exact ((dvd_prod_of_mem _ (hsh hi)).trans
        (dvd_prod_of_mem (fun g => ∏ i ∈ sharedSlots C g, s g i) (mem_univ g))).mul_right m
def Clean (C: ι → Finset (Fin J)) (a s: ι → Fin J → ℕ) (w: ℕ): Prop :=
  (∀ g, Set.InjOn (s g) (sharedSlots C g)) ∧
    (∀ g, ∀ i ∈ sharedSlots C g, ¬ s g i ∣ w ∧ ¬ s g i ∣ w + slotProduct C a) ∧
    (∀ g, ∀ i ∈ C g, ∀ i' ∈ sharedSlots C g, a g i ≠ s g i') ∧
    ∀ g, ∀ i ∈ C g, ¬ a g i ∣ w
lemma physCond_merge_iff {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {a s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    {l l' : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) (hl' : l' ∈ unsharedLists P C)
    {w : ℕ} (hc : Clean C a s w) :
    PhysCond C (sharedProduct C s * w) (merge C s l) (merge C s l') a ↔
      l ∈ slotLists P (unsharedSlots C) w ∧
        l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) := by
  obtain ⟨hinj, hsw, has, haw⟩ := hc
  have hE : sharedProduct C s * w + edgeProduct C (merge C s l) a =
      sharedProduct C s * (w + slotProduct C a) := by
    rw [edgeProduct_merge, mul_add]
  simp only [slotLists_eq_filter, mem_filter, PhysCond, hE]
  constructor
  · rintro ⟨h₁, h₂, -⟩
    exact ⟨⟨hl, unshared_of_physical hprime hdisj hs hl h₁⟩,
      ⟨hl', unshared_of_physical hprime hdisj hs hl' h₂⟩⟩
  · rintro ⟨⟨-, h₁⟩, ⟨-, h₂⟩⟩
    refine ⟨physical_of_unshared hinj (fun g i hi => (hsw g i hi).1) h₁,
      physical_of_unshared hinj (fun g i hi => (hsw g i hi).2) h₂, fun g => ⟨fun i hi => ?_,
      fun i hi j => ?_⟩⟩
    · rw [merge_castSucc_of_notMem hi, merge_castSucc_of_notMem hi]
    · have hsh : ∀ {i}, i ∉ C g → i ∈ sharedSlots C g := fun hi => by
        simpa [sharedSlots] using hi
      by_cases hj : j ∈ unsharedSlots C g
      · rw [merge_of_mem hj, merge_of_mem hj]
        refine ⟨fun he => haw g i hi (he ▸ (h₁ g).2 j hj), fun he => haw g i hi ?_⟩
        have hD : a g i ∣ slotProduct C a :=
          (dvd_prod_of_mem _ hi).trans (dvd_prod_of_mem (fun g => ∏ i ∈ C g, a g i)
            (mem_univ g))
        exact (Nat.dvd_add_right hD).1 (by rw [add_comm]; exact he ▸ (h₂ g).2 j hj)
      · obtain ⟨i', hi', rfl⟩ := exists_castSucc_of_notMem hj
        rw [merge_castSucc_of_notMem hi', merge_castSucc_of_notMem hi']
        exact ⟨has g i hi i' (hsh hi'), has g i hi i' (hsh hi')⟩
lemma sum_card_le_groupPrimeCount {P: ι → Finset ℕ} {C: ι → Finset (Fin J)}
    {l : ι → Fin (J + 1) → ℕ} {m : ℕ} (hl : l ∈ slotLists P (unsharedSlots C) m) :
    ∑ g, (unsharedSlots C g).card ≤ groupPrimeCount P m := by
  rw [slotLists_eq_filter, mem_filter] at hl
  refine sum_le_sum fun g _ => ?_
  refine card_le_card_of_injOn (l g) (fun j hj => ?_) (hl.2 g).1
  exact mem_filter.2 ⟨mem_of_mem_unsharedLists hl.1 hj, (hl.2 g).2 j hj⟩
lemma pow_groupPrimeCount_sharedProduct_mul {P: ι → Finset ℕ}
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime) (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h))
    {C : ι → Finset (Fin J)} {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (hinj : ∀ g, Set.InjOn (s g) (sharedSlots C g)) {m : ℕ}
    (hm : ∀ g, ∀ i ∈ sharedSlots C g, ¬ s g i ∣ m)
    (ht : ∑ g, (unsharedSlots C g).card ≤ groupPrimeCount P m) (q₀ : ℝ) :
    q₀ ^ (groupPrimeCount P (sharedProduct C s * m) - (J + 1) * Fintype.card ι) =
      q₀ ^ ((groupPrimeCount P m : ℤ) - ∑ g, ((unsharedSlots C g).card : ℤ)) := by
  have hM : (J + 1) * Fintype.card ι =
      ∑ g, (sharedSlots C g).card + ∑ g, (unsharedSlots C g).card := by
    rw [← sum_add_distrib, sum_congr rfl fun g _ => card_sharedSlots_add C g, sum_const,
      card_univ, smul_eq_mul, mul_comm]
  rw [groupPrimeCount_sharedProduct_mul hprime hdisj hs hinj hm, hM,
    Nat.add_sub_add_left, ← zpow_natCast, Nat.cast_sub ht, Nat.cast_sum]
lemma physWeight_eq {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    {C : ι → Finset (Fin J)} {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (a : ι → Fin J → ℕ) :
    ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
        (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) =
      labelMass P (sharedSlots C) s * sharedProduct C s * labelMass P C a *
        (∏ g, (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card) ^ 2 := by
  have hs0 : ∀ g, ∏ i ∈ sharedSlots C g, (s g i : ℝ) ≠ 0 := fun g =>
    prod_ne_zero_iff.2 fun i hi => Nat.cast_ne_zero.2
      (hprime g _ (mem_of_mem_sharedLabels hs (by simpa [sharedSlots] using hi))).ne_zero
  have hμ : labelMass P (sharedSlots C) s * sharedProduct C s =
      ∏ g, (harmonicMass (P g))⁻¹ ^ (sharedSlots C g).card := by
    unfold labelMass sharedProduct
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun g _ => ?_
    simp_rw [mul_inv]
    rw [prod_mul_distrib, prod_const, Nat.cast_prod, mul_assoc, prod_inv_distrib,
      inv_mul_cancel₀ (hs0 g), mul_one]
  have hstep : ∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) *
        (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
        (harmonicMass (P h))⁻¹ ^ ((C h).card + 1) =
      (∏ g, (harmonicMass (P g))⁻¹ ^ (sharedSlots C g).card) * labelMass P C a *
        (∏ g, (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card) *
        ∏ g, (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card := by
    unfold labelMass
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun g _ => ?_
    have h := card_sharedSlots_add C g
    rw [card_unsharedSlots] at h ⊢
    rw [show J + 1 = (sharedSlots C g).card + ((C g).card + 1) from h.symm, pow_add]
    ring
  rw [hstep, ← hμ]
  ring
lemma physTerm_eq_stripTerm {x q₀: ℝ} {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {C : ι → Finset (Fin J)}
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ}
    {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} {a s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    {l l' : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) (hl' : l' ∈ unsharedLists P C)
    {w : ℕ} (hc : Clean C a s w) (hF : F (sharedProduct C s * w) = F w)
    (hG : G (sharedProduct C s * (w + slotProduct C a)) = G (w + slotProduct C a))
    (hK : K (merge C s l) (merge C s l') a = K l l' a)
    (hN : Ψ (w / (x * slotProduct C a)) ≠ 0 → sharedProduct C s * w ≤ ⌊x ^ 2⌋₊) :
    (if sharedProduct C s * w ≤ ⌊x ^ 2⌋₊ then
        physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l) (merge C s l') a
      else 0) = stripTerm x q₀ P C K F G Ψ a s l l' w := by
  set DR := sharedProduct C s
  set DC := slotProduct C a
  have hDR : (DR : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (sharedProduct_pos hprime hs).ne'
  have hE : edgeProduct C (merge C s l) a = DR * DC := edgeProduct_merge C s l a
  have hΨ : Ψ (((DR * w : ℕ) : ℝ) / (x * ((DR * DC : ℕ) : ℝ))) = Ψ (w / (x * DC)) := by
    congr 1
    push_cast
    rw [show x * (DR * DC) = DR * (x * DC) by ring]
    exact mul_div_mul_left _ _ hDR
  by_cases hψ : Ψ (w / (x * DC)) = 0
  · have h₁ : stripTerm x q₀ P C K F G Ψ a s l l' w = 0 := by
      unfold stripTerm
      rw [hψ]
      simp
    rw [h₁]
    split_ifs with h
    · unfold physTerm physValue
      split_ifs
      · rw [hE, hΨ, hψ]
        simp
      · rfl
    · rfl
  rw [ite_eq_left (hN hψ)]
  unfold physTerm stripTerm
  have hiff := physCond_merge_iff hprime hdisj hs hl hl' hc
  by_cases hcond : PhysCond C (DR * w) (merge C s l) (merge C s l') a
  · obtain ⟨hSL, hSL'⟩ := hiff.1 hcond
    obtain ⟨hinj, hsw, -, -⟩ := hc
    rw [ite_eq_left hcond, ite_eq_left ⟨hSL, hSL'⟩]
    unfold physValue
    rw [hE, hK, show DR * w + DR * DC = DR * (w + DC) by ring, hG, hΨ, hF,
      pow_groupPrimeCount_sharedProduct_mul hprime hdisj hs hinj (fun g i hi => (hsw g i hi).1)
        (sum_card_le_groupPrimeCount hSL),
      pow_groupPrimeCount_sharedProduct_mul hprime hdisj hs hinj (fun g i hi => (hsw g i hi).2)
        (sum_card_le_groupPrimeCount hSL'), physWeight_eq hprime hs a]
    rw [mul_right_comm, ← Complex.ofReal_mul]
    congr 2
    unfold listDamping
    push_cast
    field_simp
    ring
  · rw [ite_eq_right hcond, ite_eq_right fun h => hcond (hiff.2 h), mul_zero]
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} [Fintype ι] [DecidableEq ι] {J: ℕ}
noncomputable def listCount (P : ι → Finset ℕ) (C : ι → Finset (Fin J)) (n : ℕ) : ℕ :=
  ((unsharedLists P C).filter fun l => ∀ g, ∀ j ∈ unsharedSlots C g, l g j ∣ n).card
noncomputable def targetMass (P : ι → Finset ℕ) (C : ι → Finset (Fin J)) : ℝ :=
  ∏ g, (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card
noncomputable def listWeight (P : ι → Finset ℕ) (q₀ : ℝ) (C : ι → Finset (Fin J)) (n : ℕ) :
    ℝ :=
  q₀ ^ ((groupPrimeCount P n : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) * listCount P C n
omit [DecidableEq ι] in
lemma targetMass_nonneg {P: ι → Finset ℕ} (hV: ∀ g, 0 < harmonicMass (P g))
    (C : ι → Finset (Fin J)) : 0 ≤ targetMass P C :=
  prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 (hV g).le) _
lemma listWeight_nonneg (P: ι → Finset ℕ) {q₀: ℝ} (hq₀: 0 < q₀) (C: ι → Finset (Fin J))
    (n : ℕ) : 0 ≤ listWeight P q₀ C n :=
  mul_nonneg (zpow_nonneg hq₀.le _) (Nat.cast_nonneg _)
private lemma pow_sub_le_zpow {q₀: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ ≤ 1) (k M: ℕ) :
    q₀ ^ (k - M) ≤ q₀ ^ ((k : ℤ) - (M : ℕ)) := by
  rw [← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ hq₀ hq₀₁ (by omega)
omit [DecidableEq ι] in
lemma listDamping_le (P: ι → Finset ℕ) {q₀: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ ≤ 1)
    (C : ι → Finset (Fin J)) (n : ℕ) :
    listDamping P q₀ C n ≤
      targetMass P C * q₀ ^ ((groupPrimeCount P n : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) := by
  unfold listDamping targetMass
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hq₀ hq₀₁ ?_)
    (prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2 ?_) _)
  · have h : ∑ g, (unsharedSlots C g).card ≤ (J + 1) * Fintype.card ι := by
      rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
      exact sum_le_sum fun g _ => by
        have := card_sharedSlots_add C g
        omega
    have h' : ((∑ g, (unsharedSlots C g).card : ℕ) : ℤ) ≤ ((J + 1) * Fintype.card ι : ℕ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith
  · unfold harmonicMass
    exact sum_nonneg fun p _ => by positivity
omit [DecidableEq ι] in
lemma listDamping_nonneg (P: ι → Finset ℕ) {q₀: ℝ} (hq₀: 0 < q₀)
    (hV : ∀ g, 0 < harmonicMass (P g)) (C : ι → Finset (Fin J)) (n : ℕ) :
    0 ≤ listDamping P q₀ C n :=
  mul_nonneg (zpow_nonneg hq₀.le _) (prod_nonneg fun g _ => pow_nonneg (inv_nonneg.2
    (hV g).le) _)
lemma norm_physTerm_le {x q₀: ℝ} {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hV : ∀ g, 0 < harmonicMass (P g)) (hq₀ : 0 < q₀) (hq₀₁ : q₀ ≤ 1)
    {C : ι → Finset (Fin J)}
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} {M₀ LF LG : ℝ}
    (hΨ : ∀ y, |Ψ y| ≤ M₀) (hLF : 0 ≤ LF) (hF : ∀ n, 1 ≤ n → n ≤ ⌊x ^ 2⌋₊ → |F n| ≤ LF)
    (hG : ∀ n, |G n| ≤ LG) {a s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    {w : ℕ} (hw : 1 ≤ w) (l l' : ι → Fin (J + 1) → ℕ) :
    ‖if sharedProduct C s * w ≤ ⌊x ^ 2⌋₊ then
        physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l) (merge C s l') a
      else 0‖ ≤
      (if ∀ g, ∀ j ∈ unsharedSlots C g, l g j ∣ sharedProduct C s * w then 1 else 0) *
        (if ∀ g, ∀ j ∈ unsharedSlots C g,
            l' g j ∣ sharedProduct C s * (w + slotProduct C a) then 1 else 0) *
        (labelMass P (sharedSlots C) s * labelMass P C a * targetMass P C ^ 2 * κK * M₀ *
          LF * LG / w *
          q₀ ^ ((groupPrimeCount P (sharedProduct C s * w) : ℤ) -
            ((J + 1) * Fintype.card ι : ℕ)) *
          q₀ ^ ((groupPrimeCount P (sharedProduct C s * (w + slotProduct C a)) : ℤ) -
            ((J + 1) * Fintype.card ι : ℕ))) := by
  set DR := sharedProduct C s
  set DC := slotProduct C a
  have hDR : 0 < DR := sharedProduct_pos hprime hs
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hLG : 0 ≤ LG := (abs_nonneg _).trans (hG 0)
  have hμs := labelMass_nonneg P (sharedSlots C) s
  have hμa := labelMass_nonneg P C a
  have hT := targetMass_nonneg hV C
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hR : 0 ≤ labelMass P (sharedSlots C) s * labelMass P C a * targetMass P C ^ 2 * κK *
      M₀ * LF * LG / w *
      q₀ ^ ((groupPrimeCount P (DR * w) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
      q₀ ^ ((groupPrimeCount P (DR * (w + DC)) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) :=
    mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hq₀.le _)) (zpow_nonneg hq₀.le _)
  have hR' : ∀ c d : Prop, [Decidable c] → [Decidable d] →
      0 ≤ (if c then (1 : ℝ) else 0) * (if d then 1 else 0) *
        (labelMass P (sharedSlots C) s * labelMass P C a * targetMass P C ^ 2 * κK *
          M₀ * LF * LG / w *
          q₀ ^ ((groupPrimeCount P (DR * w) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
          q₀ ^ ((groupPrimeCount P (DR * (w + DC)) : ℤ) - ((J + 1) * Fintype.card ι : ℕ))) :=
    fun c d _ _ => mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
      (by split_ifs <;> norm_num)) hR
  by_cases hN : DR * w ≤ ⌊x ^ 2⌋₊
  · rw [ite_eq_left hN]
    unfold physTerm
    by_cases hc : PhysCond C (DR * w) (merge C s l) (merge C s l') a
    · rw [ite_eq_left hc]
      obtain ⟨h₁, h₂, -⟩ := hc
      have hE : edgeProduct C (merge C s l) a = DR * DC := edgeProduct_merge C s l a
      have hl : ∀ g, ∀ j ∈ unsharedSlots C g, l g j ∣ DR * w := fun g j hj => by
        have := (h₁ g).2 j
        rwa [merge_of_mem hj] at this
      have hl' : ∀ g, ∀ j ∈ unsharedSlots C g, l' g j ∣ DR * (w + DC) := fun g j hj => by
        have := (h₂ g).2 j
        rwa [merge_of_mem hj, hE, ← mul_add] at this
      rw [ite_eq_left hl, ite_eq_left hl', one_mul, one_mul]
      have hLF : |F (DR * w)| ≤ LF :=
        hF _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hDR.ne' (by omega))) hN
      unfold physValue
      rw [hE, physWeight_eq hprime hs a, show DR * w + DR * DC = DR * (w + DC) by ring]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have hW0 : 0 ≤ labelMass P (sharedSlots C) s * DR * labelMass P C a *
          targetMass P C ^ 2 := by positivity
      unfold targetMass at hW0 ⊢
      rw [abs_of_nonneg hW0]
      have hDRw : (0 : ℝ) < ((DR * w : ℕ) : ℝ) := by
        have : 0 < DR * w := Nat.mul_pos hDR hw
        exact_mod_cast this
      have hq₁ := pow_sub_le_zpow hq₀ hq₀₁ (groupPrimeCount P (DR * w))
        ((J + 1) * Fintype.card ι)
      have hq₂ := pow_sub_le_zpow hq₀ hq₀₁ (groupPrimeCount P (DR * (w + DC)))
        ((J + 1) * Fintype.card ι)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hDRw,
        abs_of_nonneg (pow_nonneg hq₀.le _), abs_of_nonneg (pow_nonneg hq₀.le _)]
      calc _ ≤ labelMass P (sharedSlots C) s * DR * labelMass P C a *
            (∏ g, (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card) ^ 2 * κK *
            (M₀ / ((DR * w : ℕ) : ℝ) * LF * LG *
              q₀ ^ ((groupPrimeCount P (DR * w) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
              q₀ ^ ((groupPrimeCount P (DR * (w + DC)) : ℤ) -
                ((J + 1) * Fintype.card ι : ℕ))) := by
            gcongr
            · exact hK _ _ _
            · exact hΨ _
            · exact hG _
        _ = _ := by
            push_cast
            field_simp
    · rw [ite_eq_right hc, norm_zero]
      exact hR' _ _
  · rw [ite_eq_right hN, norm_zero]
    exact hR' _ _
lemma norm_stripTerm_le {x q₀: ℝ} {P: ι → Finset ℕ} (hV: ∀ g, 0 < harmonicMass (P g))
    (hq₀ : 0 < q₀) (hq₀₁ : q₀ ≤ 1) {C : ι → Finset (Fin J)}
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} {M₀ LF LG : ℝ}
    (hΨ : ∀ y, |Ψ y| ≤ M₀) (hLF : 0 ≤ LF) (hF : ∀ n, 1 ≤ n → n ≤ ⌊x ^ 2⌋₊ → |F n| ≤ LF)
    (hG : ∀ n, |G n| ≤ LG) (a s : ι → Fin J → ℕ) {w : ℕ} (hw : w ∈ Icc 1 ⌊x ^ 2⌋₊)
    (l l' : ι → Fin (J + 1) → ℕ) :
    ‖stripTerm x q₀ P C K F G Ψ a s l l' w‖ ≤
      (if l ∈ slotLists P (unsharedSlots C) w then 1 else 0) *
        (if l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a) then 1 else 0) *
        (labelMass P (sharedSlots C) s * labelMass P C a * targetMass P C ^ 2 * κK * M₀ *
          LF * LG / w *
          q₀ ^ ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
          q₀ ^ ((groupPrimeCount P (w + slotProduct C a) : ℤ) -
            ((J + 1) * Fintype.card ι : ℕ))) := by
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hLG : 0 ≤ LG := (abs_nonneg _).trans (hG 0)
  have hμs := labelMass_nonneg P (sharedSlots C) s
  have hμa := labelMass_nonneg P C a
  have hT := targetMass_nonneg hV C
  obtain ⟨hw₁, hwN⟩ := mem_Icc.1 hw
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw₁
  unfold stripTerm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hl : l ∈ slotLists P (unsharedSlots C) w ∧
      l' ∈ slotLists P (unsharedSlots C) (w + slotProduct C a)
  · rw [ite_eq_left hl, ite_eq_left hl.1, ite_eq_left hl.2, one_mul, one_mul]
    have hd₁ := listDamping_le P hq₀ hq₀₁ C w
    have hd₂ := listDamping_le P hq₀ hq₀₁ C (w + slotProduct C a)
    have hd₁' := listDamping_nonneg P hq₀ hV C w
    have hd₂' := listDamping_nonneg P hq₀ hV C (w + slotProduct C a)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hw',
      abs_of_nonneg hμs, abs_of_nonneg hμa, abs_of_nonneg hd₁', abs_of_nonneg hd₂']
    calc _ ≤ labelMass P (sharedSlots C) s * labelMass P C a *
          (M₀ / w * LF * LG *
            ((targetMass P C *
                q₀ ^ ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ))) *
              (targetMass P C * q₀ ^ ((groupPrimeCount P (w + slotProduct C a) : ℤ) -
                ((J + 1) * Fintype.card ι : ℕ))))) * κK := by
          gcongr
          · exact hΨ _
          · exact hF w hw₁ hwN
          · exact hG _
          · exact hK _ _ _
      _ = _ := by ring
  · rw [ite_eq_right hl, norm_zero, mul_zero]
    refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg (mul_nonneg (by positivity)
      (zpow_nonneg hq₀.le _)) (zpow_nonneg hq₀.le _)) <;> split_ifs <;> norm_num
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} [Fintype ι] [DecidableEq ι] {J: ℕ}
lemma eq_of_invariant_sharedProduct {P: ι → Finset ℕ} {f: ℕ → ℝ}
    (hf : ∀ p ∈ univ.biUnion P, ∀ n, f (p * n) = f n) {C : ι → Finset (Fin J)}
    {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) (n : ℕ) :
    f (sharedProduct C s * n) = f n := by
  have key : ∀ D D' : ℕ, (∀ n, f (D * n) = f n) → (∀ n, f (D' * n) = f n) →
      ∀ n, f (D * D' * n) = f n := fun D D' hD hD' n => by rw [mul_assoc, hD, hD']
  refine prod_induction _ (fun D => ∀ n, f (D * n) = f n) key (fun n => by rw [one_mul])
    (fun g _ => ?_) n
  refine prod_induction _ (fun D => ∀ n, f (D * n) = f n) key (fun n => by rw [one_mul])
    (fun i hi => hf _ ?_)
  exact mem_biUnion.2 ⟨g, mem_univ g, mem_of_mem_sharedLabels hs (by
    simpa [sharedSlots] using hi)⟩
private lemma sum_inv_harmonicMass_mul {S: Finset ℕ} (hS: harmonicMass S ≠ 0) :
    ∑ p ∈ S, (harmonicMass S * p)⁻¹ = 1 := by
  simp_rw [mul_inv]
  rw [← mul_sum]
  have h : ∑ p ∈ S, (p : ℝ)⁻¹ = harmonicMass S := by simp [harmonicMass]
  rw [h, inv_mul_cancel₀ hS]
private lemma ite_exists_le_sum {α: Type*} (t: Finset α) (R: α → Prop) [DecidablePred R]
    {_ : Decidable (∃ i ∈ t, R i)} :
    (if ∃ i ∈ t, R i then (1 : ℝ) else 0) ≤ ∑ i ∈ t, if R i then 1 else 0 := by
  split_ifs with h
  · obtain ⟨i, hi, hR⟩ := h
    calc (1 : ℝ) = if R i then 1 else 0 := (ite_eq_left hR).symm
      _ ≤ ∑ i ∈ t, if R i then 1 else 0 :=
        single_le_sum (f := fun i => if R i then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hi
  · exact sum_nonneg fun i _ => by split_ifs <;> norm_num
omit [Fintype ι] [DecidableEq ι] in
lemma sum_filter_inv_le {P: ι → Finset ℕ} {μ₀: ℝ}
    (hμ : ∀ g, ∀ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ≤ μ₀) (g : ι) (R : ℕ → Prop)
    [DecidablePred R] :
    ∑ p ∈ (P g).filter R, (harmonicMass (P g) * p)⁻¹ ≤ μ₀ * ((P g).filter R).card := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp => hμ g p (mem_filter.1 hp).1
lemma sum_labelMass_mul_ite_exists_le {P: ι → Finset ℕ} (hV: ∀ g, 0 < harmonicMass (P g))
    (S : ι → Finset (Fin J)) (R : ι → Fin J → ℕ → Prop) [∀ g i, DecidablePred (R g i)] :
    ∑ x ∈ auxLabels P S, labelMass P S x *
        (if ∃ g ∈ univ, ∃ i ∈ S g, R g i (x g i) then 1 else 0) ≤
      ∑ g, ∑ i ∈ S g, ∑ p ∈ (P g).filter (R g i), (harmonicMass (P g) * p)⁻¹ := by
  have hV' : ∀ g, harmonicMass (P g) ≠ 0 := fun g => (hV g).ne'
  calc _ ≤ ∑ x ∈ auxLabels P S, labelMass P S x *
        ∑ g, ∑ i ∈ S g, (if R g i (x g i) then 1 else 0) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (labelMass_nonneg P S x)
        refine (ite_exists_le_sum univ _).trans (sum_le_sum fun g _ => ?_)
        exact ite_exists_le_sum (S g) _
    _ = ∑ g, ∑ i ∈ S g, ∑ x ∈ auxLabels P S, labelMass P S x *
        (if R g i (x g i) then 1 else 0) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun g _ => sum_comm
    _ = _ := sum_congr rfl fun g _ => sum_congr rfl fun i hi =>
        sum_labelMass_mul_ite hV' S hi (R g i)
lemma sum_labelMass_mul_ite_not_injOn_le {P: ι → Finset ℕ}
    (hV : ∀ g, 0 < harmonicMass (P g)) {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (hμ : ∀ g, ∀ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ≤ μ₀) (S : ι → Finset (Fin J)) :
    ∑ x ∈ auxLabels P S, labelMass P S x *
        (if ∃ g ∈ univ, ∃ i ∈ S g, ∃ j ∈ S g, i ≠ j ∧ x g i = x g j then 1 else 0) ≤
      μ₀ * ∑ g, ((S g).card : ℝ) ^ 2 := by
  have hV' : ∀ g, harmonicMass (P g) ≠ 0 := fun g => (hV g).ne'
  have hsum1 : ∀ g, ∑ p ∈ P g, (harmonicMass (P g) * p)⁻¹ = 1 := fun g =>
    sum_inv_harmonicMass_mul (hV' g)
  calc _ ≤ ∑ x ∈ auxLabels P S, labelMass P S x *
        ∑ g, ∑ i ∈ S g, ∑ j ∈ S g, (if i ≠ j ∧ x g i = x g j then 1 else 0) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (labelMass_nonneg P S x)
        refine (ite_exists_le_sum univ _).trans (sum_le_sum fun g _ => ?_)
        refine (ite_exists_le_sum (S g) _).trans (sum_le_sum fun i _ => ?_)
        exact ite_exists_le_sum (S g) _
    _ = ∑ g, ∑ i ∈ S g, ∑ j ∈ S g, ∑ x ∈ auxLabels P S, labelMass P S x *
        (if i ≠ j ∧ x g i = x g j then 1 else 0) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun g _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ g, ∑ i ∈ S g, ∑ j ∈ S g, μ₀ := by
        refine sum_le_sum fun g _ => sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        by_cases hij : i = j
        · simp only [hij, ne_eq, not_true_eq_false, false_and, ite_false, mul_zero,
            sum_const_zero]
          exact hμ₀
        · simp only [ne_eq, hij, not_false_eq_true, true_and]
          rw [sum_labelMass_mul_ite_eq hV' S hi hj hij]
          calc ∑ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ^ 2
              ≤ ∑ p ∈ P g, μ₀ * (harmonicMass (P g) * p)⁻¹ := sum_le_sum fun p hp => by
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hμ g p hp)
                  (inv_nonneg.2 (mul_nonneg (hV g).le (Nat.cast_nonneg _)))
            _ = μ₀ := by rw [← mul_sum, hsum1, mul_one]
    _ = μ₀ * ∑ g, ((S g).card : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, mul_sum]
        exact sum_congr rfl fun g _ => by ring
private lemma ite_one_zero_congr {p q: Prop} {_: Decidable p} {_: Decidable q} (h: p ↔ q) :
    (if p then (1 : ℝ) else 0) = if q then 1 else 0 := by
  split_ifs <;> tauto
private lemma card_filter_or_le (S: Finset ℕ) (w w' : ℕ) (T: Finset ℕ) :
    ((S.filter fun v => v ∣ w ∨ v ∣ w' ∨ v ∈ T).card : ℝ) ≤
      primeCount S w + primeCount S w' + T.card := by
  unfold primeCount
  rw [filter_or, filter_or]
  have h₁ := card_union_le (S.filter (· ∣ w)) (S.filter (· ∣ w') ∪ S.filter (· ∈ T))
  have h₂ := card_union_le (S.filter (· ∣ w')) (S.filter (· ∈ T))
  have h₃ : (S.filter (· ∈ T)).card ≤ T.card := card_le_card fun v hv => (mem_filter.1 hv).2
  have : ((S.filter (· ∣ w) ∪ (S.filter (· ∣ w') ∪ S.filter (· ∈ T))).card : ℕ) ≤
      (S.filter (· ∣ w)).card + (S.filter (· ∣ w')).card + T.card := by omega
  exact_mod_cast this
open Classical in
lemma sum_mass_not_clean_le {P: ι → Finset ℕ} (hV: ∀ g, 0 < harmonicMass (P g))
    {C : ι → Finset (Fin J)} {m₀ : ℕ} (hC : ∀ g, (C g).card ≤ m₀) {μ₀ Ω : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hμ : ∀ g, ∀ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ≤ μ₀) {w : ℕ}
    (hΩ₁ : (groupPrimeCount P w : ℝ) ≤ Ω)
    (hΩ₂ : ∀ a ∈ auxLabels P C, (groupPrimeCount P (w + slotProduct C a) : ℝ) ≤ Ω) :
    ∑ a ∈ auxLabels P C, labelMass P C a * ∑ s ∈ auxLabels P (sharedSlots C),
        labelMass P (sharedSlots C) s * (if Clean C a s w then 0 else 1) ≤
      μ₀ * (Fintype.card ι * J ^ 2 + J * (2 * Ω + m₀ * Fintype.card ι) + m₀ * Ω) := by
  have hV' : ∀ g, harmonicMass (P g) ≠ 0 := fun g => (hV g).ne'
  set A : (ι → Fin J → ℕ) → Prop := fun s =>
    ∃ g ∈ univ, ∃ i ∈ sharedSlots C g, ∃ j ∈ sharedSlots C g, i ≠ j ∧ s g i = s g j
  set R : (ι → Fin J → ℕ) → ι → Fin J → ℕ → Prop := fun a g _ v =>
    v ∣ w ∨ v ∣ w + slotProduct C a ∨ v ∈ (C g).image (a g)
  set D : (ι → Fin J → ℕ) → Prop := fun a => ∃ g ∈ univ, ∃ i ∈ C g, a g i ∣ w
  have hind : ∀ a s, (if Clean C a s w then (0 : ℝ) else 1) ≤
      (if A s then 1 else 0) +
        (if ∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i) then 1 else 0) +
        (if D a then 1 else 0) := by
    intro a s
    have h₀ : ∀ q : Prop, ∀ _ : Decidable q, (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
      split_ifs <;> norm_num
    by_cases hc : Clean C a s w
    · rw [ite_eq_left hc]
      exact add_nonneg (add_nonneg (h₀ _ _) (h₀ _ _)) (h₀ _ _)
    · rw [ite_eq_right hc]
      have : A s ∨ (∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i)) ∨ D a := by
        by_contra h
        refine hc ⟨fun g i hi j hj he => ?_, fun g i hi => ⟨fun hd => ?_, fun hd => ?_⟩,
          fun g i hi i' hi' he => ?_, fun g i hi hd => ?_⟩
        · by_contra hne
          exact h (Or.inl ⟨g, mem_univ g, i, hi, j, hj, hne, he⟩)
        · exact h (Or.inr (Or.inl ⟨g, mem_univ g, i, hi, Or.inl hd⟩))
        · exact h (Or.inr (Or.inl ⟨g, mem_univ g, i, hi, Or.inr (Or.inl hd)⟩))
        · exact h (Or.inr (Or.inl ⟨g, mem_univ g, i', hi',
            Or.inr (Or.inr (mem_image.2 ⟨i, hi, he⟩))⟩))
        · exact h (Or.inr (Or.inr ⟨g, mem_univ g, i, hi, hd⟩))
      rcases this with h | h | h
      · rw [ite_eq_left h]
        linarith [h₀ (∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i)) inferInstance,
          h₀ (D a) inferInstance]
      · rw [ite_eq_left h]
        linarith [h₀ (A s) inferInstance, h₀ (D a) inferInstance]
      · rw [ite_eq_left h]
        linarith [h₀ (A s) inferInstance,
          h₀ (∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i)) inferInstance]
  have hA : ∑ s ∈ auxLabels P (sharedSlots C), labelMass P (sharedSlots C) s *
      (if A s then 1 else 0) ≤ μ₀ * (Fintype.card ι * J ^ 2) := by
    refine le_trans (le_of_eq (sum_congr rfl fun s _ => by
      congr 1; exact ite_one_zero_congr Iff.rfl))
      ((sum_labelMass_mul_ite_not_injOn_le hV hμ₀ hμ (sharedSlots C)).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ hμ₀
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun g _ => ?_
    have : (sharedSlots C g).card ≤ J := by simpa using card_le_univ (sharedSlots C g)
    have : ((sharedSlots C g).card : ℝ) ≤ J := by exact_mod_cast this
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
  have hBC : ∀ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C),
      labelMass P (sharedSlots C) s *
        (if ∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i) then 1 else 0) ≤
      μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι)) := by
    intro a ha
    refine le_trans (le_of_eq (sum_congr rfl fun s _ => by congr 1))
      ((sum_labelMass_mul_ite_exists_le hV (sharedSlots C) (R a)).trans ?_)
    calc _ ≤ ∑ g, ∑ i ∈ sharedSlots C g, μ₀ * (primeCount (P g) w +
          primeCount (P g) (w + slotProduct C a) + (C g).card) := by
          refine sum_le_sum fun g _ => sum_le_sum fun i _ => ?_
          refine (sum_filter_inv_le hμ g _).trans (mul_le_mul_of_nonneg_left ?_ hμ₀)
          exact (card_filter_or_le _ _ _ _).trans (by gcongr; exact_mod_cast card_image_le)
      _ ≤ ∑ g, (J : ℝ) * (μ₀ * (primeCount (P g) w +
          primeCount (P g) (w + slotProduct C a) + (C g).card)) := by
          refine sum_le_sum fun g _ => ?_
          rw [sum_const, nsmul_eq_mul]
          have : (sharedSlots C g).card ≤ J := by simpa using card_le_univ (sharedSlots C g)
          have : ((sharedSlots C g).card : ℝ) ≤ J := by exact_mod_cast this
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = μ₀ * (J * (groupPrimeCount P w + groupPrimeCount P (w + slotProduct C a) +
          ∑ g, ((C g).card : ℝ))) := by
          unfold groupPrimeCount
          push_cast
          rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
          exact sum_congr rfl fun g _ => by ring
      _ ≤ μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            hμ₀
          have hCs : ∑ g, ((C g).card : ℝ) ≤ m₀ * Fintype.card ι := by
            rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
            exact sum_le_sum fun g _ => by exact_mod_cast hC g
          linarith [hΩ₂ a ha]
  have hD : ∑ a ∈ auxLabels P C, labelMass P C a * (if D a then 1 else 0) ≤
      μ₀ * (m₀ * Ω) := by
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => by
      congr 1; exact ite_one_zero_congr Iff.rfl))
      ((sum_labelMass_mul_ite_exists_le hV C fun _ _ v => v ∣ w).trans ?_)
    calc _ ≤ ∑ g, ∑ i ∈ C g, μ₀ * (primeCount (P g) w : ℝ) :=
          sum_le_sum fun g _ => sum_le_sum fun i _ => sum_filter_inv_le hμ g _
      _ ≤ ∑ g, (m₀ : ℝ) * (μ₀ * primeCount (P g) w) := by
          refine sum_le_sum fun g _ => ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC g) (by positivity)
      _ = μ₀ * (m₀ * groupPrimeCount P w) := by
          unfold groupPrimeCount
          push_cast
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun g _ => by ring
      _ ≤ μ₀ * (m₀ * Ω) := by gcongr
  have hμa := sum_labelMass hV' C
  have hμs := sum_labelMass hV' (sharedSlots C)
  calc _ ≤ ∑ a ∈ auxLabels P C, labelMass P C a *
        (μ₀ * (Fintype.card ι * J ^ 2) + μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι)) +
          (if D a then 1 else 0)) := by
        refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (labelMass_nonneg P C a)
        calc _ ≤ ∑ s ∈ auxLabels P (sharedSlots C), labelMass P (sharedSlots C) s *
              ((if A s then 1 else 0) +
                (if ∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i) then 1 else 0) +
                (if D a then 1 else 0)) :=
              sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hind a s)
                (labelMass_nonneg P (sharedSlots C) s)
          _ = ∑ s ∈ auxLabels P (sharedSlots C), labelMass P (sharedSlots C) s *
                (if A s then 1 else 0) +
              ∑ s ∈ auxLabels P (sharedSlots C), labelMass P (sharedSlots C) s *
                (if ∃ g ∈ univ, ∃ i ∈ sharedSlots C g, R a g i (s g i) then 1 else 0) +
              (∑ s ∈ auxLabels P (sharedSlots C), labelMass P (sharedSlots C) s) *
                (if D a then 1 else 0) := by
              rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
              exact sum_congr rfl fun s _ => by ring
          _ ≤ _ := by
              rw [hμs, one_mul]
              exact add_le_add (add_le_add hA (hBC a ha)) le_rfl
    _ = μ₀ * (Fintype.card ι * J ^ 2) + μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι)) +
        ∑ a ∈ auxLabels P C, labelMass P C a * (if D a then 1 else 0) := by
        rw [show ∑ a ∈ auxLabels P C, labelMass P C a *
            (μ₀ * (Fintype.card ι * J ^ 2) + μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι)) +
              (if D a then 1 else 0)) =
            (∑ a ∈ auxLabels P C, labelMass P C a) * (μ₀ * (Fintype.card ι * J ^ 2)) +
            (∑ a ∈ auxLabels P C, labelMass P C a) * (μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι))) +
            ∑ a ∈ auxLabels P C, labelMass P C a * (if D a then 1 else 0) by
          rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun a _ => by ring, hμa]
        ring
    _ ≤ μ₀ * (Fintype.card ι * J ^ 2) + μ₀ * (J * (2 * Ω + m₀ * Fintype.card ι)) +
        μ₀ * (m₀ * Ω) := add_le_add le_rfl hD
    _ = _ := by ring
lemma sum_norm_physTerm_le {x q₀: ℝ} {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hV : ∀ g, 0 < harmonicMass (P g)) (hq₀ : 0 < q₀) (hq₀₁ : q₀ ≤ 1)
    {C : ι → Finset (Fin J)}
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} {M₀ LF LG Λ₀ : ℝ}
    (hΨ : ∀ y, |Ψ y| ≤ M₀) (hLF : 0 ≤ LF) (hF : ∀ n, 1 ≤ n → n ≤ ⌊x ^ 2⌋₊ → |F n| ≤ LF)
    (hG : ∀ n, |G n| ≤ LG) (hΛ : ∀ n, listWeight P q₀ C n ≤ Λ₀) {a s : ι → Fin J → ℕ}
    (hs : s ∈ auxLabels P (sharedSlots C)) {w : ℕ} (hw : 1 ≤ w) :
    ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
        ‖if sharedProduct C s * w ≤ ⌊x ^ 2⌋₊ then
          physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l) (merge C s l') a
        else 0‖ ≤
      labelMass P (sharedSlots C) s * labelMass P C a *
        (targetMass P C ^ 2 * κK * M₀ * LF * LG * Λ₀ ^ 2) / w := by
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hLG : 0 ≤ LG := (abs_nonneg _).trans (hG 0)
  have hμs := labelMass_nonneg P (sharedSlots C) s
  have hμa := labelMass_nonneg P C a
  have hT := targetMass_nonneg hV C
  set c := labelMass P (sharedSlots C) s * labelMass P C a * targetMass P C ^ 2 * κK * M₀ *
    LF * LG / w
  have hc : 0 ≤ c := by positivity
  set DR := sharedProduct C s
  set DC := slotProduct C a
  have hW₁ := listWeight_nonneg P hq₀ C (DR * w)
  have hW₂ := listWeight_nonneg P hq₀ C (DR * (w + DC))
  calc _ ≤ ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
        (if ∀ g, ∀ j ∈ unsharedSlots C g, l g j ∣ DR * w then (1 : ℝ) else 0) *
          (if ∀ g, ∀ j ∈ unsharedSlots C g, l' g j ∣ DR * (w + DC) then 1 else 0) *
          (c * q₀ ^ ((groupPrimeCount P (DR * w) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
            q₀ ^ ((groupPrimeCount P (DR * (w + DC)) : ℤ) -
              ((J + 1) * Fintype.card ι : ℕ))) :=
        sum_le_sum fun l _ => sum_le_sum fun l' _ =>
          norm_physTerm_le hprime hV hq₀ hq₀₁ hK hΨ hLF hF hG hs hw l l'
    _ = (∑ l ∈ unsharedLists P C,
          (if ∀ g, ∀ j ∈ unsharedSlots C g, l g j ∣ DR * w then (1 : ℝ) else 0)) *
        (∑ l' ∈ unsharedLists P C,
          (if ∀ g, ∀ j ∈ unsharedSlots C g, l' g j ∣ DR * (w + DC) then (1 : ℝ) else 0)) *
        (c * q₀ ^ ((groupPrimeCount P (DR * w) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
          q₀ ^ ((groupPrimeCount P (DR * (w + DC)) : ℤ) -
            ((J + 1) * Fintype.card ι : ℕ))) := by
        rw [sum_mul_sum, sum_mul]
        exact sum_congr rfl fun l _ => by rw [sum_mul]
    _ = c * (listWeight P q₀ C (DR * w) * listWeight P q₀ C (DR * (w + DC))) := by
        rw [sum_boole, sum_boole]
        unfold listWeight listCount
        ring
    _ ≤ c * (Λ₀ * Λ₀) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hΛ _) (hΛ _) hW₂ (hW₁.trans (hΛ _))) hc
    _ = _ := by
        simp only [c]
        ring
lemma sum_norm_stripTerm_le {x q₀: ℝ} {P: ι → Finset ℕ} (hV: ∀ g, 0 < harmonicMass (P g))
    (hq₀ : 0 < q₀) (hq₀₁ : q₀ ≤ 1) {C : ι → Finset (Fin J)}
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} {M₀ LF LG Λ₀ : ℝ}
    (hΨ : ∀ y, |Ψ y| ≤ M₀) (hLF : 0 ≤ LF) (hF : ∀ n, 1 ≤ n → n ≤ ⌊x ^ 2⌋₊ → |F n| ≤ LF)
    (hG : ∀ n, |G n| ≤ LG) (hΛ : ∀ n, listWeight P q₀ C n ≤ Λ₀) (a s : ι → Fin J → ℕ)
    {w : ℕ} (hw : w ∈ Icc 1 ⌊x ^ 2⌋₊) :
    ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
        ‖stripTerm x q₀ P C K F G Ψ a s l l' w‖ ≤
      labelMass P (sharedSlots C) s * labelMass P C a *
        (targetMass P C ^ 2 * κK * M₀ * LF * LG * Λ₀ ^ 2) / w := by
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hLG : 0 ≤ LG := (abs_nonneg _).trans (hG 0)
  have hμs := labelMass_nonneg P (sharedSlots C) s
  have hμa := labelMass_nonneg P C a
  have hT := targetMass_nonneg hV C
  set c := labelMass P (sharedSlots C) s * labelMass P C a * targetMass P C ^ 2 * κK * M₀ *
    LF * LG / w
  have hc : 0 ≤ c := by positivity
  set DC := slotProduct C a
  have hq₁ := zpow_nonneg hq₀.le ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ))
  have hq₂ := zpow_nonneg hq₀.le
    ((groupPrimeCount P (w + DC) : ℤ) - ((J + 1) * Fintype.card ι : ℕ))
  have hcount : ∀ n, ((slotLists P (unsharedSlots C) n).card : ℝ) ≤ listCount P C n := by
    intro n
    unfold listCount
    refine Nat.cast_le.2 (card_le_card fun l hl => ?_)
    rw [slotLists_eq_filter, mem_filter] at hl
    exact mem_filter.2 ⟨hl.1, fun g => (hl.2 g).2⟩
  have hW₁ := listWeight_nonneg P hq₀ C w
  have hW₂ := listWeight_nonneg P hq₀ C (w + DC)
  calc _ ≤ ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
        (if l ∈ slotLists P (unsharedSlots C) w then (1 : ℝ) else 0) *
          (if l' ∈ slotLists P (unsharedSlots C) (w + DC) then 1 else 0) *
          (c * q₀ ^ ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
            q₀ ^ ((groupPrimeCount P (w + DC) : ℤ) - ((J + 1) * Fintype.card ι : ℕ))) :=
        sum_le_sum fun l _ => sum_le_sum fun l' _ =>
          norm_stripTerm_le hV hq₀ hq₀₁ hK hΨ hLF hF hG a s hw l l'
    _ = c * ((q₀ ^ ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
          (slotLists P (unsharedSlots C) w).card) *
        (q₀ ^ ((groupPrimeCount P (w + DC) : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
          (slotLists P (unsharedSlots C) (w + DC)).card)) := by
        rw [show ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
            (if l ∈ slotLists P (unsharedSlots C) w then (1 : ℝ) else 0) *
              (if l' ∈ slotLists P (unsharedSlots C) (w + DC) then 1 else 0) *
              (c * q₀ ^ ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
                q₀ ^ ((groupPrimeCount P (w + DC) : ℤ) - ((J + 1) * Fintype.card ι : ℕ))) =
            (∑ l ∈ unsharedLists P C,
              (if l ∈ slotLists P (unsharedSlots C) w then (1 : ℝ) else 0)) *
            (∑ l' ∈ unsharedLists P C,
              (if l' ∈ slotLists P (unsharedSlots C) (w + DC) then (1 : ℝ) else 0)) *
            (c * q₀ ^ ((groupPrimeCount P w : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) *
              q₀ ^ ((groupPrimeCount P (w + DC) : ℤ) - ((J + 1) * Fintype.card ι : ℕ))) by
          rw [sum_mul_sum, sum_mul]
          exact sum_congr rfl fun l _ => by rw [sum_mul]]
        rw [sum_ite_mem, sum_ite_mem, inter_eq_right.2 (slotLists_subset P C _),
          inter_eq_right.2 (slotLists_subset P C _), sum_const, sum_const, nsmul_one,
          nsmul_one]
        ring
    _ ≤ c * (listWeight P q₀ C w * listWeight P q₀ C (w + DC)) := by
        unfold listWeight
        gcongr
        · exact Nat.cast_le.1 (hcount _)
        · exact Nat.cast_le.1 (hcount _)
    _ ≤ c * (Λ₀ * Λ₀) := mul_le_mul_of_nonneg_left
        (mul_le_mul (hΛ _) (hΛ _) hW₂ (hW₁.trans (hΛ _))) hc
    _ = _ := by
        simp only [c]
        ring
open Classical in
theorem norm_physSum_sub_stripSum_le {x q₀: ℝ} {P: ι → Finset ℕ}
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime) (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h))
    (hV : ∀ g, 0 < harmonicMass (P g)) (hq₀ : 0 < q₀) (hq₀₁ : q₀ ≤ 1)
    {C : ι → Finset (Fin J)} {m₀ : ℕ} (hC : ∀ g, (C g).card ≤ m₀)
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK)
    (hKpad : ∀ p p' a, K p p' a = K (pad C p) (pad C p') a)
    {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} {M₀ LF LG μ₀ Λ₀ Ω : ℝ}
    (hΨ : ∀ y, |Ψ y| ≤ M₀) (hLF : 0 ≤ LF) (hF : ∀ n, 1 ≤ n → n ≤ ⌊x ^ 2⌋₊ → |F n| ≤ LF)
    (hFinv : ∀ p ∈ univ.biUnion P, ∀ n, F (p * n) = F n) (hG : ∀ n, |G n| ≤ LG)
    (hGinv : ∀ p ∈ univ.biUnion P, ∀ n, G (p * n) = G n)
    (hμ₀ : 0 ≤ μ₀) (hμ : ∀ g, ∀ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ≤ μ₀)
    (hΛ : ∀ n, listWeight P q₀ C n ≤ Λ₀)
    (hΩ₁ : ∀ w ∈ Icc 1 ⌊x ^ 2⌋₊, (groupPrimeCount P w : ℝ) ≤ Ω)
    (hΩ₂ : ∀ a ∈ auxLabels P C, ∀ w ∈ Icc 1 ⌊x ^ 2⌋₊,
      (groupPrimeCount P (w + slotProduct C a) : ℝ) ≤ Ω)
    (hsupp : ∀ a ∈ auxLabels P C, ∀ s ∈ auxLabels P (sharedSlots C), ∀ w : ℕ,
      Ψ (w / (x * slotProduct C a)) ≠ 0 → sharedProduct C s * w ≤ ⌊x ^ 2⌋₊) :
    ‖physSum x q₀ P C K F G Ψ - stripSum x q₀ P C K F G Ψ‖ ≤
      2 * (targetMass P C ^ 2 * κK * M₀ * LF * LG * Λ₀ ^ 2) *
        (∑ w ∈ Icc 1 ⌊x ^ 2⌋₊, (1 : ℝ) / w) *
        (μ₀ * (Fintype.card ι * J ^ 2 + J * (2 * Ω + m₀ * Fintype.card ι) + m₀ * Ω)) := by
  have hV' : ∀ g, harmonicMass (P g) ≠ 0 := fun g => (hV g).ne'
  set N := ⌊x ^ 2⌋₊
  set B := targetMass P C ^ 2 * κK * M₀ * LF * LG * Λ₀ ^ 2
  have hκ : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hLG : 0 ≤ LG := (abs_nonneg _).trans (hG 0)
  have hT := targetMass_nonneg hV C
  have hB : 0 ≤ B := by positivity
  set Φ : (ι → Fin J → ℕ) → (ι → Fin J → ℕ) → (ι → Fin (J + 1) → ℕ) →
      (ι → Fin (J + 1) → ℕ) → ℕ → ℂ := fun a s l l' w =>
    (if sharedProduct C s * w ≤ N then
        physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l) (merge C s l') a
      else 0) - stripTerm x q₀ P C K F G Ψ a s l l' w
  have hdiff : physSum x q₀ P C K F G Ψ - stripSum x q₀ P C K F G Ψ =
      ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C), ∑ w ∈ Icc 1 N,
        ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C, Φ a s l l' w := by
    rw [physSum_eq_sum_strip x q₀ hprime hdisj, stripSum_eq_sum x q₀ hV', ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp_rw [← sum_sub_distrib]
    rw [sum_congr rfl fun l _ => sum_comm, sum_comm]
  have hterm : ∀ a ∈ auxLabels P C, ∀ s ∈ auxLabels P (sharedSlots C), ∀ w ∈ Icc 1 N,
      ‖∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C, Φ a s l l' w‖ ≤
        (if Clean C a s w then 0 else 1) *
          (2 * (labelMass P (sharedSlots C) s * labelMass P C a * B / w)) := by
    intro a ha s hs w hw
    by_cases hc : Clean C a s w
    · rw [ite_eq_left hc, zero_mul, norm_le_zero_iff]
      refine sum_eq_zero fun l hl => sum_eq_zero fun l' hl' => sub_eq_zero.2 ?_
      exact physTerm_eq_stripTerm hprime hdisj hs hl hl' hc
        (eq_of_invariant_sharedProduct hFinv hs w)
        (eq_of_invariant_sharedProduct hGinv hs _)
        (by rw [hKpad, pad_merge hl, pad_merge hl']) (hsupp a ha s hs w)
    · rw [ite_eq_right hc, one_mul]
      calc _ ≤ ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C, ‖Φ a s l l' w‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun l _ => norm_sum_le _ _)
        _ ≤ ∑ l ∈ unsharedLists P C, ∑ l' ∈ unsharedLists P C,
            (‖if sharedProduct C s * w ≤ N then
                physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l)
                  (merge C s l') a
              else 0‖ + ‖stripTerm x q₀ P C K F G Ψ a s l l' w‖) :=
            sum_le_sum fun l _ => sum_le_sum fun l' _ => norm_sub_le _ _
        _ ≤ labelMass P (sharedSlots C) s * labelMass P C a * B / w +
            labelMass P (sharedSlots C) s * labelMass P C a * B / w := by
            simp_rw [sum_add_distrib]
            exact add_le_add
              (sum_norm_physTerm_le hprime hV hq₀ hq₀₁ hK hΨ hLF hF hG hΛ hs
                (mem_Icc.1 hw).1)
              (sum_norm_stripTerm_le hV hq₀ hq₀₁ hK hΨ hLF hF hG hΛ a s hw)
        _ = _ := by ring
  rw [hdiff]
  calc _ ≤ ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C), ∑ w ∈ Icc 1 N,
        (if Clean C a s w then 0 else 1) *
          (2 * (labelMass P (sharedSlots C) s * labelMass P C a * B / w)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun w hw => hterm a ha s hs w hw)
    _ = ∑ w ∈ Icc 1 N, 2 * B * (1 / w) * ∑ a ∈ auxLabels P C, labelMass P C a *
        ∑ s ∈ auxLabels P (sharedSlots C), labelMass P (sharedSlots C) s *
          (if Clean C a s w then 0 else 1) := by
        have hswap : ∀ f : (ι → Fin J → ℕ) → (ι → Fin J → ℕ) → ℕ → ℝ,
            ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C), ∑ w ∈ Icc 1 N, f a s w =
              ∑ w ∈ Icc 1 N, ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P (sharedSlots C),
                f a s w := fun f =>
          (sum_congr rfl fun a _ => sum_comm).trans sum_comm
        rw [hswap]
        refine sum_congr rfl fun w _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ w ∈ Icc 1 N, 2 * B * (1 / w) *
        (μ₀ * (Fintype.card ι * J ^ 2 + J * (2 * Ω + m₀ * Fintype.card ι) + m₀ * Ω)) := by
        refine sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_mass_not_clean_le hV hC hμ₀ hμ (hΩ₁ w hw) fun a ha => hΩ₂ a ha w hw
    _ = _ := by
        rw [← sum_mul, ← mul_sum]
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset Filter
variable {ι: Type} [Fintype ι] [DecidableEq ι] {J: ℕ}
lemma listCount_le_prod (P: ι → Finset ℕ) (C: ι → Finset (Fin J)) (n: ℕ) :
    listCount P C n ≤ ∏ g, primeCount (P g) n ^ (unsharedSlots C g).card := by
  unfold listCount
  calc _ ≤ (Fintype.piFinset fun g => Fintype.piFinset fun j =>
        if j ∈ unsharedSlots C g then (P g).filter (· ∣ n) else {1}).card := by
        refine card_le_card fun l hl => ?_
        obtain ⟨hl, hdvd⟩ := mem_filter.1 hl
        refine Fintype.mem_piFinset.2 fun g => Fintype.mem_piFinset.2 fun j => ?_
        by_cases hj : j ∈ unsharedSlots C g
        · rw [ite_eq_left hj]
          exact mem_filter.2 ⟨mem_of_mem_unsharedLists hl hj, hdvd g j hj⟩
        · rw [ite_eq_right hj, eq_one_of_mem_unsharedLists hl hj]
          exact mem_singleton_self 1
    _ = _ := by
        rw [Fintype.card_piFinset]
        refine prod_congr rfl fun g _ => ?_
        rw [Fintype.card_piFinset]
        have : ∀ j, ((if j ∈ unsharedSlots C g then (P g).filter (· ∣ n) else {1}).card) =
            if j ∈ unsharedSlots C g then primeCount (P g) n else 1 := fun j => by
          split_ifs <;> simp [primeCount]
        simp_rw [this]
        rw [Fintype.prod_ite_mem, prod_const]
private lemma pow_mul_pow_le {q₀: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ < 1) (z t: ℕ) :
    q₀ ^ z * (z : ℝ) ^ t ≤ t.factorial / Real.log q₀⁻¹ ^ t := by
  set θ := Real.log q₀⁻¹
  have hθ : 0 < θ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hq₀, hq₀₁⟩)
  have hq : q₀ ^ z = Real.exp (-(θ * z)) := by
    rw [← Real.exp_log (pow_pos hq₀ z), Real.log_pow]
    simp only [θ, Real.log_inv]
    ring_nf
  have h := Real.pow_div_factorial_le_exp _ (mul_nonneg hθ.le (Nat.cast_nonneg z)) t
  rw [hq, le_div_iff₀ (pow_pos hθ t)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  have he := Real.exp_pos (θ * z)
  calc Real.exp (-(θ * z)) * (z : ℝ) ^ t * θ ^ t
      = Real.exp (-(θ * z)) * (θ ^ t * (z : ℝ) ^ t) := by ring
    _ ≤ Real.exp (-(θ * z)) * (Real.exp (θ * z) * t.factorial) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = t.factorial := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
noncomputable def listConst (q₀ : ℝ) (m₀ : ℕ) : ℝ :=
  (m₀ + 1).factorial * max 1 (Real.log q₀⁻¹)⁻¹ ^ (m₀ + 1)
lemma one_le_listConst (q₀: ℝ) (m₀: ℕ): 1 ≤ listConst q₀ m₀ := by
  unfold listConst
  have h₁ : (1 : ℝ) ≤ (m₀ + 1).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
  have h₂ : (1 : ℝ) ≤ max 1 (Real.log q₀⁻¹)⁻¹ ^ (m₀ + 1) := one_le_pow₀ (le_max_left _ _)
  nlinarith
lemma listWeight_le {P: ι → Finset ℕ} {q₀: ℝ} (hq₀: 0 < q₀) (hq₀₁: q₀ < 1)
    {C : ι → Finset (Fin J)} {m₀ : ℕ} (hC : ∀ g, (C g).card ≤ m₀) (n : ℕ) :
    listWeight P q₀ C n ≤ (q₀⁻¹ ^ (J + 1) * listConst q₀ m₀) ^ Fintype.card ι := by
  set θ := Real.log q₀⁻¹
  have hθ : 0 < θ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hq₀, hq₀₁⟩)
  have hgroup : ∀ g, q₀ ^ primeCount (P g) n *
      ((primeCount (P g) n : ℝ) ^ (unsharedSlots C g).card) ≤ listConst q₀ m₀ := by
    intro g
    have ht : (unsharedSlots C g).card ≤ m₀ + 1 := by rw [card_unsharedSlots]; linarith [hC g]
    refine (pow_mul_pow_le hq₀ hq₀₁ _ _).trans ?_
    unfold listConst
    rw [div_eq_mul_inv, ← inv_pow]
    refine mul_le_mul (by exact_mod_cast Nat.factorial_le ht) ?_ (by positivity)
      (by positivity)
    calc θ⁻¹ ^ (unsharedSlots C g).card ≤ max 1 θ⁻¹ ^ (unsharedSlots C g).card :=
          pow_le_pow_left₀ (inv_nonneg.2 hθ.le) (le_max_right _ _) _
      _ ≤ max 1 θ⁻¹ ^ (m₀ + 1) := pow_le_pow_right₀ (le_max_left _ _) ht
  have hq : q₀ ^ ((groupPrimeCount P n : ℤ) - ((J + 1) * Fintype.card ι : ℕ)) =
      (∏ g, q₀ ^ primeCount (P g) n) * (q₀⁻¹ ^ (J + 1)) ^ Fintype.card ι := by
    rw [zpow_sub₀ hq₀.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, pow_mul, ← inv_pow,
      ← inv_pow, groupPrimeCount, prod_pow_eq_pow_sum]
  unfold listWeight
  rw [hq]
  calc (∏ g, q₀ ^ primeCount (P g) n) * (q₀⁻¹ ^ (J + 1)) ^ Fintype.card ι *
        (listCount P C n : ℝ)
      ≤ (∏ g, q₀ ^ primeCount (P g) n) * (q₀⁻¹ ^ (J + 1)) ^ Fintype.card ι *
          ∏ g, (primeCount (P g) n : ℝ) ^ (unsharedSlots C g).card := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast listCount_le_prod P C n
    _ = ∏ g, (q₀⁻¹ ^ (J + 1) * (q₀ ^ primeCount (P g) n *
          (primeCount (P g) n : ℝ) ^ (unsharedSlots C g).card)) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ]
        ring
    _ ≤ ∏ _g : ι, q₀⁻¹ ^ (J + 1) * listConst q₀ m₀ :=
        Finset.prod_le_prod₀ (fun g _ => by positivity) fun g _ =>
          mul_le_mul_of_nonneg_left (hgroup g) (by positivity)
    _ = _ := by rw [prod_const, card_univ]
omit [DecidableEq ι] in
lemma targetMass_le {P: ι → Finset ℕ} {vlo: ℝ} (hvlo: 0 < vlo)
    (hV : ∀ g, vlo ≤ harmonicMass (P g)) {C : ι → Finset (Fin J)} {m₀ : ℕ}
    (hC : ∀ g, (C g).card ≤ m₀) :
    targetMass P C ≤ (max 1 vlo⁻¹ ^ (m₀ + 1)) ^ Fintype.card ι := by
  unfold targetMass
  rw [← card_univ, ← prod_const]
  refine Finset.prod_le_prod₀ (fun g _ => pow_nonneg (inv_nonneg.2 (hvlo.trans_le (hV g)).le) _)
    fun g _ => ?_
  have ht : (unsharedSlots C g).card ≤ m₀ + 1 := by rw [card_unsharedSlots]; linarith [hC g]
  calc (harmonicMass (P g))⁻¹ ^ (unsharedSlots C g).card
      ≤ max 1 vlo⁻¹ ^ (unsharedSlots C g).card := by
        refine pow_le_pow_left₀ (inv_nonneg.2 (hvlo.trans_le (hV g)).le) ?_ _
        exact (inv_anti₀ hvlo (hV g)).trans (le_max_right _ _)
    _ ≤ max 1 vlo⁻¹ ^ (m₀ + 1) := pow_le_pow_right₀ (le_max_left _ _) ht
omit [DecidableEq ι] in
lemma groupPrimeCount_mul_log_two_le {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {n : ℕ} (hn : 1 ≤ n) :
    (groupPrimeCount P n : ℝ) * Real.log 2 ≤ Real.log n := by
  set S := (univ.biUnion P).filter (· ∣ n)
  have hcard : groupPrimeCount P n = S.card := by
    unfold groupPrimeCount primeCount
    rw [show S = univ.biUnion fun g => (P g).filter (· ∣ n) from filter_biUnion _ _ _,
      card_biUnion]
    intro g _ h _ hgh
    exact disjoint_filter_filter (hdisj g h hgh)
  have hprime' : ∀ p ∈ S, p.Prime := fun p hp => by
    obtain ⟨g, -, hpg⟩ := mem_biUnion.1 (mem_filter.1 hp).1
    exact hprime g p hpg
  have hdvd : ∏ p ∈ S, p ∣ n :=
    prod_primes_dvd n (fun p hp => (hprime' p hp).prime) fun p hp => (mem_filter.1 hp).2
  have hle : 2 ^ S.card ≤ n := by
    calc 2 ^ S.card ≤ ∏ p ∈ S, p :=
          pow_card_le_prod S (fun p => p) 2 fun p hp => (hprime' p hp).two_le
      _ ≤ n := Nat.le_of_dvd (by omega) hdvd
  have hle' : ((2 : ℕ) : ℝ) ^ S.card ≤ n := by exact_mod_cast hle
  rw [hcard, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hle')
lemma sharedProduct_mul_slotProduct_le {P: ι → Finset ℕ} {E: ℝ} (hE: 1 ≤ E)
    (hP : ∀ g, ∀ p ∈ P g, (p : ℝ) ≤ E) {C : ι → Finset (Fin J)} {s a : ι → Fin J → ℕ}
    (hs : s ∈ auxLabels P (sharedSlots C)) (ha : a ∈ auxLabels P C) :
    (sharedProduct C s : ℝ) * slotProduct C a ≤ E ^ (J * Fintype.card ι) := by
  have ha' : ∀ g, ∀ i ∈ C g, a g i ∈ P g := fun g i hi => by
    have := mem_auxLabels.1 ha g i
    rwa [ite_eq_left hi] at this
  unfold sharedProduct slotProduct
  push_cast
  rw [← prod_mul_distrib, pow_mul, ← card_univ, ← prod_const]
  refine Finset.prod_le_prod₀ (fun g _ => by positivity) fun g _ => ?_
  have hJ : (sharedSlots C g).card + (C g).card = J := by
    rw [sharedSlots, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have : (C g).card ≤ J := by simpa using card_le_univ (C g)
    omega
  rw [show E ^ J = E ^ (sharedSlots C g).card * E ^ (C g).card by rw [← pow_add, hJ],
    ← prod_const, ← prod_const]
  exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi =>
      hP g _ (mem_of_mem_sharedLabels hs (by simpa [sharedSlots] using hi)))
    (Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => hP g _ (ha' g i hi))
    (by positivity) (prod_nonneg fun _ _ => by positivity)
lemma eventually_restore_scale (A κ K₁: ℝ) (J: ℕ) :
    ∀ᶠ x : ℝ in atTop, 10 ≤ Real.log x ∧ A * Real.log (Real.log x) ≤ Real.log x ∧
      Real.log κ + J * A * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤ Real.log x ∧
      K₁ ≤ Real.log x := by
  set c := |J * A| * 25 + |Real.log κ| + |A| * 25 + 1
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 10,
    Real.tendsto_log_atTop.eventually_ge_atTop (c ^ 2),
    Real.tendsto_log_atTop.eventually_ge_atTop K₁] with x h₁ h₂ h₃
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hc1 : 1 ≤ c := by
    have := abs_nonneg (J * A); have := abs_nonneg (Real.log κ); have := abs_nonneg A
    simp only [c]; linarith
  have hT : Real.log L ≤ 25 * L ^ (0.04 : ℝ) := by
    have := Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 0.04)
    calc Real.log L ≤ L ^ (0.04 : ℝ) / 0.04 := this
      _ = 25 * L ^ (0.04 : ℝ) := by norm_num [div_eq_mul_inv, mul_comm]
  have hT0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hsq : c ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by linarith) hL0.le]
    exact h₂
  have hhalf : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have h04 : L ^ (0.04 : ℝ) ≤ L ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h50 : L ^ (0.04 : ℝ) * L ^ (0.46 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  have hhalf1 : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  refine ⟨h₁, ?_, ?_, h₃⟩
  · calc A * Real.log L ≤ |A| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self A) hT0
      _ ≤ |A| * (25 * L ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hT.trans (by linarith)) (abs_nonneg A)
      _ ≤ c * L ^ (1 / 2 : ℝ) := by
          have : |A| * 25 ≤ c := by
            have := abs_nonneg (J * A); have := abs_nonneg (Real.log κ); simp only [c]; linarith
          nlinarith [Real.rpow_nonneg hL0.le (1 / 2 : ℝ)]
      _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hL0.le _)
      _ = L := hhalf
  · have hJA : J * A * Real.log L * L ^ (0.46 : ℝ) ≤ |J * A| * 25 * L ^ (1 / 2 : ℝ) := by
      calc J * A * Real.log L * L ^ (0.46 : ℝ)
          ≤ |J * A| * Real.log L * L ^ (0.46 : ℝ) := by
            gcongr
            exact le_abs_self _
        _ ≤ |J * A| * (25 * L ^ (0.04 : ℝ)) * L ^ (0.46 : ℝ) := by gcongr
        _ = |J * A| * 25 * L ^ (1 / 2 : ℝ) := by rw [← h50]; ring
    have hκ' : Real.log κ ≤ |Real.log κ| * L ^ (1 / 2 : ℝ) :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hhalf1)
    calc Real.log κ + J * A * Real.log L * L ^ (0.46 : ℝ)
        ≤ (|J * A| * 25 + |Real.log κ|) * L ^ (1 / 2 : ℝ) := by nlinarith
      _ ≤ c * L ^ (1 / 2 : ℝ) := by
          gcongr
          have := abs_nonneg A
          simp only [c]; linarith
      _ ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hL0.le _)
      _ = L := hhalf
lemma sharedProduct_mul_slotProduct_le_of_scale {x κ A: ℝ} (hx0: 0 < x) (hκ: 1 < κ)
    {P : ι → Finset ℕ} (hP : ∀ g, ∀ p ∈ P g, (p : ℝ) ≤ Real.exp (Real.log x ^ (0.46 : ℝ)))
    (hs : (Fintype.card ι : ℝ) ≤ A * Real.log (Real.log x))
    (hκT : Real.log κ + J * A * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤
      Real.log x)
    {C : ι → Finset (Fin J)} {s a : ι → Fin J → ℕ} (hs' : s ∈ auxLabels P (sharedSlots C))
    (ha : a ∈ auxLabels P C) :
    (sharedProduct C s : ℝ) * slotProduct C a ≤ x / κ := by
  set L := Real.log x
  set E := Real.exp (L ^ (0.46 : ℝ))
  have hL46 : 0 ≤ L ^ (0.46 : ℝ) := by
    rcases le_or_gt 0 L with hL | hL
    · exact Real.rpow_nonneg hL _
    · rw [Real.rpow_def_of_neg hL]
      exact mul_nonneg (Real.exp_pos _).le (by
        have := Real.cos_nonneg_of_mem_Icc (x := 0.46 * Real.pi) ⟨by nlinarith [Real.pi_pos],
          by nlinarith [Real.pi_pos]⟩
        exact this)
  have hE1 : 1 ≤ E := Real.one_le_exp hL46
  have hEJ : κ * E ^ (J * Fintype.card ι) ≤ x := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < κ), ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_log hx0, Real.exp_le_exp]
    have : ((J * Fintype.card ι : ℕ) : ℝ) * L ^ (0.46 : ℝ) ≤
        J * A * Real.log L * L ^ (0.46 : ℝ) := by
      push_cast
      rw [mul_assoc (J : ℝ) A]
      gcongr
    linarith
  rw [le_div_iff₀ (by linarith)]
  have := sharedProduct_mul_slotProduct_le hE1 hP hs' ha
  nlinarith
omit [DecidableEq ι] in
lemma groupPrimeCount_le_of_scale {P: ι → Finset ℕ} (hprime: ∀ g, ∀ p ∈ P g, p.Prime)
    (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h)) {x : ℝ} (hx0 : 0 < x)
    (hL10 : 10 ≤ Real.log x) {m : ℕ} (hm1 : 1 ≤ m) (hm : (m : ℝ) ≤ 2 * x ^ 2) :
    (groupPrimeCount P m : ℝ) ≤ 3 * Real.log x := by
  have h := groupPrimeCount_mul_log_two_le hprime hdisj hm1
  have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlm : Real.log m ≤ Real.log 2 + 2 * Real.log x := by
    calc Real.log m ≤ Real.log (2 * x ^ 2) := Real.log_le_log (by exact_mod_cast hm1) hm
      _ = Real.log 2 + 2 * Real.log x := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h0 := Nat.cast_nonneg (α := ℝ) (groupPrimeCount P m)
  nlinarith
lemma restore_final_le {L κK M₀ B₀ cT cΛ vlo Q Tm Λ H Z Y: ℝ} (hL: 1 ≤ L) (hκK: 0 ≤ κK)
    (hM₀ : 0 ≤ M₀) (hvlo : 0 < vlo) (hY : 0 < Y) (hTm0 : 0 ≤ Tm) (hTm : Tm ≤ L ^ cT)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ L ^ cΛ) (hH0 : 0 ≤ H) (hH : H ≤ 3 * L) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ Q * L) (hQ0 : 0 ≤ Q) (hK₁ : 6 * |M₀| * Q / vlo ≤ L) :
    2 * (Tm ^ 2 * κK * M₀ * L * L ^ B₀ * Λ ^ 2) * H * (Y / vlo * Z) ≤
      κK * L ^ (2 * cT + 2 * cΛ + B₀ + 4) * Y := by
  have hL0 : 0 < L := by linarith
  have hQ : 0 ≤ Q * L := hZ0.trans hZ
  have hX : Tm ^ 2 * κK * M₀ * L * L ^ B₀ * Λ ^ 2 ≤
      (L ^ cT) ^ 2 * κK * M₀ * L * L ^ B₀ * (L ^ cΛ) ^ 2 := by
    gcongr
  have hX'0 : 0 ≤ (L ^ cT) ^ 2 * κK * M₀ * L * L ^ B₀ * (L ^ cΛ) ^ 2 := by positivity
  have hpow : ∀ c : ℝ, L ^ (2 * cT + 2 * cΛ + B₀ + c) =
      L ^ cT * L ^ cT * (L ^ cΛ * L ^ cΛ) * L ^ B₀ * L ^ c := fun c => by
    rw [show 2 * cT + 2 * cΛ + B₀ + c = cT + cT + (cΛ + cΛ) + B₀ + c by ring]
    simp only [Real.rpow_add hL0]
  calc _ ≤ 2 * ((L ^ cT) ^ 2 * κK * M₀ * L * L ^ B₀ * (L ^ cΛ) ^ 2) * (3 * L) *
        (Y / vlo * (Q * L)) := by
        gcongr
    _ = κK * Y * (L ^ (2 * cT + 2 * cΛ + B₀ + 3) * (6 * M₀ * Q / vlo)) := by
        rw [hpow, show (3 : ℝ) = 1 + 1 + 1 by norm_num]
        simp only [Real.rpow_add hL0, Real.rpow_one]
        field_simp
        ring
    _ ≤ κK * Y * (L ^ (2 * cT + 2 * cΛ + B₀ + 3) * L) := by
        gcongr
        refine le_trans ?_ hK₁
        have := le_abs_self M₀
        gcongr
    _ = κK * L ^ (2 * cT + 2 * cΛ + B₀ + 4) * Y := by
        rw [hpow, hpow, show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add hL0 3 1,
          Real.rpow_one]
        ring
lemma sharedLabels_nonempty {P: ι → Finset ℕ} (hV: ∀ g, 0 < harmonicMass (P g))
    (C : ι → Finset (Fin J)) : (auxLabels P (sharedSlots C)).Nonempty := by
  have hne : ∀ g, (P g).Nonempty := fun g => by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hV g
    rw [h, harmonicMass, sum_empty] at this
    exact lt_irrefl 0 this
  refine ⟨fun g i => if i ∈ C g then 1 else (hne g).choose, mem_auxLabels.2 fun g i => ?_⟩
  by_cases hi : i ∈ C g
  · rw [ite_eq_right (by simp [sharedSlots, hi]), ite_eq_left hi]
    exact mem_singleton_self 1
  · rw [ite_eq_left (by simp [sharedSlots, hi]), ite_eq_right hi]
    exact (hne g).choose_spec
lemma sharedProduct_mul_le_floor {x κ: ℝ} (hx0: 0 < x) (hκ: 1 < κ) {Ψ: ℝ → ℝ}
    (hsupp : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) {DR DC w : ℕ}
    (hD : (DR : ℝ) * DC ≤ x / κ) (hψ : Ψ (w / (x * DC)) ≠ 0) : DR * w ≤ ⌊x ^ 2⌋₊ := by
  have hDC0 : (0 : ℝ) < DC := by
    by_contra h
    have : (DC : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, mul_zero, div_zero] at hψ
    have := (hsupp 0 hψ).1
    have : (0 : ℝ) < κ⁻¹ := by positivity
    linarith
  have hw := (hsupp _ hψ).2
  rw [div_le_iff₀ (by positivity)] at hw
  refine Nat.le_floor ?_
  push_cast
  calc (DR : ℝ) * w ≤ DR * (κ * (x * DC)) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ = κ * x * ((DR : ℝ) * DC) := by ring
    _ ≤ κ * x * (x / κ) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = x ^ 2 := by field_simp
theorem norm_physSum_sub_stripSum_le_of_scale {q₀ c₀ C₀ vlo vhi B₀ κ M₀ x: ℝ} (hq₀: 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (hκ : 1 < κ) {m₀ : ℕ} (hx0 : 0 < x)
    (hL10 : 10 ≤ Real.log x)
    (hAT : 2 * |C₀| * Real.log (Real.log x) ≤ Real.log x)
    (hκT : Real.log κ + J * (2 * |C₀|) * Real.log (Real.log x) * Real.log x ^ (0.46 : ℝ) ≤
      Real.log x)
    (hK₁ : 6 * |M₀| * (J ^ 2 + 6 * J + J * m₀ + 3 * m₀) / vlo ≤ Real.log x)
    {P : ι → Finset ℕ} {big : Finset ι} (hadm : GroupAdmissible c₀ C₀ vlo vhi x P big)
    {C : ι → Finset (Fin J)} (hC : ∀ g, (C g).card ≤ m₀)
    {K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ} {κK : ℝ}
    (hK : ∀ p p' a, ‖K p p' a‖ ≤ κK) (hKpad : ∀ p p' a, K p p' a = K (pad C p) (pad C p') a)
    {F G : ℕ → ℝ} {Ψ : ℝ → ℝ} (hF : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ 3 → |F n| ≤ Real.log x)
    (hFinv : ∀ p ∈ Finset.univ.biUnion P, ∀ n, F (p * n) = F n)
    (hG : CoreAdmissible B₀ x P G) (hΨ : ∀ y, |Ψ y| ≤ M₀)
    (hsupp : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) :
    ‖physSum x q₀ P C K F G Ψ - stripSum x q₀ P C K F G Ψ‖ ≤
      κK * Real.log x ^ (2 * (2 * |C₀| * Real.log (max 1 vlo⁻¹ ^ (m₀ + 1))) +
        2 * (2 * |C₀| * Real.log (q₀⁻¹ ^ (J + 1) * listConst q₀ m₀)) + B₀ + 4) *
        Real.exp (-Real.log x ^ (0.27 : ℝ)) := by
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    by_contra h
    have : Real.log x ≤ 0 := Real.log_nonpos hx0.le (by linarith)
    linarith
  obtain ⟨hdisj, hP, hV, hs⟩ := groupAdmissible_facts hL1 hadm
  have hprime : ∀ g, ∀ p ∈ P g, p.Prime := fun g p hp => (hP g p hp).1
  have hV0 : ∀ g, 0 < harmonicMass (P g) := fun g => hvlo.trans_le (hV g)
  have hT0 : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  have hs' : (Fintype.card ι : ℝ) ≤ 2 * |C₀| * Real.log (Real.log x) := by
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ hT0)
    linarith [le_abs_self C₀]
  have hsL : (Fintype.card ι : ℝ) ≤ Real.log x := hs'.trans hAT
  have hedge : ∀ s' ∈ auxLabels P (sharedSlots C), ∀ a ∈ auxLabels P C,
      (sharedProduct C s' : ℝ) * slotProduct C a ≤ x / κ := fun s' hs₁ a ha =>
    sharedProduct_mul_slotProduct_le_of_scale hx0 hκ (fun g p hp => (hP g p hp).2.2) hs' hκT
      hs₁ ha
  have hDC : ∀ a ∈ auxLabels P C, (slotProduct C a : ℝ) ≤ x / κ := by
    intro a ha
    obtain ⟨s₀, hs₀⟩ := sharedLabels_nonempty hV0 C
    have h1 : (1 : ℝ) ≤ sharedProduct C s₀ := by
      exact_mod_cast sharedProduct_pos hprime hs₀
    have := hedge s₀ hs₀ a ha
    have h0 : (0 : ℝ) ≤ slotProduct C a := Nat.cast_nonneg _
    nlinarith
  have hxκ : x / κ ≤ x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hF' : ∀ n, 1 ≤ n → n ≤ ⌊x ^ 2⌋₊ → |F n| ≤ Real.log x := fun n hn hnN => by
    refine hF n hn ?_
    have : (n : ℝ) ≤ x ^ 2 := (Nat.le_floor_iff (by positivity)).1 hnN
    nlinarith
  have hG' : ∀ n, |G n| ≤ Real.log x ^ B₀ := fun n => by
    rw [abs_of_nonneg (hG.2 n).1]
    exact (hG.2 n).2
  have hμ : ∀ g, ∀ p ∈ P g, (harmonicMass (P g) * p)⁻¹ ≤
      Real.exp (-Real.log x ^ (0.27 : ℝ)) / vlo := by
    intro g p hp
    have hp₁ := (hP g p hp).2.1
    rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul (hV g) hp₁ (Real.exp_pos _).le (hV0 g).le)
      |>.trans_eq (by ring)
  have hΩ₁ : ∀ w ∈ Icc 1 ⌊x ^ 2⌋₊, (groupPrimeCount P w : ℝ) ≤ 3 * Real.log x := by
    intro w hw
    obtain ⟨hw₁, hwN⟩ := mem_Icc.1 hw
    have hw' : (w : ℝ) ≤ x ^ 2 := (Nat.le_floor_iff (by positivity)).1 hwN
    exact groupPrimeCount_le_of_scale hprime hdisj hx0 hL10 hw₁ (by nlinarith)
  have hΩ₂ : ∀ a ∈ auxLabels P C, ∀ w ∈ Icc 1 ⌊x ^ 2⌋₊,
      (groupPrimeCount P (w + slotProduct C a) : ℝ) ≤ 3 * Real.log x := by
    intro a ha w hw
    obtain ⟨hw₁, hwN⟩ := mem_Icc.1 hw
    have hw' : (w : ℝ) ≤ x ^ 2 := (Nat.le_floor_iff (by positivity)).1 hwN
    refine groupPrimeCount_le_of_scale hprime hdisj hx0 hL10 (by omega) ?_
    push_cast
    linarith [hDC a ha]
  have hsupp' : ∀ a ∈ auxLabels P C, ∀ s' ∈ auxLabels P (sharedSlots C), ∀ w : ℕ,
      Ψ (w / (x * slotProduct C a)) ≠ 0 → sharedProduct C s' * w ≤ ⌊x ^ 2⌋₊ :=
    fun a ha s' hs₁ w hψ => sharedProduct_mul_le_floor hx0 hκ hsupp (hedge s' hs₁ a ha) hψ
  have hmain := norm_physSum_sub_stripSum_le hprime hdisj hV0 hq₀ hq₀₁.le hC hK hKpad hΨ
    hL0.le hF' hFinv hG' (coreAdmissible_mul_prime hG hprime)
    (by positivity : (0 : ℝ) ≤ Real.exp (-Real.log x ^ (0.27 : ℝ)) / vlo) hμ
    (listWeight_le hq₀ hq₀₁ hC) hΩ₁ hΩ₂ hsupp'
  refine hmain.trans ?_
  have hbΛ : 1 ≤ q₀⁻¹ ^ (J + 1) * listConst q₀ m₀ := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_inv_iff₀.2 ⟨hq₀, hq₀₁.le⟩)) (one_le_listConst q₀ m₀)
  have hbT : 1 ≤ max 1 vlo⁻¹ ^ (m₀ + 1) := one_le_pow₀ (le_max_left _ _)
  have hκK : 0 ≤ κK := (norm_nonneg _).trans (hK (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hΨ 0)
  have hharm : ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊, (1 : ℝ) / w ≤ 3 * Real.log x := by
    have h := OneSided.sum_Icc_inv_le ⌊x ^ 2⌋₊
    simp only [one_div]
    have hN : Real.log ⌊x ^ 2⌋₊ ≤ 2 * Real.log x := by
      rcases Nat.eq_zero_or_pos ⌊x ^ 2⌋₊ with hN | hN
      · rw [hN, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log ⌊x ^ 2⌋₊ ≤ Real.log (x ^ 2) :=
            Real.log_le_log (by exact_mod_cast hN) (Nat.floor_le (by positivity))
          _ = 2 * Real.log x := by rw [Real.log_pow]; push_cast; ring
    linarith
  have hcount : (Fintype.card ι : ℝ) * J ^ 2 +
      J * (2 * (3 * Real.log x) + m₀ * Fintype.card ι) + m₀ * (3 * Real.log x) ≤
      (J ^ 2 + 6 * J + J * m₀ + 3 * m₀) * Real.log x := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hsL (sq_nonneg (J : ℝ)),
      mul_le_mul_of_nonneg_left hsL (mul_nonneg hJ hm)]
  exact restore_final_le hL1 hκK hM₀ hvlo (Real.exp_pos _) (targetMass_nonneg hV0 C)
    ((targetMass_le hvlo hV hC).trans (pow_le_rpow_mul_log hbT hL0 hs'))
    (pow_nonneg (by linarith) _) (pow_le_rpow_mul_log hbΛ hL0 hs')
    (sum_nonneg fun w _ => by positivity) hharm (by positivity) hcount (by positivity) hK₁
theorem exists_eventually_norm_physSum_sub_stripSum_le (q₀ c₀ C₀ vlo vhi B₀ κ M₀: ℝ)
    (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (hκ : 1 < κ) (m₀ J : ℕ) :
    ∃ Cr : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (C : ι → Finset (Fin J)), (∀ g, (C g).card ≤ m₀) →
        ∀ (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
          (κK : ℝ), (∀ p p' a, ‖K p p' a‖ ≤ κK) →
          (∀ p p' a, K p p' a = K (pad C p) (pad C p') a) →
        ∀ (F G : ℕ → ℝ) (Ψ : ℝ → ℝ),
          (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ 3 → |F n| ≤ Real.log x) →
          (∀ p ∈ Finset.univ.biUnion P, ∀ n, F (p * n) = F n) →
          CoreAdmissible B₀ x P G → (∀ y, |Ψ y| ≤ M₀) → (∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) →
          ‖physSum x q₀ P C K F G Ψ - stripSum x q₀ P C K F G Ψ‖ ≤
            κK * Real.log x ^ Cr * Real.exp (-Real.log x ^ (0.27 : ℝ)) := by
  refine ⟨2 * (2 * |C₀| * Real.log (max 1 vlo⁻¹ ^ (m₀ + 1))) +
    2 * (2 * |C₀| * Real.log (q₀⁻¹ ^ (J + 1) * listConst q₀ m₀)) + B₀ + 4, ?_⟩
  filter_upwards [eventually_restore_scale (2 * |C₀|) κ
      (6 * |M₀| * (J ^ 2 + 6 * J + J * m₀ + 3 * m₀) / vlo) J, eventually_gt_atTop 0]
    with x ⟨hL10, hAT, hκT, hK₁⟩ hx0 ι _ _ P big hadm C hC K κK hK hKpad F G Ψ hF hFinv hG
      hΨ hsupp
  exact norm_physSum_sub_stripSum_le_of_scale hq₀ hq₀₁ hvlo hκ hx0 hL10 hAT hκT hK₁ hadm hC
    hK hKpad hF hFinv hG hΨ hsupp
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
namespace Restore
open Finset
variable {ι: Type} [Fintype ι] [DecidableEq ι] {J: ℕ}
omit [Fintype ι] [DecidableEq ι] in
lemma unsharedSlots_empty (g: ι) :
    unsharedSlots (fun _ => (∅ : Finset (Fin J))) g = {Fin.last J} := by
  simp [unsharedSlots]
lemma auxLabels_empty (P: ι → Finset ℕ) :
    auxLabels P (fun _ => (∅ : Finset (Fin J))) = {fun _ _ => 1} := by
  ext a
  simp only [auxLabels, Fintype.mem_piFinset, notMem_empty, ite_false, mem_singleton,
    funext_iff]
lemma card_slotLists_empty (P: ι → Finset ℕ) (n: ℕ) :
    (slotLists P (unsharedSlots (fun _ => (∅ : Finset (Fin J)))) n).card =
      ∏ g, primeCount (P g) n := by
  have h : slotLists P (unsharedSlots (fun _ => (∅ : Finset (Fin J)))) n =
      Fintype.piFinset fun g => Fintype.piFinset fun j : Fin (J + 1) =>
        if j = Fin.last J then (P g).filter (· ∣ n) else {1} := by
    ext l
    simp only [slotLists, unsharedSlots_empty, mem_filter, Fintype.mem_piFinset,
      mem_singleton, coe_singleton, Set.injOn_singleton, true_and, forall_eq]
    constructor
    · rintro ⟨h₁, h₂⟩ g j
      have := h₁ g j
      split_ifs at this ⊢ with hj
      · subst hj
        exact mem_filter.2 ⟨this, h₂ g⟩
      · exact this
    · intro h
      refine ⟨fun g j => ?_, fun g => ?_⟩
      · have := h g j
        split_ifs at this ⊢ with hj
        · exact (mem_filter.1 this).1
        · exact this
      · have := h g (Fin.last J)
        rw [ite_eq_left rfl] at this
        exact (mem_filter.1 this).2
  rw [h, Fintype.card_piFinset]
  refine prod_congr rfl fun g _ => ?_
  rw [Fintype.card_piFinset, Fintype.prod_eq_single (Fin.last J) fun j hj => by simp [hj]]
  simp [primeCount]
lemma markedWeight_eq_listDamping_mul (P: ι → Finset ℕ) (q₀: ℝ) (n: ℕ) :
    markedWeight Finset.univ q₀ P n =
      listDamping P q₀ (fun _ => (∅ : Finset (Fin J))) n *
        (slotLists P (unsharedSlots (fun _ => (∅ : Finset (Fin J)))) n).card := by
  rw [card_slotLists_empty]
  unfold markedWeight listDamping groupPrimeCount
  simp only [unsharedSlots_empty, card_singleton, Nat.cast_one, sum_const, card_univ,
    pow_one, nsmul_eq_mul, mul_one]
  push_cast
  rw [mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun g _ => by ring
lemma stripSum_raw_eq {x q₀ κ: ℝ} (hx: 0 < x) (hκx: κ * x ≤ x ^ 2) (P: ι → Finset ℕ)
    (F G : ℕ → ℝ) {Ψ : ℝ → ℝ} (hsupp : ∀ y, Ψ y ≠ 0 → κ⁻¹ ≤ y ∧ y ≤ κ) :
    stripSum x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ =
      ((∑ w ∈ Icc 1 ⌊κ * x⌋₊, Ψ (w / x) / w * F w * G (w + 1) *
        markedWeight Finset.univ q₀ P w * markedWeight Finset.univ q₀ P (w + 1) : ℝ) : ℂ) := by
  unfold stripSum
  rw [auxLabels_empty, sum_singleton]
  have hμ : labelMass P (fun _ => (∅ : Finset (Fin J))) (fun _ _ => 1) = 1 := by
    simp [labelMass]
  have hD : slotProduct (fun _ => (∅ : Finset (Fin J))) (fun (_ : ι) (_ : Fin J) => 1) = 1 := by
    simp [slotProduct]
  rw [hμ, hD, Complex.ofReal_one, one_mul, Complex.ofReal_sum]
  symm
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.floor_le_floor hκx)) (fun w hw hw' => ?_)
    |>.trans (sum_congr rfl fun w _ => ?_)
  · have hlt : ⌊κ * x⌋₊ < w := by
      by_contra h
      exact hw' (mem_Icc.2 ⟨(mem_Icc.1 hw).1, not_lt.1 h⟩)
    have hw0 : (0 : ℝ) < w := by
      have := (mem_Icc.1 hw).1
      exact_mod_cast (show 0 < w by omega)
    have hwx : κ < w / x := by
      rw [lt_div_iff₀ hx]
      rcases le_or_gt 0 (κ * x) with hκ0 | hκ0
      · exact (Nat.floor_lt hκ0).1 hlt
      · linarith
    have hψ : Ψ (w / x) = 0 := by
      by_contra h
      linarith [(hsupp _ h).2]
    rw [hψ]
    simp
  · rw [markedWeight_eq_listDamping_mul P q₀ w, markedWeight_eq_listDamping_mul P q₀ (w + 1)]
    simp only [Nat.cast_one, mul_one, sum_const, nsmul_eq_mul]
    push_cast
    ring
omit [Fintype ι] [DecidableEq ι] in
lemma pad_invariant_one (p p' : ι → Fin (J + 1) → ℕ) (a: ι → Fin J → ℕ) :
    (fun _ _ _ => (1 : ℂ)) p p' a =
      (fun _ _ _ => (1 : ℂ)) (pad (fun _ => (∅ : Finset (Fin J))) p)
        (pad (fun _ => (∅ : Finset (Fin J))) p') a :=
  rfl
lemma stripSum_comparison_eq (x q₀: ℝ) (P: ι → Finset ℕ) (A B: ι → Finset (Fin J))
    (β : ℂ) (φ φ' ψ ψ' : ℕ → ℂ) (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) :
    stripSum x q₀ P (fun h => A h ∪ B h)
        (fun p p' a => β * φ (slotProduct A a) * φ' (slotProduct B a) *
          ψ (slotProduct A fun h i => p' h i.castSucc) *
          ψ' (slotProduct B fun h i => p h i.castSucc)) F G Ψ =
      β * strippedComparison x q₀ P A B φ φ' ψ ψ' F G Ψ := by
  unfold stripSum strippedComparison markedListWeight
  dsimp only
  have key : ∀ (a : ι → Fin J → ℕ) (S S' : Finset (ι → Fin (J + 1) → ℕ)),
      ∑ l ∈ S, ∑ l' ∈ S', β * φ (slotProduct A a) * φ' (slotProduct B a) *
          ψ (slotProduct A fun h i => l' h i.castSucc) *
          ψ' (slotProduct B fun h i => l h i.castSucc) =
        β * φ (slotProduct A a) * φ' (slotProduct B a) *
          ((∑ l ∈ S, ψ' (slotProduct B fun h i => l h i.castSucc)) *
            ∑ l' ∈ S', ψ (slotProduct A fun h i => l' h i.castSucc)) := by
    intro a S S'
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l' _ => by ring
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [key]
  unfold listDamping labelMass
  push_cast
  ring
omit [DecidableEq ι] in
lemma pad_invariant_comparison (A B: ι → Finset (Fin J)) (β: ℂ) (φ φ' ψ ψ' : ℕ → ℂ)
    (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    β * φ (slotProduct A a) * φ' (slotProduct B a) *
        ψ (slotProduct A fun h i => p' h i.castSucc) *
        ψ' (slotProduct B fun h i => p h i.castSucc) =
      β * φ (slotProduct A a) * φ' (slotProduct B a) *
        ψ (slotProduct A fun h i => pad (fun h => A h ∪ B h) p' h i.castSucc) *
        ψ' (slotProduct B fun h i => pad (fun h => A h ∪ B h) p h i.castSucc) := by
  have hA : (slotProduct A fun h i => p' h i.castSucc) =
      slotProduct A fun h i => pad (fun h => A h ∪ B h) p' h i.castSucc := by
    unfold slotProduct
    refine prod_congr rfl fun h _ => prod_congr rfl fun i hi => ?_
    exact (ite_eq_left (castSucc_mem_unsharedSlots.2 (mem_union_left _ hi))).symm
  have hB : (slotProduct B fun h i => p h i.castSucc) =
      slotProduct B fun h i => pad (fun h => A h ∪ B h) p h i.castSucc := by
    unfold slotProduct
    refine prod_congr rfl fun h _ => prod_congr rfl fun i hi => ?_
    exact (ite_eq_left (castSucc_mem_unsharedSlots.2 (mem_union_right _ hi))).symm
  rw [hA, hB]
end Restore
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter
theorem exists_norm_cutoffPairing_raw_sub_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ)
    (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ) (M : ℕ → ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (hκ : 1 < κ) (J : ℕ) :
    ∃ Cr : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
          ‖cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
                (centeredCore x q a u v Bc) G Ψ -
              (twoSidedSum x q q₀ κ a u v Bc P G Ψ : ℂ)‖ ≤
            Real.log x ^ Cr * Real.exp (-Real.log x ^ (0.27 : ℝ)) := by
  obtain ⟨Cr, hCr⟩ := Restore.exists_eventually_norm_physSum_sub_stripSum_le q₀ c₀ C₀ vlo vhi
    B₀ κ (M 0) hq₀ hq₀₁ hvlo hκ 0 J
  refine ⟨Cr, ?_⟩
  filter_upwards [hCr, eventually_abs_centeredCore_le_log q alo ahi K₀ CN c d hq hq₁
      halo hc, Restore.eventually_centeredCore_mul_prime q c₀ C₀ vlo vhi alo ahi K₀ CN c d hahi
      hc, eventually_ge_atTop κ]
    with x hx hF hFinv hxκ ι _ _ P big hadm r a u v Bc G Ψ hin hsl hBc hco hcu
  have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hxκ
  have hΨ : ∀ y, |Ψ y| ≤ M 0 := fun y => by simpa using hcu.2.2 0 y
  have h := hx P big hadm (fun _ => ∅) (fun g => by simp) (fun _ _ _ => 1) 1
    (fun _ _ _ => by simp) (fun p p' a => Restore.pad_invariant_one p p' a)
    (centeredCore x q a u v Bc) G Ψ (hF r a u v Bc hin hsl hBc)
    (hFinv P big hadm r a u v Bc hin hsl) hco hΨ hcu.2.1
  rw [one_mul] at h
  have hraw : (twoSidedSum x q q₀ κ a u v Bc P G Ψ : ℂ) =
      Restore.stripSum x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1)
        (centeredCore x q a u v Bc) G Ψ :=
    (Restore.stripSum_raw_eq hx0 (by nlinarith) P _ G hcu.2.1).symm
  rw [hraw]
  exact h
theorem exists_norm_cutoffPairing_sub_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ)
    (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ) (M : ℕ → ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀)
    (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (hκ : 1 < κ) (m₀ J : ℕ) :
    ∃ Cr : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
          (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
          ∀ (Aν Bν : ι → Finset (Fin J)) (β : ℂ) (φ φ' ψ ψ' : ℕ → ℂ) (U U' : ℝ),
            ComparisonPattern m₀ big Aν Bν φ φ' ψ ψ' U U' →
            ‖cutoffPairing x q₀ P (fun h => Aν h ∪ Bν h)
                  (comparisonKernel Aν Bν β φ φ' ψ ψ') (centeredCore x q a u v Bc) G Ψ -
                β * strippedComparison x q₀ P Aν Bν φ φ' ψ ψ' (centeredCore x q a u v Bc) G Ψ‖ ≤
              ‖β‖ * Real.log x ^ Cr * Real.exp (-Real.log x ^ (0.27 : ℝ)) := by
  obtain ⟨Cr, hCr⟩ := Restore.exists_eventually_norm_physSum_sub_stripSum_le q₀ c₀ C₀ vlo vhi
    B₀ κ (M 0) hq₀ hq₀₁ hvlo hκ m₀ J
  refine ⟨Cr, ?_⟩
  filter_upwards [hCr, eventually_abs_centeredCore_le_log q alo ahi K₀ CN c d hq hq₁
      halo hc, Restore.eventually_centeredCore_mul_prime q c₀ C₀ vlo vhi alo ahi K₀ CN c d hahi
      hc]
    with x hx hF hFinv ι _ _ P big hadm r a u v Bc G Ψ hin hsl hBc hco hcu Aν Bν β φ φ' ψ ψ'
      U U' hpat
  have hΨ : ∀ y, |Ψ y| ≤ M 0 := fun y => by simpa using hcu.2.2 0 y
  have h := hx P big hadm (fun h => Aν h ∪ Bν h) (fun g => (hpat.1 g).2)
    (comparisonKernel Aν Bν β φ φ' ψ ψ') ‖β‖ (norm_comparisonKernel_le hpat.2.2.2.1)
    (fun p p' a => Restore.pad_invariant_comparison Aν Bν β φ φ' ψ ψ' p p' a)
    (centeredCore x q a u v Bc) G Ψ (hF r a u v Bc hin hsl hBc)
    (hFinv P big hadm r a u v Bc hin hsl) hco hΨ hcu.2.1
  rw [← Restore.stripSum_comparison_eq]
  exact h
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter
theorem eventually_raw_add_comparison_le (hG: GraphTransference)
    (q q₀ c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (B₀ κ CΨ : ℝ)
    (M : ℕ → ℝ) (A : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    (hc₀ : 0 < c₀) (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (_hal : alo ≤ ahi)
    (hahi : ahi < 1 / 5) (hc : 0 < c) (hκ : 1 < κ) :
    ∃ (m₀ J : ℕ) (C₁ CG : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∃ (N : ℕ) (Aν Bν : Fin N → ι → Finset (Fin J)) (β : Fin N → ℂ)
          (φ φ' ψ ψ' : Fin N → ℕ → ℂ) (U U' : Fin N → ℝ),
          (∀ ν, ComparisonPattern m₀ big (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) (U ν)
            (U' ν)) ∧
          ∑ ν, ‖β ν‖ ≤ Real.log x ^ C₁ ∧
          ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ)
            (G : ℕ → ℝ) (Ψ : ℝ → ℝ),
            InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
            (∀ Q, |Bc Q| ≤ 1) → CoreAdmissible B₀ x P G → CutoffAdmissible κ CΨ M x Ψ →
            ‖(twoSidedSum x q q₀ κ a u v Bc P G Ψ : ℂ) +
                ∑ ν, β ν * strippedComparison x q₀ P (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)
                  (centeredCore x q a u v Bc) G Ψ‖ ≤
              CG * Real.log x ^ (-A) := by
  obtain ⟨m₀, J, C₁, Cres, hres⟩ := eventually_norm_cutoffPairing_family_le hG q q₀ c₀ C₀ vlo
    vhi alo ahi K₀ CN c d B₀ κ CΨ M A hq hq₁ hq₀ hq₀₁ hc₀ hvlo halo hc hκ
  obtain ⟨Cr, hraw⟩ := exists_norm_cutoffPairing_raw_sub_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN
    c d B₀ κ CΨ M hq hq₁ hq₀ hq₀₁ hvlo halo hahi hc hκ J
  obtain ⟨Cr', hcmp⟩ := exists_norm_cutoffPairing_sub_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d
    B₀ κ CΨ M hq hq₁ hq₀ hq₀₁ hvlo halo hahi hc hκ m₀ J
  refine ⟨m₀, J, C₁, Cres + 2, ?_⟩
  filter_upwards [hres, hraw, hcmp,
    OneSided.eventually_mul_rpow_mul_exp_le (by norm_num : (0 : ℝ) < 0.27) 1 Cr A,
    OneSided.eventually_mul_rpow_mul_exp_le (by norm_num : (0 : ℝ) < 0.27) 1 (C₁ + Cr') A,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hres hraw hcmp he₁ he₂ hL
  intro ι _ _ P big hadm
  obtain ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U', hpat, hβ, hbd⟩ := hres P big hadm
  refine ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U', hpat, hβ, ?_⟩
  intro r a u v Bc G Ψ hin hsl hBc hco hcu
  set F := centeredCore x q a u v Bc
  set L := Real.log x
  set e := Real.exp (-L ^ (0.27 : ℝ))
  have h₀ := hbd r a u v Bc G Ψ hin hsl hBc hco hcu
  have h₁ := hraw P big hadm r a u v Bc G Ψ hin hsl hBc hco hcu
  have h₂ := fun ν => hcmp P big hadm r a u v Bc G Ψ hin hsl hBc hco hcu (Aν ν) (Bν ν) (β ν)
    (φ ν) (φ' ν) (ψ ν) (ψ' ν) (U ν) (U' ν) (hpat ν)
  rw [one_mul] at he₁ he₂
  have hid : (twoSidedSum x q q₀ κ a u v Bc P G Ψ : ℂ) +
        ∑ ν, β ν * strippedComparison x q₀ P (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) F G Ψ =
      (cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ +
          ∑ ν, cutoffPairing x q₀ P (fun h => Aν ν h ∪ Bν ν h)
            (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)) F G Ψ) -
        (cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ -
          (twoSidedSum x q q₀ κ a u v Bc P G Ψ : ℂ)) -
        ∑ ν, (cutoffPairing x q₀ P (fun h => Aν ν h ∪ Bν ν h)
            (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)) F G Ψ -
          β ν * strippedComparison x q₀ P (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) F G Ψ) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  calc _ ≤ ‖cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ +
            ∑ ν, cutoffPairing x q₀ P (fun h => Aν ν h ∪ Bν ν h)
              (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)) F G Ψ‖ +
          ‖cutoffPairing x q₀ P (fun _ => (∅ : Finset (Fin J))) (fun _ _ _ => 1) F G Ψ -
            (twoSidedSum x q q₀ κ a u v Bc P G Ψ : ℂ)‖ +
          ∑ ν, ‖cutoffPairing x q₀ P (fun h => Aν ν h ∪ Bν ν h)
              (comparisonKernel (Aν ν) (Bν ν) (β ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν)) F G Ψ -
            β ν * strippedComparison x q₀ P (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν) (ψ' ν) F G Ψ‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    _ ≤ Cres * L ^ (-A) + L ^ Cr * e + ∑ ν, ‖β ν‖ * L ^ Cr' * e := add_le_add (add_le_add h₀ h₁) (Finset.sum_le_sum fun ν _ => h₂ ν)
    _ = Cres * L ^ (-A) + L ^ Cr * e + (∑ ν, ‖β ν‖) * (L ^ Cr' * e) := by
        rw [Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun ν _ => by ring)
    _ ≤ Cres * L ^ (-A) + L ^ (-A) + L ^ C₁ * (L ^ Cr' * e) := by
        gcongr
    _ = Cres * L ^ (-A) + L ^ (-A) + L ^ (C₁ + Cr') * e := by
        rw [Real.rpow_add hL]
        ring
    _ ≤ Cres * L ^ (-A) + L ^ (-A) + L ^ (-A) := by gcongr
    _ = (Cres + 2) * L ^ (-A) := by ring
end Erdos408.TwoSided
end

section
namespace Erdos408
open Filter TwoSided
theorem twoSidedCorrelation_of_graphTransference (hG: GraphTransference) :
    TwoSidedCorrelation := by
  intro q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ κ CΨ M A hq hq₁ hq₀ hq₀₁ hc₀ hvlo halo hal
    hahi hc _hd hκ
  obtain ⟨m₀, J, C₁, CG, hGx⟩ := eventually_raw_add_comparison_le hG q q₀ c₀ C₀ vlo vhi alo ahi
    K₀ CN c d B₀ κ CΨ M A hq hq₁ hq₀ hq₀₁ hc₀ hvlo halo hal hahi hc hκ
  obtain ⟨A', Cm, hC⟩ := exists_comparison_bound q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d B₀ κ CΨ M
    hq hq₁ hq₀ hq₀₁ hc₀ hvlo halo hal hahi hc hκ m₀ (A + max C₁ 0)
  refine ⟨A', Cm, fun E κ' => ?_⟩
  obtain ⟨CC, hCx⟩ := hC E κ'
  refine ⟨|CG| + |CC|, ?_⟩
  filter_upwards [hGx, hCx, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hGx hCx hL
  intro h₁ h₂ Sg Bg r a u v Bc G Ψ hdisj hpw hS₁ hS₂ hB₁ hB₂ hV hSr hBr hBi hr ha hab hu hv
    hBc hG₁ hG₂ hΨ₁ hΨ₂ hΨ₃
  have hadm := groupAdmissible_coe_sort hdisj hpw hS₁ hS₂ hB₁ hB₂ hV hSr hBr hBi
  obtain ⟨N, Aν, Bν, β, φ, φ', ψ, ψ', U, U', hpat, hβ, hbd⟩ := hGx _ _ hadm
  have hin : InertAdmissible K₀ CN alo ahi x a := ⟨hr, ha, hab⟩
  have hsl : AdmissibleSlots c x u v := ⟨hu, hv⟩
  have hco : CoreAdmissible B₀ x (Subtype.val : ↥(Sg ∪ Bg) → Finset ℕ) G :=
    ⟨fun n => by rw [hG₁ n, biUnion_coe_sort], hG₂⟩
  have hcu : CutoffAdmissible κ CΨ M x Ψ := ⟨hΨ₁, hΨ₂, hΨ₃⟩
  have hraw := hbd r a u v Bc G Ψ hin hsl hBc hco hcu
  have hcmp := fun ν => hCx h₁ h₂ _ _ hadm r a u v Bc G Ψ hin hsl hBc hco hcu J (Aν ν) (Bν ν)
    (φ ν) (φ' ν) (ψ ν) (ψ' ν) (U ν) (U' ν) (hpat ν)
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hcmp' : ‖∑ ν, β ν * strippedComparison x q₀ Subtype.val (Aν ν) (Bν ν) (φ ν) (φ' ν)
      (ψ ν) (ψ' ν) (centeredCore x q a u v Bc) G Ψ‖ ≤ |CC| * L ^ (-A) := by
    refine (norm_sum_le _ _).trans ?_
    have hLA : L ^ C₁ * L ^ (-(A + max C₁ 0)) ≤ L ^ (-A) := by
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL (by linarith [le_max_left C₁ 0])
    calc ∑ ν, ‖β ν * strippedComparison x q₀ Subtype.val (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν)
          (ψ' ν) (centeredCore x q a u v Bc) G Ψ‖
        ≤ ∑ ν, ‖β ν‖ * (|CC| * L ^ (-(A + max C₁ 0))) := by
          refine Finset.sum_le_sum fun ν _ => ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((hcmp ν).trans ?_) (norm_nonneg _)
          gcongr
          exact le_abs_self _
      _ = (∑ ν, ‖β ν‖) * (|CC| * L ^ (-(A + max C₁ 0))) := by rw [Finset.sum_mul]
      _ ≤ L ^ C₁ * (|CC| * L ^ (-(A + max C₁ 0))) := by gcongr
      _ = |CC| * (L ^ C₁ * L ^ (-(A + max C₁ 0))) := by ring
      _ ≤ |CC| * L ^ (-A) := by gcongr
  have key : |TwoSided.twoSidedSum x q q₀ κ a u v Bc (Subtype.val : ↥(Sg ∪ Bg) → Finset ℕ) G Ψ| ≤
      (|CG| + |CC|) * L ^ (-A) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    calc ‖(TwoSided.twoSidedSum x q q₀ κ a u v Bc (Subtype.val : ↥(Sg ∪ Bg) → Finset ℕ) G Ψ : ℂ)‖
        = ‖((TwoSided.twoSidedSum x q q₀ κ a u v Bc Subtype.val G Ψ : ℂ) +
              ∑ ν, β ν * strippedComparison x q₀ Subtype.val (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν)
                (ψ' ν) (centeredCore x q a u v Bc) G Ψ) -
            ∑ ν, β ν * strippedComparison x q₀ Subtype.val (Aν ν) (Bν ν) (φ ν) (φ' ν) (ψ ν)
              (ψ' ν) (centeredCore x q a u v Bc) G Ψ‖ := by rw [add_sub_cancel_right]
      _ ≤ CG * L ^ (-A) + |CC| * L ^ (-A) := (norm_sub_le _ _).trans (add_le_add hraw hcmp')
      _ ≤ (|CG| + |CC|) * L ^ (-A) := by
          rw [add_mul]
          gcongr
          exact le_abs_self _
  simpa only [TwoSided.twoSidedSum, centeredCore, slotCount, slotMean, markedWeight_coe_sort]
    using key
end Erdos408
end

section
open Filter
open scoped Topology
namespace Erdos408
theorem rectangleInput: RectangleInput :=
  rectangleInput_of_oneSidedTypeII_of_twoSidedCorrelation oneSidedTypeII
    (twoSidedCorrelation_of_graphTransference graphTransference)
theorem erdos_408.parts.i :
    ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      ∀ c : ℝ, ContinuousAt F c →
        HasDensity {n : ℕ | (f n : ℝ) / Real.log n ≤ c} (F c) :=
  parts_i_proved rectangleInput
theorem erdos_408.parts.ii :
    ∃ α : ℝ, ∀ ε > (0 : ℝ),
      HasDensity {n : ℕ | |(f n : ℝ) / Real.log n - α| < ε} 1 :=
  parts_ii_proved rectangleInput
end Erdos408
end

open Filter
namespace TotientDensityPilot
theorem density_eq (S : Set ℕ) (h : ℝ) :
    (Tendsto (fun b : ℕ => ((S ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard) atTop (nhds h)) ↔
    (letI := Classical.propDecidable
     Tendsto (fun b : ℕ => (((Finset.range b).filter (fun n => n ∈ S)).card : ℝ) / b) atTop (nhds h)) := by
  classical
  have eqSet (b : ℕ) : S ∩ Set.Iio b =
      ((Finset.range b).filter (fun n => n ∈ S) : Set ℕ) := by
    ext n; simp [and_comm]
  have eqBase (b : ℕ) : Set.Iio b = (Finset.range b : Set ℕ) := by
    ext n; simp
  simp_rw [eqSet, eqBase, Set.ncard_coe_finset, Finset.card_range]

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1}

def HasDensity (S : Set ℕ) (α : ℝ) : Prop :=
  Tendsto (fun b : ℕ => ((S ∩ Set.Iio b).ncard : ℝ) / (Set.Iio b).ncard) atTop (nhds α)

theorem target_from_upstream
    (hi : ∃ F : ℝ → ℝ, Monotone F ∧ Tendsto F atBot (nhds 0) ∧ Tendsto F atTop (nhds 1) ∧
      ∀ c : ℝ, ContinuousAt F c → HasDensity {n : ℕ | (f n : ℝ) / Real.log n ≤ c} (F c))
    (hii : ∃ α : ℝ, ∀ ε > (0 : ℝ),
      HasDensity {n : ℕ | |(f n : ℝ) / Real.log n - α| < ε} 1) :
(
letI := Classical.propDecidable;
let f (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1};
let dens (S : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n : ℕ => n ∈ S)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds d);
(∃ F : ℝ → ℝ, Monotone F ∧ Filter.Tendsto F Filter.atBot (nhds 0) ∧ Filter.Tendsto F Filter.atTop (nhds 1) ∧
  ∀ c : ℝ, ContinuousAt F c → dens {n : ℕ | (f n : ℝ) / Real.log (n : ℝ) ≤ c} (F c)) ∧
(∃ α : ℝ, ∀ ε : ℝ, 0 < ε → dens {n : ℕ | |(f n : ℝ) / Real.log (n : ℝ) - α| < ε} 1)
) := by

  obtain ⟨F, hm, hneg, hpos, hc⟩ := hi
  obtain ⟨α, hα⟩ := hii
  exact ⟨⟨F, hm, hneg, hpos, fun c h => (density_eq _ _).mp (hc c h)⟩,
    ⟨α, fun ε h => (density_eq _ _).mp (hα ε h)⟩⟩

end TotientDensityPilot

theorem Conjectures.Erdos.P408 : (
letI := Classical.propDecidable;
let f (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ Nat.totient^[k] n = 1};
let dens (S : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (((Finset.range N).filter (fun n : ℕ => n ∈ S)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds d);
(∃ F : ℝ → ℝ, Monotone F ∧ Filter.Tendsto F Filter.atBot (nhds 0) ∧ Filter.Tendsto F Filter.atTop (nhds 1) ∧
  ∀ c : ℝ, ContinuousAt F c → dens {n : ℕ | (f n : ℝ) / Real.log (n : ℝ) ≤ c} (F c)) ∧
(∃ α : ℝ, ∀ ε : ℝ, 0 < ε → dens {n : ℕ | |(f n : ℝ) / Real.log (n : ℝ) - α| < ε} 1)
) :=
  TotientDensityPilot.target_from_upstream Erdos408.erdos_408.parts.i Erdos408.erdos_408.parts.ii

/-
Erdős problem 408. This directory adapts the proof published by Plasma AI.
The authors of the source proof retain their original credit. The present contribution
ports and packages the proof and replaces the seven-eighths input with the registered GRH theorem.
Original source revision 8ff35f2226e581306b082f30f383afe92e04b4a2 of https://github.com/plasma-ai/erdos-408.
Distributed under the Apache License, Version 2.0, included in the repository LICENSE.
The upstream distribution supplies code from OpenAI's openai/math, PrimeNumberTheoremAnd,
and totient-fibers-lean4. Copyright 2026 Yao Xu. Portions originate with Google DeepMind's
Formal Conjectures at 317647fa3fc24ae900a50382186da1d22e4ea398. Copyright 2026 The Formal
Conjectures Authors. The cited OpenAI library revision is adc7f1241b42e322a6451854ab7e4b4c146bf78a.
Copyright (c) 2024 Lawrence Wu. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors include Lawrence Wu.
See the upstream vendor/TotientFibers/NOTICE and THIRD_PARTY.md for the dependency notices.
-/

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
