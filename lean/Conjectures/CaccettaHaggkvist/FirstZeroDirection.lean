import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.FirstZeroDirection : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Cone : Rel → Prop := fun A => ∀ z, (∀ i, 0 ≤ Act A z i) → ∀ i, 0 ≤ z i
    (∀ A, Atomic A → (∃ x, Strict A x) → Cone A)) := by
  classical
  dsimp only
  intro k V _ _ A hAt ⟨x, hx_pos, hx_act⟩ h hh_act
  by_contra hno
  obtain ⟨i0, hi0_neg⟩ : ∃ i, h i < 0 := by
    by_contra hno_ex
    apply hno
    intro i
    exact le_of_not_gt (fun hi => hno_ex ⟨i, hi⟩)
  let N : Finset V := Finset.univ.filter (fun v => h v < 0)
  have hN_ne : N.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0_neg⟩⟩
  obtain ⟨v0, hv0N, hv0_min⟩ := Finset.exists_min_image N (fun v => x v / (- h v)) hN_ne
  have hv0_neg : h v0 < 0 := (Finset.mem_filter.mp hv0N).2
  let q : ℚ := x v0 / (- h v0)
  have hq_pos : 0 < q := div_pos (hx_pos v0) (neg_pos.mpr hv0_neg)
  let z : V → ℚ := fun v => x v + q * h v
  have hz_ge : ∀ v : V, 0 ≤ z v := by
    intro v
    dsimp only [z]
    by_cases hv : h v < 0
    · have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hqle : q ≤ x v / (- h v) := hv0_min v hvN
      have hmul : q * (- h v) ≤ x v := (le_div_iff₀ (neg_pos.mpr hv)).mp hqle
      have heq : x v + q * h v = x v - q * (- h v) := by rw [mul_neg, sub_neg_eq_add]
      rw [heq, sub_nonneg]
      exact hmul
    · have hnn : 0 ≤ h v := not_lt.mp hv
      exact add_nonneg (hx_pos v).le (mul_nonneg hq_pos.le hnn)
  have hz_v0 : z v0 = 0 := by
    dsimp only [z, q]
    have heq : x v0 + x v0 / (- h v0) * h v0 = x v0 - x v0 / (- h v0) * (- h v0) := by rw [mul_neg, sub_neg_eq_add]
    rw [heq, div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hv0_neg)), sub_self]
  have hz_act : ∀ i : V, 0 < (k : ℚ) * ∑ j ∈ Finset.univ.filter (A i), z j - ∑ j : V, z j := by
    intro i
    have hlin : (k : ℚ) * ∑ j ∈ Finset.univ.filter (A i), (x j + q * h j) - ∑ j : V, (x j + q * h j) = ((k : ℚ) * ∑ j ∈ Finset.univ.filter (A i), x j - ∑ j : V, x j) + q * ((k : ℚ) * ∑ j ∈ Finset.univ.filter (A i), h j - ∑ j : V, h j) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← Finset.mul_sum, mul_sub, mul_left_comm (k : ℚ) q _, add_sub_add_comm, ← mul_sub]
    change 0 < (k : ℚ) * ∑ j ∈ Finset.univ.filter (A i), (x j + q * h j) - ∑ j : V, (x j + q * h j)
    rw [hlin]
    exact add_pos_of_pos_of_nonneg (hx_act i) (mul_nonneg hq_pos.le (hh_act i))
  have hz_tot : 0 < ∑ i : V, z i := by
    have hex : ∃ u : V, 0 < z u := by
      by_contra hno_pos
      have hz0 : ∀ u : V, z u = 0 := fun u => le_antisymm (not_lt.mp (fun h => hno_pos ⟨u, h⟩)) (hz_ge u)
      have hact0 := hz_act v0
      simp only [hz0, Finset.sum_const_zero, mul_zero, sub_zero] at hact0
      exact lt_irrefl (0 : ℚ) hact0
    obtain ⟨u, hu⟩ := hex
    exact lt_of_lt_of_le hu (Finset.single_le_sum (fun m _ => hz_ge m) (Finset.mem_univ u))
  have hz_all := hAt z hz_ge hz_tot (fun i _ => hz_act i)
  have hp0 := hz_all v0
  rw [hz_v0] at hp0
  exact lt_irrefl (0 : ℚ) hp0
