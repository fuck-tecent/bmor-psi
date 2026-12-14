import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.ProperSetTest : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Filter : Rel → Prop := fun A => ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∀ x : Vec, (∀ i, 0 < x i) → ∃ i ∈ S, (k : ℚ) * Mass x (S ∩ Out A i) ≤ Mass x S
    (∀ A, (Atomic A ↔ Filter A))) := by
  classical
  dsimp only
  intro k V _ _ A
  constructor
  · intro hAt S hSne hSneU x hx
    by_contra hno
    have hgt : ∀ i ∈ S, ∑ j ∈ S, x j < (k : ℚ) * ∑ j ∈ S ∩ Finset.univ.filter (A i), x j := by
      intro i hiS
      exact Classical.byContradiction (fun hle => hno ⟨i, hiS, not_lt.mp hle⟩)
    let z : V → ℚ := fun i => if i ∈ S then x i else 0
    have hz_ge : ∀ i : V, 0 ≤ z i := by
      intro i; by_cases hi : i ∈ S <;> simp [z, hi, (hx i).le]
    have htot_eq : ∑ i : V, z i = ∑ i ∈ S, x i := by
      have hf : ∑ i : V, z i = ∑ i ∈ Finset.univ.filter (fun u : V => u ∈ S), x i := by
        rw [Finset.sum_filter]
      have heq : Finset.univ.filter (fun u : V => u ∈ S) = S := by ext u; simp
      rw [hf, heq]
    have htot_pos : 0 < ∑ i : V, z i := by
      rw [htot_eq]
      obtain ⟨s0, hs0⟩ := hSne
      exact lt_of_lt_of_le (hx s0) (Finset.single_le_sum (fun m _ => (hx m).le) hs0)
    have hz_act : ∀ i : V, 0 < z i → 0 < (k : ℚ) * ∑ j ∈ Finset.univ.filter (A i), z j - ∑ j : V, z j := by
      intro i hzi
      have hiS : i ∈ S := Classical.byContradiction (fun hni => by simp [z, hni] at hzi)
      have hhit_eq : ∑ j ∈ Finset.univ.filter (A i), z j = ∑ j ∈ S ∩ Finset.univ.filter (A i), x j := by
        rw [Finset.sum_filter]
        have hpt : ∀ j : V, (if A i j then z j else 0) = if (j ∈ S ∧ A i j) then x j else 0 := by
          intro j; by_cases h1 : A i j <;> by_cases h2 : j ∈ S <;> simp [z, h1, h2]
        rw [Finset.sum_congr rfl (fun j _ => hpt j), ← Finset.sum_filter]
        have heq : Finset.univ.filter (fun u : V => u ∈ S ∧ A i u) = S ∩ Finset.univ.filter (A i) := by ext u; simp
        rw [heq]
      rw [htot_eq, hhit_eq, sub_pos]
      exact hgt i hiS
    have hz_all := hAt z hz_ge htot_pos hz_act
    have hex_n : ∃ j : V, j ∉ S := by
      by_contra hall
      exact hSneU (Finset.eq_univ_iff_forall.mpr (fun u => Classical.byContradiction (fun hn => hall ⟨u, hn⟩)))
    obtain ⟨j, hjS⟩ := hex_n
    have hzj := hz_all j
    simp [z, hjS] at hzj
  · intro hFil z hz_ge hz_tot hz_act i
    by_contra hni
    have hzi0 : z i = 0 := le_antisymm (not_lt.mp hni) (hz_ge i)
    let S : Finset V := Finset.univ.filter (fun u => 0 < z u)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall0 : ∀ u : V, z u = 0 := by
        intro u
        have hnp : ¬ (0 < z u) := fun h => by have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩; rw [hemp] at huS; exact Finset.notMem_empty u huS
        exact le_antisymm (not_lt.mp hnp) (hz_ge u)
      simp only [hall0, Finset.sum_const_zero] at hz_tot
      exact lt_irrefl (0 : ℚ) hz_tot
    have hSneU : S ≠ Finset.univ := by
      intro heq
      have hiS : i ∈ S := heq.symm ▸ Finset.mem_univ i
      have hpos := (Finset.mem_filter.mp hiS).2
      rw [hzi0] at hpos
      exact lt_irrefl (0 : ℚ) hpos
    let x : V → ℚ := fun u => if 0 < z u then z u else 1
    have hx_pos : ∀ u : V, 0 < x u := by
      intro u; by_cases hu : 0 < z u <;> simp [x, hu, zero_lt_one]
    have hpt : ∀ u : V, (if 0 < z u then x u else 0) = z u := by
      intro u; by_cases hu : 0 < z u
      · simp [x, hu]
      · have hz0 : z u = 0 := le_antisymm (not_lt.mp hu) (hz_ge u)
        simp [hz0]
    have hmass_tot : ∑ u ∈ S, x u = ∑ u : V, z u := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun u _ => hpt u)
    have hmass_hit : ∀ v : V, ∑ u ∈ S ∩ Finset.univ.filter (A v), x u = ∑ u ∈ Finset.univ.filter (A v), z u := by
      intro v
      have heq : S ∩ Finset.univ.filter (A v) = (Finset.univ.filter (A v)).filter (fun u => 0 < z u) := by ext u; simp [S, and_comm]
      rw [heq, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun u _ => hpt u)
    obtain ⟨v, hvS, hv_le⟩ := hFil S hSne hSneU x hx_pos
    have hv_pos : 0 < z v := (Finset.mem_filter.mp hvS).2
    have hv_gt := sub_pos.mp (hz_act v hv_pos)
    rw [hmass_tot, hmass_hit v] at hv_le
    exact not_le_of_gt hv_gt hv_le
