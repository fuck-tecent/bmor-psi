import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.RingOutwardIncidence : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Chordless : Rel → Finset V → Prop := fun A S => S.card = k + 1 ∧ (∀ v ∈ S, (S ∩ Out A v).card = 1) ∧ (∀ v ∈ S, (S ∩ Out (Rev A) v).card = 1)
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    let Level : Vec → ℚ := fun x => (Tot x + 1) / (k : ℚ)
    let Exterior : Finset V → Finset V := fun S => Finset.univ \ S
    (2 ≤ k → ∀ A x S, Flat A x → Chordless A S → (∑ w ∈ Exterior S, x w * (Mouth A S w : ℚ)) = ((k : ℚ)+1) * Level x - Mass x S)) := by
  classical
  dsimp only
  intro k V _ _ hk2 A x S ⟨hx_pos, hAct⟩ ⟨hScard, hOut, hIn⟩
  have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
  have hhit_level : ∀ v : V, ∑ w ∈ Finset.univ.filter (A v), x w = (∑ i : V, x i + 1) / (k : ℚ) := by
    intro v
    have hv := hAct v
    have hmul : (k : ℚ) * ∑ w ∈ Finset.univ.filter (A v), x w = ∑ i : V, x i + 1 := (sub_eq_iff_eq_add.mp hv).trans (add_comm 1 _)
    exact (eq_div_iff hk_ne).mpr (by rw [mul_comm]; exact hmul)
  have hS_out_sum : ∑ v ∈ S, ∑ w ∈ Finset.univ.filter (A v), x w = ((k : ℚ) + 1) * ((∑ i : V, x i + 1) / (k : ℚ)) := by
    rw [Finset.sum_congr rfl (fun v _ => hhit_level v), Finset.sum_const, nsmul_eq_mul, hScard, Nat.cast_add, Nat.cast_one]
  have hswap : ∑ v ∈ S, ∑ w ∈ Finset.univ.filter (A v), x w = ∑ w : V, ∑ v ∈ S, (if A v w then x w else 0) := by
    have hf : ∀ v : V, ∑ w ∈ Finset.univ.filter (A v), x w = ∑ w : V, if A v w then x w else 0 := fun v => Finset.sum_filter (A v) x
    rw [Finset.sum_congr rfl (fun v _ => hf v)]
    exact Finset.sum_comm
  have hsplit : ∑ w : V, (∑ v ∈ S, if A v w then x w else 0) = (∑ w ∈ S, ∑ v ∈ S, if A v w then x w else 0) + ∑ w ∈ Finset.univ \ S, ∑ v ∈ S, if A v w then x w else 0 := by
    have hpart : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    have hdisj : Disjoint S (Finset.univ \ S) := Finset.disjoint_left.mpr (fun w hw1 hw2 => (Finset.mem_sdiff.mp hw2).2 hw1)
    conv_lhs => rw [← hpart]
    exact Finset.sum_union hdisj
  have hterm : ∀ w : V, (∑ v ∈ S, if A v w then x w else 0) = x w * ((S ∩ Finset.univ.filter (fun v => A v w)).card : ℚ) := by
    intro w
    have hpt : ∑ v ∈ S, (if A v w then x w else 0) = ∑ v ∈ S.filter (fun v => A v w), x w := by
      rw [Finset.sum_filter]
    have heq : S.filter (fun v => A v w) = S ∩ Finset.univ.filter (fun v => A v w) := by ext v; simp
    rw [hpt, heq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_in : ∑ w ∈ S, (∑ v ∈ S, if A v w then x w else 0) = ∑ w ∈ S, x w := by
    refine Finset.sum_congr rfl (fun w hwS => ?_)
    rw [hterm w, hIn w hwS, Nat.cast_one, mul_one]
  have hExt : ∑ w ∈ Finset.univ \ S, (∑ v ∈ S, if A v w then x w else 0) = ∑ w ∈ Finset.univ \ S, x w * ((S ∩ Finset.univ.filter (fun v => A v w)).card : ℚ) :=
    Finset.sum_congr rfl (fun w _ => hterm w)
  rw [hswap, hsplit, hS_in, hExt] at hS_out_sum
  rw [add_comm (∑ w ∈ S, x w) _] at hS_out_sum
  exact (sub_eq_of_eq_add hS_out_sum.symm).symm
