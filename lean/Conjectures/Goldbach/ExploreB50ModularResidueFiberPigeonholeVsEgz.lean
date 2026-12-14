import Mathlib

namespace Conjectures.Goldbach.ExploreB50ModularResidueFiberPigeonholeVsEgzAux

theorem card_inst {α : Type} (p : α → Prop) (i1 i2 : DecidablePred p) (s : Finset α) :
    (@Finset.filter α p i1 s).card = (@Finset.filter α p i2 s).card := by
  have h : i1 = i2 := Subsingleton.elim _ _
  subst h
  rfl

end Conjectures.Goldbach.ExploreB50ModularResidueFiberPigeonholeVsEgzAux

theorem Conjectures.Goldbach.ExploreB50ModularResidueFiberPigeonholeVsEgz : (letI := Classical.propDecidable;
∀ (n k : ℕ) [NeZero n] (I : Finset ℕ) (f : ℕ → ZMod n),
  2 ≤ n → 1 ≤ k → k * n + 1 ≤ I.card →
  (∃ r : ZMod n, k + 1 ≤ (I.filter (fun i => f i = r)).card) ∧
  (3 ≤ n → 2 * n - 1 < n * n - n + 1)) := by
  intro n k _ I f hn hk hI
  constructor
  · have hmul : (Finset.univ : Finset (ZMod n)).card * k < I.card := by
      rw [Finset.card_univ, ZMod.card]
      have e : n * k = k * n := Nat.mul_comm n k
      omega
    obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := I) (t := Finset.univ) (f := f) (fun a _ => Finset.mem_univ _) hmul
    exact ⟨y, le_of_le_of_eq (Nat.succ_le_of_lt hy) (Conjectures.Goldbach.ExploreB50ModularResidueFiberPigeonholeVsEgzAux.card_inst _ _ _ _)⟩
  · intro h3
    have h4 : 3 * n ≤ n * n := Nat.mul_le_mul_right n h3
    omega
