import Mathlib

theorem Conjectures.Goldbach.Anon14LineZero : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (S : Finset (ZMod p × ZMod p)),
    let W := ((Finset.univ : Finset (ZMod p)).filter (fun a => ∀ v ∈ S, v.2 = a * v.1)).card + (if ∀ v ∈ S, v.1 = 0 then 1 else 0)
    (∀ v ∈ S, v = 0) → W = p+1) := by
  classical
  intro p hp S W h
  have hvert : ∀ v ∈ S, v.1 = 0 := by
    intro v hv
    rw [h v hv]
    rfl
  have hall : ∀ a : ZMod p, ∀ v ∈ S, v.2 = a * v.1 := by
    intro a v hv
    rw [h v hv]
    exact (mul_zero a).symm
  unfold W
  rw [ite_eq_left hvert, Finset.filter_true_of_mem (fun a _ => hall a),
    Finset.card_univ, ZMod.card]
