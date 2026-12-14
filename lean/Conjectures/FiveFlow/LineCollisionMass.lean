import Mathlib

theorem Conjectures.FiveFlow.LineCollisionMass : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Zeros : (E → K) → Finset E := fun f => Finset.univ.filter (fun e => f e = 0)
    let Cycle : E → (E → ℤ) → Prop := fun d u => u d = 1 ∧ (∀ e, |u e| ≤ 1 ∧ (t e = h e → u e = 0)) ∧ ∀ x, ZI t h u x = 0
    let Line : (E → K) → (E → ℤ) → K → (E → K) := fun f u a e => f e + a * (u e : K)
    let Bad : (E → K) → (E → ℤ) → Finset K := fun f u => Finset.univ.filter (fun a => (Zeros (Line f u a)).Nonempty)
    let Rich : (E → K) → (E → ℤ) → Prop := fun f u => ∀ a, (Zeros (Line f u a)).card ≠ 1
    let BaseLine : E → (E → ℤ) → (E → K) → Prop := fun d u f => Circ t h f ∧ f d = 0 ∧ ∀ e, u e = 0 → f e ≠ 0
    let Width : (E → ℤ) → ℕ := fun u => (Finset.univ.filter (fun e => u e ≠ 0)).card
    let ExcessLine : (E → K) → (E → ℤ) → ℕ := fun f u => ∑ a : K, ((Zeros (Line f u a)).card - 1)
    (∀ d u f, Cycle d u → BaseLine d u f → Width u = ExcessLine f u + (Bad f u).card ∧ (Rich f u → 2 * (Bad f u).card ≤ Width u))) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro V E _ _ _ _ t h
  dsimp only
  intro d u f hCyc hBase
  have hu_cast : ∀ e, (u e : ZMod 5) = 0 ↔ u e = 0 := by
    intro e
    have hle : |u e| ≤ 1 := (hCyc.2.1 e).1
    have hcases : u e = -1 ∨ u e = 0 ∨ u e = 1 := by
      have h1 : -1 ≤ u e ∧ u e ≤ 1 := abs_le.mp hle
      omega
    rcases hcases with he | he | he <;> simp [he]
  let Z : ZMod 5 → Finset E := fun a => Finset.univ.filter (fun e => f e + a * (u e : ZMod 5) = 0)
  have hdisj : ∀ a c : ZMod 5, a ≠ c → Disjoint (Z a) (Z c) := by
    intro a c hac
    rw [Finset.disjoint_left]
    intro e ha hc
    have h1 : f e + a * (u e : ZMod 5) = 0 := (Finset.mem_filter.mp ha).2
    have h2 : f e + c * (u e : ZMod 5) = 0 := (Finset.mem_filter.mp hc).2
    have h3 : (a - c) * (u e : ZMod 5) = 0 := by linear_combination h1 - h2
    have hue0 : (u e : ZMod 5) = 0 := (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hac)
    have hfe : f e = 0 := by rw [hue0, mul_zero, add_zero] at h1; exact h1
    exact hBase.2.2 e ((hu_cast e).mp hue0) hfe
  have hunion : (Finset.univ : Finset (ZMod 5)).biUnion Z = Finset.univ.filter (fun e => u e ≠ 0) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Z]
    constructor
    · rintro ⟨a, hzero⟩ hue
      have hue0 : (u e : ZMod 5) = 0 := (hu_cast e).mpr hue
      have hfe : f e = 0 := by rw [hue0, mul_zero, add_zero] at hzero; exact hzero
      exact hBase.2.2 e hue hfe
    · intro hue
      have hue0 : (u e : ZMod 5) ≠ 0 := mt (hu_cast e).mp hue
      refine ⟨-(f e) * (u e : ZMod 5)⁻¹, ?_⟩
      rw [mul_assoc, inv_mul_cancel₀ hue0, mul_one, add_neg_cancel]
  have hsum : (Finset.univ.filter (fun e => u e ≠ 0)).card = ∑ a : ZMod 5, (Z a).card := by
    rw [← hunion, Finset.card_biUnion (fun a _ c _ hac => hdisj a c hac)]
  constructor
  · rw [hsum]
    have hbad : (Finset.univ.filter (fun a : ZMod 5 => (Z a).Nonempty)).card =
        ∑ a : ZMod 5, if (Z a).Nonempty then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hbad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (Z a).card = (Z a).card - 1 + if (Z a).Nonempty then 1 else 0
    by_cases hne : (Z a).Nonempty
    · have hpos : 1 ≤ (Z a).card := Finset.card_pos.mpr hne
      simp [hne, hpos]
    · have hzero : (Z a).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      simp [hne, hzero]
  · intro hRich
    rw [hsum]
    let B := Finset.univ.filter (fun a : ZMod 5 => (Z a).Nonempty)
    have h2 : 2 * B.card = ∑ _a ∈ B, 2 := by simp [mul_comm]
    rw [h2]
    calc
      ∑ _a ∈ B, 2 ≤ ∑ a ∈ B, (Z a).card := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hne : (Z a).Nonempty := (Finset.mem_filter.mp ha).2
        have hpos : 1 ≤ (Z a).card := Finset.card_pos.mpr hne
        have hne1 : (Z a).card ≠ 1 := hRich a
        omega
      _ ≤ ∑ a : ZMod 5, (Z a).card :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
