import Mathlib

theorem Conjectures.Goldbach.FixedEvenAffineJointSlotConditioningDebit : (by
  classical
  exact ∀ (p : ℕ) (_ : NeZero p) (n : ℕ) (q : Fin n → ZMod p)
    (f : Fin n → ZMod p → ZMod p → ℝ),
    (∀ i r s, 0 ≤ f i r s) →
    let X := ZMod p × ZMod p
    let K := fun (E : Finset (X × X)) i r s =>
      ((E.filter (fun z => z.1.1 * q i + z.2.1 = r ∧
        z.1.2 * q i + z.2.2 = s)).card : ℝ) / E.card
    let M := fun (E : Finset (X × X)) =>
      (∑ z ∈ E, ∑ i : Fin n,
        f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) / E.card
    let B := (∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s) / (p : ℝ)^2
    (∀ E : Finset (X × X), E.Nonempty →
      B - M E ≤ ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p,
         f i r s * max (1 / (p : ℝ)^2 - K E i r s) 0) ∧
    (∀ A : Finset X, A.Nonempty → M (A ×ˢ Finset.univ) = B)) := by
  classical
  intro p _ n q f hf
  let X : Type := ZMod p × ZMod p
  let K : Finset (X × X) → Fin n → ZMod p → ZMod p → ℝ := fun E i r s =>
    ((E.filter (fun z => z.1.1 * q i + z.2.1 = r ∧ z.1.2 * q i + z.2.2 = s)).card : ℝ) / E.card
  let M : Finset (X × X) → ℝ := fun E =>
    (∑ z ∈ E, ∑ i : Fin n, f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) / E.card
  let B : ℝ := (∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s) / (p : ℝ) ^ 2
  change (∀ E : Finset (X × X), E.Nonempty →
      B - M E ≤ ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p,
        f i r s * max (1 / (p : ℝ) ^ 2 - K E i r s) 0) ∧
    (∀ A : Finset X, A.Nonempty → M (A ×ˢ Finset.univ) = B)
  have hslot : ∀ (E : Finset (X × X)) (i : Fin n),
      (∑ z ∈ E, f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) =
      ∑ r : ZMod p, ∑ s : ZMod p, f i r s *
        ((E.filter (fun z => z.1.1 * q i + z.2.1 = r ∧ z.1.2 * q i + z.2.2 = s)).card : ℝ) := by
    intro E i
    let φ : X × X → ZMod p × ZMod p := fun z => (z.1.1 * q i + z.2.1, z.1.2 * q i + z.2.2)
    change (∑ z ∈ E, f i (φ z).1 (φ z).2) =
      ∑ r : ZMod p, ∑ s : ZMod p, f i r s *
        ((E.filter (fun z => z.1.1 * q i + z.2.1 = r ∧ z.1.2 * q i + z.2.2 = s)).card : ℝ)
    have hfib : (∑ z ∈ E, f i (φ z).1 (φ z).2) =
        ∑ y : ZMod p × ZMod p, ∑ z ∈ E.filter (fun z => φ z = y), f i (φ z).1 (φ z).2 :=
      (Finset.sum_fiberwise_of_maps_to (fun z (_ : z ∈ E) => Finset.mem_univ (φ z))
        (fun z => f i (φ z).1 (φ z).2)).symm
    rw [hfib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have hsub : (∑ z ∈ E.filter (fun z => φ z = (r, s)), f i (φ z).1 (φ z).2) =
        ∑ _z ∈ E.filter (fun z => φ z = (r, s)), f i r s := by
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' : φ z = (r, s) := (Finset.mem_filter.mp hz).2
      rw [hz']
    rw [hsub, Finset.sum_const, nsmul_eq_mul]
    have hcard : (E.filter (fun z => φ z = (r, s))).card =
        (E.filter (fun z => z.1.1 * q i + z.2.1 = r ∧ z.1.2 * q i + z.2.2 = s)).card :=
      congrArg Finset.card (Finset.filter_congr fun z _ => by simp only [φ, Prod.ext_iff])
    rw [hcard]
    ring
  have hpart1 : ∀ E : Finset (X × X), E.Nonempty →
      B - M E ≤ ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p,
        f i r s * max (1 / (p : ℝ) ^ 2 - K E i r s) 0 := by
    intro E _
    have hnum : (∑ z ∈ E, ∑ i : Fin n, f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) =
        ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s *
          ((E.filter (fun z => z.1.1 * q i + z.2.1 = r ∧ z.1.2 * q i + z.2.2 = s)).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => hslot E i
    have hM : M E = ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s * K E i r s := by
      change (∑ z ∈ E, ∑ i : Fin n, f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) / E.card =
        ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s * K E i r s
      rw [hnum]
      simp_rw [Finset.sum_div, mul_div_assoc]
      rfl
    have hB : B = ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s * (1 / (p : ℝ) ^ 2) := by
      change (∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s) / (p : ℝ) ^ 2 =
        ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s * (1 / (p : ℝ) ^ 2)
      simp_rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => by ring
    rw [hB, hM, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h1 : f i r s * (1 / (p : ℝ) ^ 2) - f i r s * K E i r s =
        f i r s * (1 / (p : ℝ) ^ 2 - K E i r s) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hf i r s)
  have hpart2 : ∀ A : Finset X, A.Nonempty → M (A ×ˢ Finset.univ) = B := by
    intro A hA
    have htrans : ∀ (i : Fin n) (c₁ c₂ : ZMod p),
        (∑ b : ZMod p × ZMod p, f i (c₁ + b.1) (c₂ + b.2)) =
        ∑ r : ZMod p, ∑ s : ZMod p, f i r s := by
      intro i c₁ c₂
      rw [Fintype.sum_prod_type]
      simp only [Prod.fst, Prod.snd]
      have hinner : ∀ r : ZMod p, (∑ s : ZMod p, f i (c₁ + r) (c₂ + s)) =
          ∑ s : ZMod p, f i (c₁ + r) s :=
        fun r => Equiv.sum_comp (Equiv.addLeft c₂) (fun s => f i (c₁ + r) s)
      simp_rw [hinner]
      exact Equiv.sum_comp (Equiv.addLeft c₁) (fun r => ∑ s : ZMod p, f i r s)
    have hnum : (∑ z ∈ A ×ˢ (Finset.univ : Finset X), ∑ i : Fin n,
        f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) =
        (A.card : ℝ) * (∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s) := by
      rw [Finset.sum_product]
      have h1 : (∑ a ∈ A, ∑ b ∈ (Finset.univ : Finset X), ∑ i : Fin n,
          f i (a.1 * q i + b.1) (a.2 * q i + b.2)) =
          ∑ a ∈ A, ∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => htrans i (a.1 * q i) (a.2 * q i)
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hcardE : ((A ×ˢ (Finset.univ : Finset X)).card : ℝ) = (A.card : ℝ) * (p : ℝ) ^ 2 := by
      rw [Finset.card_product, Finset.card_univ]
      have hX : Fintype.card X = p * p := by
        change Fintype.card (ZMod p × ZMod p) = p * p
        rw [Fintype.card_prod, ZMod.card]
      rw [hX]
      push_cast
      ring
    have hne : (A.card : ℝ) ≠ 0 := by
      have : 0 < A.card := Finset.card_pos.mpr hA
      exact_mod_cast this.ne'
    change (∑ z ∈ A ×ˢ (Finset.univ : Finset X), ∑ i : Fin n,
        f i (z.1.1 * q i + z.2.1) (z.1.2 * q i + z.2.2)) /
      (A ×ˢ (Finset.univ : Finset X)).card = B
    rw [hnum, hcardE]
    change (A.card : ℝ) * (∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s) /
      ((A.card : ℝ) * (p : ℝ) ^ 2) =
      (∑ i : Fin n, ∑ r : ZMod p, ∑ s : ZMod p, f i r s) / (p : ℝ) ^ 2
    rw [mul_div_mul_left _ _ hne]
  exact ⟨hpart1, hpart2⟩
