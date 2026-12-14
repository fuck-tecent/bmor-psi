import Conjectures.Erdos.P838.PosetGrid

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Poset

variable {α ι : Type*} {s : Finset α} {π : α → ℝ}

def degreeMass (s : Finset α) (π : α → ℝ) (R : α → α → Prop) (x : α) : ℝ :=
  ∑ y ∈ s.filter (R x), π y

theorem pairMass_as_degree (R : α → α → Prop) :
    pairMass s π R = ∑ x ∈ s, π x * degreeMass s π R x := by
  simp only [pairMass, degreeMass, sum_filter, mul_sum]
  simp only [mul_ite, mul_one, mul_zero]

theorem pairMass_as_product (R : α → α → Prop) :
    pairMass s π R = ∑ z ∈ s ×ˢ s, if R z.1 z.2 then π z.1 * π z.2 else 0 := by
  rw [sum_product]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  by_cases h : R x y <;> simp [h]

theorem pairMass_mono (hπ : IsLaw s π) {R T : α → α → Prop}
    (h : ∀ x ∈ s, ∀ y ∈ s, R x y → T x y) :
    pairMass s π R ≤ pairMass s π T := by
  rw [pairMass_as_product, pairMass_as_product]
  refine sum_le_sum fun ⟨x,y⟩ hxy => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  by_cases hr : R x y
  · simp [hr, h x hx y hy hr]
  · by_cases ht : T x y <;> simp [hr, ht, mul_nonneg (hπ.pos x hx).le (hπ.pos y hy).le]

theorem pairMass_or_le (hπ : IsLaw s π) (R T : α → α → Prop) :
    pairMass s π (fun x y => R x y ∨ T x y) ≤ pairMass s π R + pairMass s π T := by
  rw [pairMass_as_product, pairMass_as_product, pairMass_as_product, ← sum_add_distrib]
  refine sum_le_sum fun ⟨x,y⟩ hxy => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hnon := mul_nonneg (hπ.pos x hx).le (hπ.pos y hy).le
  by_cases hR : R x y <;> by_cases hT : T x y <;> simp [hR,hT,hnon]

theorem pairMass_exists_le (hπ : IsLaw s π) (I : Finset ι) (R : ι → α → α → Prop) :
    pairMass s π (fun x y => ∃ r ∈ I, R r x y) ≤ ∑ r ∈ I, pairMass s π (R r) := by
  simp_rw [pairMass_as_product]
  rw [sum_comm]
  refine sum_le_sum fun ⟨x,y⟩ hxy => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have hnon := mul_nonneg (hπ.pos x hx).le (hπ.pos y hy).le
  by_cases H : ∃ r ∈ I, R r x y
  · rw [ite_eq_left H]
    obtain ⟨r,hr,hR⟩ := H
    exact le_trans (by simp [hR]) (single_le_sum
      (f := fun i => if R i x y then π x * π y else 0)
      (fun i hi => by split_ifs <;> simp [hnon]) hr)
  · rw [ite_eq_right H]
    exact sum_nonneg (fun i hi => by split_ifs <;> simp [hnon])

theorem pairMass_swap (R : α → α → Prop) :
    pairMass s π (fun x y => R y x) = pairMass s π R := by
  simp_rw [pairMass, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by rw [mul_comm (π _) (π _)]))

theorem pairMass_distinct_ge (hπ : IsLaw s π) {a : ℝ} (ha : ∀ x ∈ s, π x ≤ a) :
    1-a ≤ pairMass s π (fun x y => x ≠ y) := by
  rw [pairMass_as_degree]
  have hd : ∀ x ∈ s, degreeMass s π (fun x y => x ≠ y) x = 1 - π x := by
    intro x hx
    unfold degreeMass
    have heq : @Finset.filter α (fun y => x ≠ y) (fun y => Classical.propDecidable (x ≠ y)) s =
        s.erase x := by
      ext y; simp [ne_comm, and_comm]
    rw [heq, sum_erase_eq_sub hx, hπ.total]
  calc
    1-a = ∑ x ∈ s, π x * (1-a) := by rw [← sum_mul, hπ.total, one_mul]
    _ ≤ _ := sum_le_sum fun x hx => by
      rw [hd x hx]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (ha x hx) _) (hπ.pos x hx).le

theorem pairMass_sum_le_one (hπ : IsLaw s π) (I : Finset ι) (R : ι → α → α → Prop)
    (hUnique : ∀ x ∈ s, ∀ y ∈ s, ∀ r ∈ I, ∀ t ∈ I, R r x y → R t x y → r = t) :
    ∑ r ∈ I, pairMass s π (R r) ≤ 1 := by
  simp_rw [pairMass_as_product]
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ s ×ˢ s, π z.1 * π z.2 := by
      refine sum_le_sum fun ⟨x,y⟩ hxy => ?_
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      by_cases H : ∃ r ∈ I, R r x y
      · obtain ⟨r,hr,hr'⟩ := H
        rw [sum_eq_single r]
        · simp [hr']
        · exact fun t ht hne => ite_eq_right (fun ht' => hne (hUnique x hx y hy t ht r hr ht' hr'))
        · intro h; exact (h hr).elim
      · refine (show (∑ r ∈ I, if R r x y then π x * π y else 0) = 0 from ?_).le.trans
          (mul_nonneg (hπ.pos x hx).le (hπ.pos y hy).le)
        exact sum_eq_zero (fun r hr => ite_eq_right (fun h => H ⟨r,hr,h⟩))
    _ = 1 := by simp [sum_product, ← mul_sum, hπ.total]

theorem pairMass_nonneg (hπ : IsLaw s π) (R : α → α → Prop) :
    0 ≤ pairMass s π R := by
  rw [pairMass_as_product]
  refine sum_nonneg fun ⟨x,y⟩ hxy => ?_
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  split_ifs <;> simp [mul_nonneg (hπ.pos x hx).le (hπ.pos y hy).le]

theorem pairMass_high_degree_le (hπ : IsLaw s π) (R : α → α → Prop) {d : ℝ} (hd : 0 < d) :
    pairMass s π (fun x y => d < degreeMass s π R x ∧ d < degreeMass s π R y) ≤
      (pairMass s π R / d)^2 := by
  let U := s.filter (fun x => d < degreeMass s π R x)
  let M := ∑ x ∈ U, π x
  have hM : 0 ≤ M := sum_nonneg (fun x hx => (hπ.pos x (mem_filter.mp hx).1).le)
  have he : M ≤ pairMass s π R / d := by
    apply (le_div_iff₀ hd).mpr
    dsimp [M]
    rw [pairMass_as_degree, sum_mul]
    refine le_trans (sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left
      (mem_filter.mp hx).2.le (hπ.pos x (mem_filter.mp hx).1).le)) ?_
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    exact fun x hx _ => mul_nonneg (hπ.pos x hx).le (sum_nonneg
      (fun y hy => (hπ.pos y (mem_filter.mp hy).1).le))
  have heq : pairMass s π (fun x y => d < degreeMass s π R x ∧ d < degreeMass s π R y) = M^2 := by
    rw [pairMass_as_product, pow_two, sum_product]
    change _ = (∑ x ∈ U, π x) * M
    rw [sum_mul]
    unfold U
    rw [sum_filter]
    refine sum_congr rfl fun x hx => ?_
    by_cases H : d < degreeMass s π R x
    · simp only [H, true_and, ite_true]
      dsimp [M,U]
      simp only [sum_filter, mul_sum]
      exact sum_congr rfl (fun y hy => by split_ifs <;> simp)
    · simp [H]
  rw [heq]
  exact pow_le_pow_left₀ hM he 2

theorem pairMass_any_high_degree_le (hπ : IsLaw s π) (I : Finset ι) (R : ι → α → α → Prop)
    {η d : ℝ} (hη : 0 ≤ η) (hd : 0 < d) (hSmall : ∀ j ∈ I, pairMass s π (R j) ≤ η)
    (hUnique : ∀ x ∈ s, ∀ y ∈ s, ∀ r ∈ I, ∀ t ∈ I, R r x y → R t x y → r = t) :
    pairMass s π (fun x y => ∃ r ∈ I,
      d < degreeMass s π (R r) x ∧ d < degreeMass s π (R r) y) ≤ η / d^2 := by
  refine (pairMass_exists_le hπ I _).trans ?_
  refine (sum_le_sum (fun r _ => pairMass_high_degree_le hπ (R r) hd)).trans ?_
  have hsq (r : ι) (hr : r ∈ I) :
      (pairMass s π (R r) / d)^2 ≤ (η / d^2) * pairMass s π (R r) := by
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hd)]
    exact mul_le_mul_of_nonneg_right (hSmall r hr) (pairMass_nonneg hπ (R r)) |>
      fun h => by simpa [pow_two, mul_comm] using h
  exact (sum_le_sum hsq).trans (by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (div_nonneg hη (sq_nonneg d)) (pairMass_sum_le_one hπ I R hUnique))

theorem pairMass_low_degree_incidence (hπ : IsLaw s π) (R : α → α → Prop)
    (incident : α → Prop) {d : ℝ} (hd : 0 ≤ d) :
    pairMass s π (fun x y => incident x ∧ degreeMass s π R x ≤ d ∧ R x y) ≤
      d * ∑ x ∈ s.filter incident, π x := by
  rw [pairMass_as_degree, sum_filter, mul_sum]
  refine sum_le_sum fun x hx => ?_
  by_cases hi : incident x
  · by_cases hl : degreeMass s π R x ≤ d
    · have he : degreeMass s π (fun x y => incident x ∧ degreeMass s π R x ≤ d ∧ R x y) x =
          degreeMass s π R x := by
        unfold degreeMass
        have hl' : (∑ y ∈ s.filter (R x), π y) ≤ d := hl
        simp only [hi, hl', true_and]
      rw [he, ite_eq_left hi, mul_comm d]
      exact mul_le_mul_of_nonneg_left hl (hπ.pos x hx).le
    · have hl' : ¬ (∑ y ∈ s.filter (R x), π y) ≤ d := hl
      simp [degreeMass, hi, hl', mul_nonneg hd (hπ.pos x hx).le]
  · simp [degreeMass, hi]

end Erdos838.Poset
