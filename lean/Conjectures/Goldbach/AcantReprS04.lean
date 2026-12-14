import Mathlib

theorem Conjectures.Goldbach.AcantReprS04 : (by
  classical
  exact ∀ A : Finset ℤ, ∑ n ∈ (((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1+x.2)), ((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1 ≤ x.2 ∧ x.1+x.2=n)).card = A.card*(A.card+1)/2) := by
  classical
  intro A
  let pairs := A ×ˢ A
  let upper := pairs.filter (fun x : ℤ × ℤ => x.1 ≤ x.2)
  let pairSum (x : ℤ × ℤ) := x.1 + x.2
  -- 按和值划分升序数对，得到左边的表示数总和。
  have hmaps : ∀ p ∈ upper, pairSum p ∈ pairs.image pairSum :=
    fun p hp => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
  have hfibers := Finset.card_eq_sum_card_fiberwise hmaps
  have htotal : (∑ n ∈ pairs.image pairSum,
      (pairs.filter (fun x => x.1 ≤ x.2 ∧ pairSum x = n)).card) = upper.card := by
    simpa only [upper, Finset.filter_filter] using hfibers.symm
  change (∑ n ∈ pairs.image pairSum,
    (pairs.filter (fun x => x.1 ≤ x.2 ∧ pairSum x = n)).card) = _
  rw [htotal]
  -- 每个无序对都有唯一的升序代表，对角上的数对也包含在内。
  let unordered (p : ℤ × ℤ) : Sym2 ℤ := s(p.1, p.2)
  have himage : upper.image unordered = A.sym2 := by
    ext p
    refine Sym2.inductionOn p ?_
    intro a b
    rw [Finset.mk_mem_sym2_iff]
    constructor
    · intro hp
      obtain ⟨⟨c, d⟩, hmem, hcd⟩ := Finset.mem_image.mp hp
      have hab := Finset.mem_product.mp (Finset.mem_filter.mp hmem).1
      change s(c, d) = s(a, b) at hcd
      rw [Sym2.eq, Sym2.rel_iff] at hcd
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    · rintro ⟨ha, hb⟩
      rcases le_total a b with hab | hba
      · exact Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · refine Finset.mem_image.mpr ⟨(b, a),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hba⟩, ?_⟩
        change s(b, a) = s(a, b)
        rw [Sym2.eq, Sym2.rel_iff]
        exact Or.inr ⟨rfl, rfl⟩
  have hinj : Set.InjOn unordered (upper : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
    have hab := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hcd := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    change s(a, b) = s(c, d) at he
    rw [Sym2.eq, Sym2.rel_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Prod.ext (le_antisymm hab hcd) (le_antisymm hcd hab)
  rw [← Finset.card_image_of_injOn hinj, himage, Finset.card_sym2,
    Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (A.card + 1) A.card]
