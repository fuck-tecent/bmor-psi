import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.AcantRuzsaS11 : (by
  classical
  exact ∀ A : Finset ℤ, A.Nonempty → Odd ((((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1-x.2))).card) := by
  classical
  intro A hA
  let D := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 - x.2)
  change Odd D.card
  obtain ⟨a, ha⟩ := hA
  have zero_mem : 0 ∈ D :=
    Finset.mem_image.mpr ⟨(a, a), Finset.mk_mem_product ha ha, Int.sub_self a⟩
  have neg_mem {d : ℤ} (hd : d ∈ D) : -d ∈ D := by
    obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp hd
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    refine Finset.mem_image.mpr ⟨(y, x), Finset.mk_mem_product hy hx, ?_⟩
    change x - y = d at heq
    change y - x = -d
    omega
  let P := D.filter (fun d => 0 < d)
  let M := D.filter (fun d => d < 0)
  have card_eq : P.card = M.card := by
    refine Finset.card_nbij' (fun x : ℤ => -x) (fun x : ℤ => -x) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp (show x ∈ P from hx)
      refine Finset.mem_filter.mpr ⟨neg_mem hx'.1, ?_⟩
      change -x < 0
      have hxPos : 0 < x := hx'.2
      omega
    · intro x hx
      have hx' := Finset.mem_filter.mp (show x ∈ M from hx)
      refine Finset.mem_filter.mpr ⟨neg_mem hx'.1, ?_⟩
      change 0 < -x
      have hxNeg : x < 0 := hx'.2
      omega
    · intro x _
      exact Int.neg_neg x
    · intro x _
      exact Int.neg_neg x
  have partition : D.erase 0 = P ∪ M := by
    ext x
    simp only [P, M, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hx⟩
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inr ⟨hx, hneg⟩
      · exact Or.inl ⟨hx, hpos⟩
    · rintro (⟨hx, hpos⟩ | ⟨hx, hneg⟩)
      · exact ⟨ne_of_gt hpos, hx⟩
      · exact ⟨ne_of_lt hneg, hx⟩
  have disjoint : Disjoint P M := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have hpos : 0 < x := (Finset.mem_filter.mp hx).2
    have hneg : x < 0 := (Finset.mem_filter.mp hy).2
    exact lt_asymm hpos hneg
  have herase := Finset.card_erase_add_one zero_mem
  rw [partition, Finset.card_union_of_disjoint disjoint] at herase
  refine ⟨P.card, ?_⟩
  omega
