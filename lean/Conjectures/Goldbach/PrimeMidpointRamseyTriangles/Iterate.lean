import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

namespace PrimeMid

open Finset

/-- At least one of the six residue classes retains a sixth of the primes. -/
theorem good_subset {X : ℕ} {E : Finset ℕ}
    (hE : ∀ m ∈ E, m.Prime ∧ X < m ∧ m ≤ 2 * X) :
    ∃ A ⊆ E, Good X A ∧ E.card ≤ 6 * A.card := by
  have hlarge : ∃ t : ℕ, E.card ≤ 6 * (E.filter (fun x => x % 6 = t)).card := by
    by_cases h : E.card = 0
    · exact ⟨0, by omega⟩
    have hmaps : ∀ x ∈ E, x % 6 ∈ range 6 :=
      fun x _ => mem_range.mpr (Nat.mod_lt x (by decide))
    obtain ⟨t, _, ht⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun x : ℕ => x % 6) (n := (E.card - 1) / 6) hmaps (by rw [card_range]; omega)
    exact ⟨t, by omega⟩
  obtain ⟨t, ht⟩ := hlarge
  refine ⟨_, filter_subset _ _, ⟨?_, ?_⟩, ht⟩
  · exact fun x hx => hE x (mem_filter.mp hx).1
  · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

/-- A pair counted by `pairCount` has the form `(a,x)`.  After removing the diagonal,
choose a common value of `X + a - x` and project to the second coordinate. -/
private theorem common_shift {X K : ℕ} {A : Finset ℕ}
    (hA : Good X A) (hK : 1 ≤ K) (hc : A.card + (2 * X + 1) * K ≤ pairCount A) :
    ∃ (B : Finset ℕ) (R : Finset (ℕ × ℕ)) (t : ℕ),
      B ⊆ A ∧ K ≤ B.card ∧ R.card = B.card ∧
      ∀ x ∈ B, ∃ a ∈ A, (a, x) ∈ R ∧ a ≠ x ∧ X + a = t + x ∧ (2 * a - x).Prime := by
  let P := (A.product A).filter (fun z => (2 * z.1 - z.2).Prime)
  let D := A.image (fun x => (x, x))
  let f (z : ℕ × ℕ) := X + z.1 - z.2
  have hrow (z : ℕ × ℕ) (hz : z ∈ P \ D) :
      z.1 ∈ A ∧ z.2 ∈ A ∧ z.1 ≠ z.2 ∧ X + z.1 = f z + z.2 ∧
        (2 * z.1 - z.2).Prime := by
    obtain ⟨hp, hd⟩ := mem_sdiff.mp hz
    obtain ⟨hm, hpr⟩ := mem_filter.mp hp
    obtain ⟨ha, hx⟩ := mem_product.mp hm
    refine ⟨ha, hx, ?_, ?_, hpr⟩
    · intro h
      exact hd (mem_image.mpr ⟨z.1, ha, Prod.ext rfl h⟩)
    · have ha' := (hA.mem _ ha).2.1
      have hx' := (hA.mem _ hx).2.2
      dsimp [f]
      omega
  have hmaps (z : ℕ × ℕ) (hz : z ∈ P \ D) : f z ∈ range (2 * X + 1) := by
    obtain ⟨ha, hx, _, he, _⟩ := hrow z hz
    have ha' := (hA.mem _ ha).2.2
    have hx' := (hA.mem _ hx).2.1
    exact mem_range.mpr (by omega)
  have hcount : (range (2 * X + 1)).card * (K - 1) < (P \ D).card := by
    change A.card + (2 * X + 1) * K ≤ P.card at hc
    have hd : D.card ≤ A.card := card_image_le
    rw [card_range]
    have hlt : (2 * X + 1) * (K - 1) < (2 * X + 1) * K :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_of_lt_of_le (by omega) (le_card_sdiff D P)
  obtain ⟨t, _, ht⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcount
  let R := (P \ D).filter (fun z => f z = t)
  let B := R.image Prod.snd
  have hR (z : ℕ × ℕ) (hz : z ∈ R) :
      z.1 ∈ A ∧ z.2 ∈ A ∧ z.1 ≠ z.2 ∧ X + z.1 = t + z.2 ∧
        (2 * z.1 - z.2).Prime := by
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    exact he ▸ hrow z hm
  have hcard : B.card = R.card := by
    apply card_image_of_injOn
    intro u hu v hv h
    have hu' := (hR u hu).2.2.2.1
    have hv' := (hR v hv).2.2.2.1
    exact Prod.ext (by omega) h
  change K - 1 < R.card at ht
  refine ⟨B, R, t, ?_, by omega, hcard.symm, ?_⟩
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact (hR z hz).2.1
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact ⟨z.1, (hR z hz).1, hz, (hR z hz).2.2⟩

/-- Sorting the three entries only permutes the three reflected numbers. -/
private theorem order_triangle {A : Finset ℕ} {x y z : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : (x + y - z).Prime) (q : (x + z - y).Prime) (r : (y + z - x).Prime) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a < b ∧ b < c ∧
      (a + b - c).Prime ∧ (a + c - b).Prime ∧ (b + c - a).Prime := by
  have p' : (y + x - z).Prime := by rwa [add_comm y]
  have q' : (z + x - y).Prime := by rwa [add_comm z]
  have r' : (z + y - x).Prime := by rwa [add_comm z]
  rcases lt_or_gt_of_ne hxy with h | h
  · rcases lt_or_gt_of_ne hyz with g | g
    · exact ⟨x, hx, y, hy, z, hz, h, g, p, q, r⟩
    rcases lt_or_gt_of_ne hxz with f | f
    · exact ⟨x, hx, z, hz, y, hy, f, g, q, p, r'⟩
    · exact ⟨z, hz, x, hx, y, hy, f, h, q', r', p⟩
  · rcases lt_or_gt_of_ne hxz with f | f
    · exact ⟨y, hy, x, hx, z, hz, h, f, p', r, q⟩
    rcases lt_or_gt_of_ne hyz with g | g
    · exact ⟨y, hy, z, hz, x, hx, g, f, r, p', q'⟩
    · exact ⟨z, hz, y, hy, x, hx, g, h, r', q', p'⟩

/-- The second application of the pair estimate needs to beat only the diagonal and
the previously selected common shift. -/
theorem iterate {X K : ℕ} {A : Finset ℕ}
    (hA : Good X A) (hK : 1 ≤ K) (hc : A.card + (2 * X + 1) * K ≤ pairCount A) :
    ∃ B : Finset ℕ, Good X B ∧ K ≤ B.card ∧
      (2 * B.card < pairCount B → ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
        a < b ∧ b < c ∧ (a + b - c).Prime ∧ (a + c - b).Prime ∧ (b + c - a).Prime) := by
  obtain ⟨B, R, t, hsub, hsize, hR, hrow⟩ := common_shift hA hK hc
  have hB : Good X B :=
    ⟨fun x hx => hA.mem x (hsub hx), fun x hx y hy => hA.same x (hsub hx) y (hsub hy)⟩
  refine ⟨B, hB, hsize, ?_⟩
  intro hcount
  let D := B.image (fun x => (x, x))
  let P := (B.product B).filter (fun z => (2 * z.1 - z.2).Prime)
  have hd : D.card ≤ B.card := card_image_le
  have hlt : (D ∪ R).card < P.card := by
    change 2 * B.card < P.card at hcount
    exact lt_of_le_of_lt (card_union_le D R) (by omega)
  obtain ⟨⟨b, x⟩, hbx, hbad⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hm, hp⟩ := mem_filter.mp hbx
  obtain ⟨hb, hx⟩ := mem_product.mp hm
  obtain ⟨a, ha, hax, _, ea, pa⟩ := hrow x hx
  obtain ⟨c, hc', _, hcb, ec, _⟩ := hrow b hb
  have hne : b ≠ x := by
    intro h
    exact hbad (mem_union.mpr (.inl (mem_image.mpr ⟨b, hb, Prod.ext rfl h⟩)))
  have hab : a ≠ b := by
    intro h
    exact hbad (mem_union.mpr (.inr (h ▸ hax)))
  refine order_triangle ha (hsub hb) hc' hab (by omega) hcb.symm ?_ ?_ ?_
  · rw [show a + b - c = x by omega]
    exact (hB.mem _ hx).1
  · rw [show a + c - b = 2 * a - x by omega]
    exact pa
  · rw [show b + c - a = 2 * b - x by omega]
    exact hp

end PrimeMid
