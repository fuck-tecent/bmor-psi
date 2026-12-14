import Mathlib
import Conjectures.Erdos.P102.Part000

open EuclideanGeometry

namespace P102Bridge

theorem finrank_pair {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) :
    Module.finrank ℝ (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr h)

theorem pair_eq_line {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : Module.finrank ℝ L.direction = 1)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (h : p ≠ q) :
    affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) = L := by
  have hle : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≤ L := by
    rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hd : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [finrank_pair h, hL]
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hd
    ⟨p, subset_affineSpan ℝ _ (Set.mem_insert p _)⟩ hle

theorem image_affineSpan (e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (s : Set (ℝ × ℝ)) :
    e '' (affineSpan ℝ s : Set (ℝ × ℝ)) =
      (affineSpan ℝ (e '' s) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h := AffineSubspace.map_span (e : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineMap s
  have h2 := congrArg
    (fun A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => (A : Set (EuclideanSpace ℝ (Fin 2)))) h
  simp only [AffineSubspace.coe_map, LinearMap.coe_toAffineMap, LinearEquiv.coe_coe] at h2
  exact h2

theorem coe_affineSpan_image (e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (s : Set (ℝ × ℝ)) :
    (affineSpan ℝ (e '' (affineSpan ℝ s : Set (ℝ × ℝ))) : Set (EuclideanSpace ℝ (Fin 2))) =
      e '' (affineSpan ℝ s : Set (ℝ × ℝ)) := by
  rw [image_affineSpan e s, AffineSubspace.affineSpan_coe]

theorem count_map (e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (P : Finset (ℝ × ℝ))
    (S : Set (ℝ × ℝ)) [DecidablePred (· ∈ S)] (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = e '' S) :
    Erdos102.pointsOn (P.map e.toEquiv.toEmbedding) L = (P.filter (· ∈ S)).card := by
  classical
  unfold Erdos102.pointsOn
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro x _
  show e x ∈ L ↔ x ∈ S
  rw [← SetLike.mem_coe, hL]
  exact e.injective.mem_set_image

theorem rich_line_of_pair (e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Finset (ℝ × ℝ)) (hs : s.card = 2) :
    IsLine (affineSpan ℝ (e '' (affineSpan ℝ (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ)))) := by
  classical
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs
  rw [image_affineSpan, AffineSubspace.affineSpan_coe, Finset.coe_pair, Set.image_pair]
  exact finrank_pair (e.injective.ne huv)

theorem rich_finite (Q : Finset (EuclideanSpace ℝ (Fin 2))) :
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) |
      IsLine L ∧ 3 < Erdos102.pointsOn Q L}.Finite := by
  classical
  refine (((Q ×ˢ Q).image (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    affineSpan ℝ ({z.1, z.2} : Set (EuclideanSpace ℝ (Fin 2))))).finite_toSet).subset ?_
  rintro L ⟨hL, h3⟩
  unfold Erdos102.pointsOn at h3
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp ((by norm_num : (1 : ℕ) < 3).trans h3)
  obtain ⟨ha1, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb1, hbL⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha1, hb1⟩, pair_eq_line hL haL hbL hab⟩)

theorem mem_rich_image (P : Finset (ℝ × ℝ)) (S : Set (ℝ × ℝ)) :
    letI := Classical.propDecidable;
    S ∈ (P.powersetCard 2).image (fun s => (affineSpan ℝ (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ))) →
      ∃ t : Finset (ℝ × ℝ), t.card = 2 ∧
        S = (affineSpan ℝ (t : Set (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
  classical
  intro h
  simp only [Finset.mem_image, Finset.bind_def, Finset.pure_def, Finset.mem_sup,
    Finset.mem_singleton, Finset.mem_powersetCard] at h
  obtain ⟨s, ⟨t, ⟨-, ht2⟩, rfl⟩, rfl⟩ := h
  exact ⟨t, ht2, rfl⟩

theorem rich_le (e : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (P : Finset (ℝ × ℝ)) :
    letI := Classical.propDecidable;
    (((P.powersetCard 2).image (fun s => (affineSpan ℝ (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ)))).filter
      (fun L => 3 < (P.filter (fun p => p ∈ L)).card)).card ≤
    Erdos102.richLineCount (P.map e.toEquiv.toEmbedding) := by
  classical
  rw [Finset.filter_congr_decidable]
  rw [← Set.ncard_coe_finset]
  unfold Erdos102.richLineCount
  refine Set.ncard_le_ncard_of_injOn (fun S : Set (ℝ × ℝ) => affineSpan ℝ (e '' S)) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_coe, Finset.mem_filter] at hS
    obtain ⟨hS1, h3⟩ := hS
    obtain ⟨t, ht2, rfl⟩ := mem_rich_image P S hS1
    refine ⟨rich_line_of_pair e t ht2, ?_⟩
    rw [count_map e P ((affineSpan ℝ (t : Set (ℝ × ℝ)) : Set (ℝ × ℝ))) _
      (coe_affineSpan_image e _)]
    convert h3
  · intro S1 hS1 S2 hS2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hS1 hS2
    obtain ⟨t1, -, rfl⟩ := mem_rich_image P S1 hS1.1
    obtain ⟨t2, -, rfl⟩ := mem_rich_image P S2 hS2.1
    have h := congrArg
      (fun A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) => (A : Set (EuclideanSpace ℝ (Fin 2))))
      heq
    simp only [coe_affineSpan_image] at h
    exact Set.image_injective.mpr e.injective h
  · exact rich_finite _

end P102Bridge

theorem bridge102 (hsol : ∀ c > (0:ℝ), ∀ M : ℕ, ∀ᶠ n in Filter.atTop, (M : ℕ∞) ≤ Erdos102.h c n) : (
letI := Classical.propDecidable;
let line (u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (affineSpan ℝ ({u, v} : Set (ℝ × ℝ)) : Set (ℝ × ℝ));
let richLines (P : Finset (ℝ × ℝ)) : ℕ :=
  (((P.powersetCard 2).image (fun s => (affineSpan ℝ (s : Set (ℝ × ℝ)) : Set (ℝ × ℝ)))).filter
    (fun L => 3 < (P.filter (fun p => p ∈ L)).card)).card;
∀ c : ℝ, 0 < c → ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
  ∀ P : Finset (ℝ × ℝ), P.card = n → c * (n : ℝ) ^ 2 ≤ (richLines P : ℝ) →
    ∃ u v : ℝ × ℝ, u ≠ v ∧ M ≤ (P.filter (fun p => p ∈ line u v)).card
) := by
  classical
  intro line richLines c hc M
  obtain ⟨e⟩ : Nonempty ((ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨(LinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toLinearEquiv⟩
  have hev := (Erdos102.tendsto_h_iff c).mp (hsol c hc) (max M 2)
  filter_upwards [hev] with n hn
  intro P hPcard hrich
  have hQcard : (P.map e.toEquiv.toEmbedding).card = n := by rw [Finset.card_map, hPcard]
  have hQrich : c * (n : ℝ) ^ 2 ≤
      (Erdos102.richLineCount (P.map e.toEquiv.toEmbedding) : ℝ) :=
    hrich.trans (Nat.cast_le.mpr (P102Bridge.rich_le e P))
  obtain ⟨L, hL, hML⟩ := hn _ hQcard hQrich
  have h2 : 1 < Erdos102.pointsOn (P.map e.toEquiv.toEmbedding) L :=
    lt_of_lt_of_le (by norm_num) ((le_max_right M 2).trans hML)
  unfold Erdos102.pointsOn at h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  obtain ⟨ha1, haL⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb1, hbL⟩ := Finset.mem_filter.mp hb
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha1
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb1
  have huv : u ≠ v := by
    rintro rfl
    exact hab rfl
  have haL' : e u ∈ L := haL
  have hbL' : e v ∈ L := hbL
  have hline : affineSpan ℝ ({e u, e v} : Set (EuclideanSpace ℝ (Fin 2))) = L :=
    P102Bridge.pair_eq_line hL haL' hbL' (e.injective.ne huv)
  have hcoe : (L : Set (EuclideanSpace ℝ (Fin 2))) = e '' (line u v) := by
    show (L : Set (EuclideanSpace ℝ (Fin 2))) =
      e '' (affineSpan ℝ ({u, v} : Set (ℝ × ℝ)) : Set (ℝ × ℝ))
    rw [P102Bridge.image_affineSpan, Set.image_pair, hline]
  have hcount := P102Bridge.count_map e P (line u v) L hcoe
  refine ⟨u, v, huv, (le_max_left M 2).trans (hML.trans (le_of_eq (hcount.trans ?_)))⟩
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))
