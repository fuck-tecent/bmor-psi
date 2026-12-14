import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DualGraph

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℕ} :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

def HasVertex (P : Finset RP2) (σ : ↥P → Bool) (l : RP2) : Prop :=
  ∃ a b : ↥P, a ≠ b ∧ IsWall P σ a ∧ IsWall P σ b ∧ join a.1 b.1 = l

lemma triangle_has_three_walls {P : Finset RP2} {σ : ↥P → Bool} (htri : IsTriangle P σ)
    {a b : ↥P} (hab : a ≠ b) (ha : IsWall P σ a) (hb : IsWall P σ b) :
    ∃ c : ↥P, c ≠ a ∧ c ≠ b ∧ IsWall P σ c := by
  have hcard : (wallSet P σ).card = 3 := htri.2
  have ha_mem : a ∈ wallSet P σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have hb_mem : b ∈ wallSet P σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  have hsub : ({a, b} : Finset ↥P) ⊆ wallSet P σ := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne : ((wallSet P σ) \ {a, b}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub]
    have h2 : ({a, b} : Finset ↥P).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    omega
  obtain ⟨c, hc⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hc
  push Not at hc
  exact ⟨c, hc.2.1, hc.2.2, (Finset.mem_filter.mp hc.1).2⟩

private lemma signVal_pos_unique {b1 b2 : Bool} {x : ℝ} (_hx : x ≠ 0)
    (h1 : 0 ≤ signVal b1 * x) (h2 : 0 < signVal b2 * x) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp [signVal] at h1 h2 ⊢ <;> linarith

-- At most 4 * k triangles have a given line l (with k points of P on it) as a vertex.
theorem triangles_at_vertex_card_le (P : Finset RP2) (l : RP2) (hl : l ∈ linesOf P) :
    ((realizableSet P).filter (fun σ => IsTriangle P σ ∧ HasVertex P σ l)).card ≤
      4 * (linePoints P l).card := by
  let L := linePoints P l
  have hL_ne : L.Nonempty := by
    rw [← Finset.card_pos]
    have := two_le_card_linePoints hl; dsimp only [L]; omega
  have hl_notMem : l ∉ L := by
    intro hmem
    have hinc : incident l l := (Finset.mem_filter.mp hmem).2
    have h0 : dot3 (repVec l) (repVec l) = 0 := (incident_iff_dot3_repVec l l).mp hinc
    have hpos := dot3_self_pos (repVec_ne_zero l)
    linarith
  let S := (realizableSet P).filter (fun σ => IsTriangle P σ ∧ HasVertex P σ l)
  let T : Finset (Bool × (↥L → Bool)) :=
    Finset.univ ×ˢ (Finset.univ.filter (fun τ : ↥L → Bool => OnPlaneRealizable L l τ))
  have hT_card : T.card ≤ 4 * L.card := by
    rw [Finset.card_product]
    have hbool : (Finset.univ : Finset Bool).card = 2 := by decide
    have hop : (Finset.univ.filter (fun τ : ↥L → Bool => OnPlaneRealizable L l τ)).card =
        onPlaneChamberCount L l := rfl
    rw [hbool, hop, onPlaneChamberCount_eq L l hL_ne hl_notMem]
    have himg : (L.image (fun p => meet p l)).card ≤ L.card := Finset.card_image_le
    omega
  -- Map each σ ∈ S to (s, σ|_L) ∈ T
  have hex : ∀ σ ∈ S, ∃ s : Bool,
      (∀ h : ↥P, ¬ incident h.1 l → 0 < signVal (σ h) * (signVal s * dot3 (repVec h.1) (repVec l))) ∧
      OnPlaneRealizable L l (fun p : ↥L => σ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩) := by
    intro σ hσ
    have hσ' := Finset.mem_filter.mp hσ
    obtain ⟨htri, ⟨a, b, hab, ha, hb, hj⟩⟩ := hσ'.2
    obtain ⟨c, hca, hcb, hc⟩ := triangle_has_three_walls htri hab ha hb
    obtain ⟨v, hv_ne, hv_eq, _, _, _, hnonneg⟩ :=
      triangle_vertex_nonneg htri hab hcb.symm hca ha hb hc
    rw [hj, ← mkRP2_repVec l, mkRP2_eq_iff hv_ne (repVec_ne_zero l)] at hv_eq
    obtain ⟨t, ht_ne, ht_eq⟩ := hv_eq
    -- repVec l = smul3 t v, so v = smul3 t⁻¹ (repVec l)
    have hv_smul : v = smul3 t⁻¹ (repVec l) := by
      rw [ht_eq, smul3_smul3, inv_mul_cancel₀ ht_ne, smul3_one]
    let s : Bool := decide (0 < t⁻¹)
    have hs_pos : 0 < signVal s * t⁻¹ := by
      simp only [s, signVal]
      by_cases ht : 0 < t⁻¹
      · simp [ht]
      · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hne : t⁻¹ ≠ 0 := inv_ne_zero ht_ne
        have hlt : t⁻¹ < 0 := lt_of_le_of_ne (not_lt.mp ht) hne
        linarith
    refine ⟨s, ?_, ?_⟩
    · intro h hni
      have hdot_ne : dot3 (repVec h.1) (repVec l) ≠ 0 := by
        intro h0; exact hni ((incident_iff_dot3_repVec h.1 l).mpr h0)
      have hge := hnonneg h
      rw [hv_smul, dot3_smul_right] at hge
      have hne0 : signVal (σ h) * (t⁻¹ * dot3 (repVec h.1) (repVec l)) ≠ 0 :=
        mul_ne_zero (signVal_ne_zero _) (mul_ne_zero (inv_ne_zero ht_ne) hdot_ne)
      have hpos : 0 < signVal (σ h) * (t⁻¹ * dot3 (repVec h.1) (repVec l)) :=
        lt_of_le_of_ne hge (Ne.symm hne0)
      have hprod : (signVal s * t⁻¹) * (signVal (σ h) * (signVal s * dot3 (repVec h.1) (repVec l))) =
          (signVal s * signVal s) * (signVal (σ h) * (t⁻¹ * dot3 (repVec h.1) (repVec l))) := by ring
      have hsq : signVal s * signVal s = 1 := by cases s <;> simp [signVal]
      rw [hsq, one_mul] at hprod
      nlinarith only [hs_pos, hpos, hprod]
    · obtain ⟨x, hx⟩ := htri.1
      let denom := dot3 (repVec l) (repVec l)
      have hdenom : 0 < denom := dot3_self_pos (repVec_ne_zero l)
      let c_proj := -(dot3 (repVec l) x / denom)
      let x' := add3 x (smul3 c_proj (repVec l))
      refine ⟨x', ?_, ?_⟩
      · simp only [x', dot3_add_right, dot3_smul_right, c_proj, denom]
        have hne : dot3 (repVec l) (repVec l) ≠ 0 := ne_of_gt hdenom
        rw [neg_mul, div_mul_cancel₀ _ hne]; ring
      · intro p
        have hp_inc : incident p.1 l := (Finset.mem_filter.mp p.2).2
        have hp_dot : dot3 (repVec p.1) (repVec l) = 0 := (incident_iff_dot3_repVec p.1 l).mp hp_inc
        have hdot_eq : dot3 (repVec p.1) x' = dot3 (repVec p.1) x := by
          simp only [x', dot3_add_right, dot3_smul_right, hp_dot, mul_zero, add_zero]
        rw [hdot_eq]
        exact hx ⟨p.1, (Finset.mem_filter.mp p.2).1⟩
  let f : (↥P → Bool) → Bool × (↥L → Bool) := fun σ =>
    if h : σ ∈ S then (Classical.choose (hex σ h), fun p : ↥L => σ ⟨p.1, (Finset.mem_filter.mp p.2).1⟩)
    else (false, fun _ => false)
  have hf_mem : ∀ σ ∈ S, f σ ∈ T := by
    intro σ hσ
    simp only [f, dite_eq_left hσ, T, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    exact (Classical.choose_spec (hex σ hσ)).2
  have hf_inj : Set.InjOn f ↑S := by
    intro σ1 hσ1 σ2 hσ2 hfeq
    simp only [Finset.mem_coe] at hσ1 hσ2
    simp only [f, dite_eq_left hσ1, dite_eq_left hσ2, Prod.mk.injEq] at hfeq
    obtain ⟨hs_eq, hrest_eq⟩ := hfeq
    have hsp1 := (Classical.choose_spec (hex σ1 hσ1)).1
    have hsp2 := (Classical.choose_spec (hex σ2 hσ2)).1
    rw [hs_eq] at hsp1
    funext h
    by_cases hinc : incident h.1 l
    · have hp : h.1 ∈ L := Finset.mem_filter.mpr ⟨h.2, hinc⟩
      exact congrFun hrest_eq ⟨h.1, hp⟩
    · have h1 := hsp1 h hinc
      have h2 := hsp2 h hinc
      have hne : signVal (Classical.choose (hex σ2 hσ2)) * dot3 (repVec h.1) (repVec l) ≠ 0 := by
        refine mul_ne_zero (signVal_ne_zero _) ?_
        intro h0; exact hinc ((incident_iff_dot3_repVec h.1 l).mpr h0)
      exact signVal_pos_unique hne (le_of_lt h1) h2
  calc S.card ≤ T.card := Finset.card_le_card_of_injOn f (fun σ hσ => hf_mem σ hσ) hf_inj
    _ ≤ 4 * L.card := hT_card

-- Total wall count over all non-good chambers is at most 80 * t_2.
theorem bad_chamber_wallCount_bound (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P) :
    ∑ σ ∈ (realizableSet P).filter (fun σ => ¬ IsGoodChamber P σ), wallCount P σ ≤
      80 * (ordinaryLines P).card := by
  have hnc' : ∀ p : RP2, ∃ l ∈ P, ¬ incident p l := by
    intro p; have hneq := hnc p; by_contra hall; push Not at hall; apply hneq; ext x
    simp only [linePoints, Finset.mem_filter, and_iff_left_iff_imp]
    intro hx; exact (incident_comm _ _).mp (hall x hx)
  have hexcess := melchior_excess_identity P hnc
  let Bad := (realizableSet P).filter (fun σ => ¬ IsGoodChamber P σ)
  let NonTri := (realizableSet P).filter (fun σ => ¬ IsTriangle P σ)
  let BadTri := (realizableSet P).filter (fun σ => IsTriangle P σ ∧ ¬ IsGoodChamber P σ)
  have hBad_sub : Bad ⊆ NonTri ∪ BadTri := by
    intro σ hσ
    simp only [Bad, NonTri, BadTri, Finset.mem_union, Finset.mem_filter] at hσ ⊢
    by_cases ht : IsTriangle P σ
    · exact Or.inr ⟨hσ.1, ht, hσ.2⟩
    · exact Or.inl ⟨hσ.1, ht⟩
  have hsum_split : ∑ σ ∈ Bad, wallCount P σ ≤
      (∑ σ ∈ NonTri, wallCount P σ) + ∑ σ ∈ BadTri, wallCount P σ := by
    calc ∑ σ ∈ Bad, wallCount P σ
        ≤ ∑ σ ∈ NonTri ∪ BadTri, wallCount P σ :=
          Finset.sum_le_sum_of_subset hBad_sub
      _ ≤ (∑ σ ∈ NonTri, wallCount P σ) + ∑ σ ∈ BadTri, wallCount P σ :=
          sum_union_le_nat
  -- Part 1: Non-triangles have wallCount ≥ 4, so wallCount ≤ 4 * (wallCount - 3).
  have hNonTri_bound : ∑ σ ∈ NonTri, wallCount P σ ≤ 8 * (ordinaryLines P).card := by
    have h1 : ∑ σ ∈ NonTri, wallCount P σ ≤
        4 * ∑ σ ∈ realizableSet P, (wallCount P σ - 3) := by
      rw [Finset.mul_sum]
      calc ∑ σ ∈ NonTri, wallCount P σ
          ≤ ∑ σ ∈ NonTri, 4 * (wallCount P σ - 3) := by
            refine Finset.sum_le_sum fun σ hσ => ?_
            simp only [NonTri, Finset.mem_filter] at hσ
            have hR : Realizable P σ := (Finset.mem_filter.mp hσ.1).2
            have h3 : 3 ≤ wallCount P σ := three_le_wallCount hnc' hR
            have hne3 : wallCount P σ ≠ 3 := fun h3eq => hσ.2 ⟨hR, h3eq⟩
            omega
        _ ≤ ∑ σ ∈ realizableSet P, 4 * (wallCount P σ - 3) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  -- Part 2: Bad triangles each have a vertex l ∈ ordinaryLines P ∪ lines_ge4.
  let Lge4 := (linesOf P).filter (fun l => 4 ≤ (linePoints P l).card)
  let Lbad := ordinaryLines P ∪ Lge4
  have hBadTri_cover : BadTri ⊆ Lbad.biUnion (fun l =>
      (realizableSet P).filter (fun σ => IsTriangle P σ ∧ HasVertex P σ l)) := by
    intro σ hσ
    simp only [BadTri, Finset.mem_filter] at hσ
    obtain ⟨hσR, htri, hnotgood⟩ := hσ
    simp only [IsGoodChamber, htri, true_and, not_forall] at hnotgood
    obtain ⟨a, b, hab, ha, hb, hne3⟩ := hnotgood
    have hl_mem : join a.1 b.1 ∈ linesOf P :=
      Finset.mem_image.mpr ⟨(a.1, b.1), Finset.mem_offDiag.mpr ⟨a.2, b.2, fun h => hab (Subtype.ext h)⟩, rfl⟩
    have h2 : 2 ≤ (linePoints P (join a.1 b.1)).card := two_le_card_linePoints hl_mem
    have hl_bad : join a.1 b.1 ∈ Lbad := by
      simp only [Lbad, Lge4, ordinaryLines, Finset.mem_union, Finset.mem_filter]
      by_cases h4 : 4 ≤ (linePoints P (join a.1 b.1)).card
      · exact Or.inr ⟨hl_mem, h4⟩
      · exact Or.inl ⟨hl_mem, by omega⟩
    exact Finset.mem_biUnion.mpr ⟨join a.1 b.1, hl_bad,
      Finset.mem_filter.mpr ⟨hσR, htri, a, b, hab, ha, hb, rfl⟩⟩
  have hBadTri_card : BadTri.card ≤ 24 * (ordinaryLines P).card := by
    have h1 : BadTri.card ≤ ∑ l ∈ Lbad,
        ((realizableSet P).filter (fun σ => IsTriangle P σ ∧ HasVertex P σ l)).card :=
      (Finset.card_le_card hBadTri_cover).trans Finset.card_biUnion_le
    have h2 : ∑ l ∈ Lbad,
        ((realizableSet P).filter (fun σ => IsTriangle P σ ∧ HasVertex P σ l)).card ≤
        ∑ l ∈ Lbad, 4 * (linePoints P l).card := by
      refine Finset.sum_le_sum fun l hl => triangles_at_vertex_card_le P l ?_
      simp only [Lbad, Lge4, ordinaryLines, Finset.mem_union, Finset.mem_filter] at hl
      rcases hl with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact h
    have h3 : ∑ l ∈ Lbad, 4 * (linePoints P l).card ≤
        (∑ l ∈ ordinaryLines P, 4 * (linePoints P l).card) +
        ∑ l ∈ Lge4, 4 * (linePoints P l).card := sum_union_le_nat
    have h4 : ∑ l ∈ ordinaryLines P, 4 * (linePoints P l).card = 8 * (ordinaryLines P).card := by
      have : ∀ l ∈ ordinaryLines P, 4 * (linePoints P l).card = 8 := by
        intro l hl; have := (Finset.mem_filter.mp hl).2; omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]; ring
    have h5 : ∑ l ∈ Lge4, 4 * (linePoints P l).card ≤
        16 * ∑ l ∈ Lge4, ((linePoints P l).card - 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have := (Finset.mem_filter.mp hl).2; omega
    have hge4 : ∑ l ∈ Lge4, ((linePoints P l).card - 3) ≤ (ordinaryLines P).card := by
      dsimp only [Lge4]; omega
    omega
  have hBadTri_sum : ∑ σ ∈ BadTri, wallCount P σ = 3 * BadTri.card := by
    have : ∀ σ ∈ BadTri, wallCount P σ = 3 := fun σ hσ => (Finset.mem_filter.mp hσ).2.1.2
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]; ring
  change ∑ σ ∈ Bad, wallCount P σ ≤ 80 * (ordinaryLines P).card
  omega

end Conjectures.Goldbach.GreenTao2013
